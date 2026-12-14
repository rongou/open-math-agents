import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-!
Leaf Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1: no odd weird number below 10^21 with prefix 3^2*5*7*461^a and next prime in [465, 473).
Method: a kernel-checked exhaustive search over the remaining primes (abundance and size caps), with a
pseudoperfect witness or a non-deficient proper divisor at every abundant end; exponents of 461 above 2 are too big.
The divisor-sum lemmas and the complement lemma follow the box-method files of `bdolan02` (PRs 235310 and 235023).
-/

namespace Erdos470S165L461H1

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

private def WCloses (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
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
  [[370, 358, 365, 362, 360, 236, 226, 288, 202, 199, 195, 10, 4, 0],
  [370, 358, 365, 311, 336, 298, 250, 296, 294, 200, 31, 8, 9, 0],
  [370, 358, 369, 363, 360, 136, 298, 41, 200, 199, 27, 5, 2, 0],
  [370, 358, 333, 346, 322, 341, 85, 294, 200, 194, 192, 11, 8, 7, 1, 0],
  [370, 358, 367, 341, 337, 298, 213, 202, 200, 195, 10, 8, 5, 9, 1, 0],
  [370, 358, 187, 346, 322, 338, 44, 202, 200, 199, 102, 9, 3, 0],
  [370, 358, 346, 322, 321, 299, 76, 98, 11, 9, 2, 1],
  [370, 190, 362, 347, 176, 265, 203, 192, 96, 10, 8, 4, 1, 0],
  [370, 190, 360, 180, 340, 336, 298, 250, 153, 288, 144, 103, 10, 8, 5, 7, 6, 0],
  [370, 368, 331, 336, 312, 296, 292, 120, 98, 10, 8, 5, 9, 4],
  [370, 368, 328, 346, 176, 231, 153, 106, 194, 96, 2, 1],
  [370, 368, 184, 180, 161, 298, 153, 288, 240, 202, 105, 11, 8, 7, 4, 0],
  [370, 368, 182, 95, 169, 296, 148, 288, 199, 10, 2, 3],
  [370, 332, 360, 95, 337, 298, 296, 210, 11, 8, 2, 1],
  [370, 188, 366, 360, 142, 298, 37, 199, 192, 96, 10, 8, 5, 6, 1, 0],
  [370, 188, 361, 347, 173, 162, 107, 104, 192, 48, 2, 0],
  [370, 188, 181, 171, 227, 145, 192, 48, 2, 0],
  [370, 365, 180, 176, 298, 152, 145, 202, 106, 105, 97, 10, 8, 7, 6, 0],
  [370, 369, 186, 180, 166, 298, 149, 203, 199, 96, 5, 2, 6, 0],
  [370, 369, 361, 176, 342, 298, 154, 243, 29, 96, 5, 6],
  [370, 369, 360, 179, 233, 298, 250, 294, 288, 101, 192, 11, 5, 1],
  [370, 189, 360, 348, 260, 298, 149, 104, 194, 192, 11, 5, 6, 0],
  [370, 331, 346, 345, 336, 298, 130, 34, 96, 6, 1, 0],
  [370, 187, 183, 95, 251, 147, 104, 50, 5, 6],
  [370, 364, 360, 346, 257, 298, 148, 202, 53, 10, 8, 5, 9, 7, 2, 3],
  [370, 184, 360, 179, 236, 128, 60, 193, 8, 7],
  [370, 366, 360, 94, 83, 203, 192, 11, 10, 2],
  [370, 330, 345, 171, 154, 294, 144, 20, 11, 2, 6, 0],
  [358, 346, 341, 160, 292, 42, 192, 2, 1, 0],
  [334, 346, 178, 158, 294, 144, 100, 10, 8, 7, 6, 0],
  [190, 189, 361, 178, 340, 336, 153, 288, 144, 197, 194, 10, 8, 5, 6, 0],
  [190, 367, 360, 347, 340, 171, 131, 291, 101, 97, 10, 6],
  [190, 364, 181, 347, 345, 336, 298, 213, 202, 96, 10, 7, 3, 0],
  [190, 187, 178, 340, 243, 198, 192, 96, 8, 2, 6, 0],
  [190, 362, 305, 298, 297, 145, 144, 196, 192, 96, 10, 7],
  [190, 363, 346, 178, 172, 169, 293, 147, 107, 106, 54, 4, 1, 0],
  [190, 181, 347, 341, 342, 293, 148, 121, 28, 10, 5, 6],
  [368, 181, 180, 155, 293, 147, 144, 98, 10, 8, 5, 7, 1, 0],
  [368, 346, 178, 342, 299, 226, 203, 199, 10, 9],
  [365, 280, 172, 169, 298, 297, 107, 22, 10, 8, 1, 0],
  [365, 184, 181, 178, 173, 336, 115, 201, 192, 11, 10, 6],
  [365, 184, 173, 299, 154, 149, 147, 106, 105, 97, 10, 8, 3, 0],
  [365, 363, 178, 343, 154, 153, 240, 97, 4, 0],
  [365, 361, 346, 169, 155, 209, 106, 19, 8, 2],
  [188, 186, 179, 344, 318, 43, 101, 97, 10, 5, 6, 0],
  [188, 179, 305, 152, 147, 203, 197, 52, 8, 3],
  [185, 182, 347, 176, 169, 299, 298, 153, 202, 196, 96, 10, 7, 6],
  [185, 363, 173, 231, 152, 35, 96, 4, 1, 0],
  [185, 360, 338, 155, 144, 198, 96, 10, 8, 2, 6, 0],
  [185, 322, 157, 101, 198, 96, 10, 8, 5, 9, 7, 4, 2, 3],
  [367, 181, 360, 89, 298, 213, 101, 198, 11, 8, 3, 0],
  [367, 181, 238, 336, 293, 150, 202, 98, 192, 10, 8, 5, 2, 0],
  [364, 361, 347, 340, 298, 292, 145, 107, 196, 193, 10, 8, 5, 9, 1, 0],
  [187, 181, 173, 174, 298, 150, 202, 97, 96, 10, 8, 9, 2, 1],
  [187, 344, 339, 336, 298, 116, 200, 33, 10, 8, 5, 3],
  [362, 181, 343, 299, 293, 150, 202, 98, 192, 8, 4, 1],
  [362, 257, 151, 107, 29, 11, 10, 4],
  [186, 343, 298, 288, 107, 201, 195, 192, 11, 0],
  [181, 311, 169, 131, 150, 107, 199, 6],
  [360, 179, 178, 299, 130, 202, 33, 10, 5, 6],
  [371, 184, 490, 173, 394, 293, 384, 36, 195, 10, 8, 5, 9, 7, 2, 0]]

private def chk0 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (487, 1)] 15819502970565 31603375964160 489 0 wit0).isSome = true) := ⟨by decide +kernel⟩

private lemma main0 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (487, 1)] 489 0 1 :=
  run_sound chk0.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit1 : List (List ℕ) :=
  [[552, 502, 443, 480, 391, 384, 96, 11, 8, 3]]

private def chk1 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (487, 2)] 7704097946665155 15390908855562240 489 0 wit1).isSome = true) := ⟨by decide +kernel⟩

private lemma main1 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (487, 2)] 489 0 1 :=
  run_sound chk1.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit2 : List (List ℕ) :=
  []

private def chk2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 481 487 wit2).isSome = true) := ⟨by decide +kernel⟩

private lemma main2 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 481 487 2 :=
  run_sound chk2.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit3 : List (List ℕ) :=
  []

private def chk3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 489 491 wit3).isSome = true) := ⟨by decide +kernel⟩

private lemma main3 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 489 491 2 :=
  run_sound chk3.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit4 : List (List ℕ) :=
  [[370, 358, 369, 363, 347, 164, 298, 152, 216, 193, 10, 8, 5, 9, 7, 4, 2, 1],
  [370, 358, 369, 360, 344, 175, 295, 241, 194, 193, 192, 8, 4, 0],
  [370, 358, 367, 182, 346, 336, 290, 288, 200, 199, 96, 2, 1, 0],
  [370, 358, 364, 360, 346, 338, 337, 298, 129, 203, 101, 11, 10, 2],
  [370, 358, 280, 91, 298, 125, 203, 32, 11, 8, 4, 1],
  [370, 286, 347, 343, 174, 298, 293, 289, 202, 106, 104, 193, 11, 7, 2, 0],
  [370, 190, 351, 337, 168, 222, 100, 10, 8, 5, 7, 0],
  [370, 368, 355, 142, 336, 298, 225, 203, 200, 99, 10, 7, 1, 0],
  [370, 368, 364, 346, 344, 336, 228, 38, 197, 102, 10, 9, 1, 0],
  [370, 368, 362, 180, 176, 171, 298, 152, 207, 33, 11, 7, 4, 0],
  [370, 368, 182, 180, 261, 298, 152, 150, 200, 98, 96, 8],
  [370, 368, 277, 319, 298, 250, 153, 145, 202, 102, 5, 6, 1, 0],
  [370, 188, 182, 347, 173, 68, 200, 196, 10, 7],
  [370, 188, 361, 346, 317, 298, 250, 124, 53, 96, 7, 6],
  [370, 365, 181, 173, 174, 296, 288, 35, 5, 2],
  [370, 365, 180, 342, 336, 295, 288, 60, 96, 8, 2, 0],
  [370, 369, 186, 347, 338, 336, 298, 296, 146, 288, 196, 11, 8, 7, 4, 0],
  [370, 369, 360, 346, 176, 337, 155, 146, 203, 100, 192, 96, 10, 8, 4, 1],
  [370, 285, 346, 178, 315, 297, 150, 194, 192, 96, 10, 9, 3, 0],
  [370, 189, 186, 346, 322, 172, 152, 147, 107, 20, 10, 4, 1, 0],
  [370, 367, 360, 180, 176, 169, 297, 150, 107, 199, 97, 10, 8, 9, 6, 0],
  [370, 187, 179, 237, 247, 202, 100, 10, 8, 5, 9, 7, 4, 2],
  [370, 280, 178, 171, 298, 130, 288, 144, 201, 96, 8, 4, 1, 0],
  [370, 184, 180, 89, 298, 148, 201, 10, 8, 5, 7, 2, 1, 0],
  [370, 366, 346, 176, 172, 252, 288, 144, 201, 49, 2, 1],
  [370, 361, 346, 345, 168, 116, 202, 106, 105, 13, 4, 3],
  [370, 360, 324, 87, 110, 103, 11, 10, 9, 3],
  [286, 179, 257, 155, 148, 198, 8, 9, 3, 0],
  [190, 189, 360, 346, 340, 171, 298, 295, 144, 201, 99, 4, 6, 0],
  [190, 367, 276, 172, 47, 123, 105, 99, 10, 8, 5, 4, 1, 0],
  [190, 364, 277, 93, 298, 249, 202, 200, 99, 7, 2, 1],
  [190, 184, 361, 339, 244, 202, 53, 10, 8, 5, 9, 1],
  [190, 350, 341, 133, 223, 202, 56, 11, 7, 2],
  [190, 183, 360, 340, 169, 299, 149, 288, 202, 197, 96, 8, 9, 0],
  [190, 179, 341, 318, 154, 148, 145, 107, 197, 198, 192, 96, 7, 6],
  [368, 347, 178, 259, 44, 107, 197, 100, 10, 8, 2, 1],
  [332, 270, 79, 104, 97, 24, 3, 0],
  [365, 187, 179, 92, 154, 148, 145, 100, 96, 10, 8, 5, 7, 0],
  [365, 184, 178, 91, 298, 153, 288, 108, 99, 5],
  [365, 182, 347, 178, 88, 145, 23, 96, 10, 7, 1, 0],
  [365, 186, 137, 155, 153, 147, 101, 10, 8, 7, 2, 0],
  [365, 346, 341, 134, 152, 73, 195, 10, 8, 5, 7, 6],
  [329, 273, 154, 145, 58, 11, 6, 0],
  [369, 360, 347, 232, 298, 149, 145, 203, 106, 196, 54, 4, 1, 0],
  [185, 182, 347, 344, 340, 336, 132, 107, 58, 192, 10, 8, 7, 1],
  [185, 360, 340, 169, 299, 214, 203, 100, 97, 10, 8, 5, 9, 7, 2, 1],
  [185, 310, 293, 289, 106, 54, 11, 8, 4, 0],
  [367, 179, 173, 298, 293, 290, 203, 200, 101, 102, 10, 8, 9, 3],
  [331, 143, 168, 129, 199, 97, 96, 10, 8, 5, 3, 0],
  [364, 361, 347, 344, 173, 170, 155, 81, 200, 101, 192, 11, 6, 0],
  [364, 361, 175, 169, 296, 41, 200, 103, 192, 5, 6, 0],
  [187, 181, 323, 170, 336, 155, 294, 202, 197, 103, 11, 7],
  [184, 345, 299, 250, 145, 107, 101, 97, 8, 6],
  [282, 139, 130, 288, 200, 56, 12, 3],
  [363, 347, 320, 228, 145, 58, 96, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [186, 179, 344, 169, 246, 200, 54, 5, 6, 0]]

private def chk4 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (491, 1)] 15949437286545 31862420029440 493 0 wit4).isSome = true) := ⟨by decide +kernel⟩

private lemma main4 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (491, 1)] 493 0 1 :=
  run_sound chk4.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit5 : List (List ℕ) :=
  [[537, 265, 358, 389, 299, 296, 101, 289, 96, 8, 7, 2]]

private def chk5 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (491, 2)] 7831173707693595 15644512995471360 493 0 wit5).isSome = true) := ⟨by decide +kernel⟩

private lemma main5 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (491, 2)] 493 0 1 :=
  run_sound chk5.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit6 : List (List ℕ) :=
  []

private def chk6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 491 491 wit6).isSome = true) := ⟨by decide +kernel⟩

private lemma main6 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 491 491 2 :=
  run_sound chk6.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit7 : List (List ℕ) :=
  []

private def chk7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 493 499 wit7).isSome = true) := ⟨by decide +kernel⟩

private lemma main7 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 493 499 2 :=
  run_sound chk7.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit8 : List (List ℕ) :=
  [[370, 358, 367, 363, 347, 268, 296, 295, 291, 56, 11, 5, 1, 0],
  [370, 358, 283, 346, 322, 343, 86, 298, 295, 42, 200, 194, 193, 9, 2, 1],
  [370, 358, 330, 271, 298, 250, 76, 199, 192, 48],
  [370, 358, 279, 316, 44, 216, 193, 192, 5, 6, 1, 0],
  [370, 190, 346, 344, 270, 245, 288, 203, 194, 192, 9, 6],
  [370, 368, 355, 346, 315, 292, 288, 202, 200, 196, 192, 96, 7, 3],
  [370, 368, 362, 360, 348, 346, 322, 174, 298, 149, 145, 106, 7, 2, 1, 0],
  [370, 368, 186, 344, 172, 298, 296, 144, 199, 97, 10, 8, 2, 3],
  [370, 368, 346, 322, 170, 298, 250, 290, 202, 106, 98, 11, 10, 7, 2, 1],
  [370, 332, 360, 271, 250, 288, 107, 192, 96, 10, 5, 2, 6, 0],
  [370, 188, 186, 346, 322, 338, 132, 290, 202, 106, 29, 8, 7, 1],
  [370, 365, 277, 93, 298, 46, 216, 193, 11, 8, 1, 0],
  [370, 281, 360, 346, 232, 296, 150, 107, 194, 11, 8, 9, 3, 0],
  [370, 369, 325, 175, 133, 146, 53, 192, 10, 8, 5, 9, 7, 4, 2, 6],
  [370, 369, 360, 346, 269, 298, 151, 216, 97, 192, 2, 1],
  [370, 189, 351, 172, 336, 296, 243, 196, 7, 1],
  [370, 189, 179, 316, 80, 107, 57, 10, 4, 0],
  [370, 367, 277, 172, 336, 298, 154, 144, 102, 2, 6, 0],
  [370, 367, 360, 346, 141, 298, 145, 106, 98, 11],
  [370, 184, 181, 310, 226, 37, 199, 193, 11, 8, 3, 0],
  [370, 186, 360, 142, 336, 155, 297, 207, 199, 97, 2, 0],
  [370, 279, 178, 169, 298, 294, 202, 103, 10, 7, 2, 0],
  [370, 360, 348, 174, 298, 223, 202, 104, 198, 3],
  [334, 360, 180, 176, 136, 107, 201, 192, 11, 8, 4, 3],
  [286, 360, 180, 308, 298, 46, 144, 200, 14, 5],
  [286, 179, 88, 298, 224, 216, 52, 10, 8, 5, 9, 7, 6, 0],
  [190, 364, 181, 180, 134, 103, 193, 10, 8, 5, 7, 2, 1, 0],
  [190, 364, 263, 171, 298, 218, 106, 52, 1, 0],
  [190, 184, 181, 346, 341, 172, 336, 70, 144, 57, 10, 5, 4, 3],
  [190, 278, 345, 171, 132, 288, 202, 197, 8, 2, 1, 0],
  [190, 183, 341, 172, 336, 298, 293, 148, 107, 52, 10, 8, 5, 0],
  [368, 279, 178, 172, 336, 225, 144, 197, 103, 10, 2, 1],
  [332, 360, 179, 175, 154, 147, 144, 197, 24, 6, 1, 0],
  [365, 184, 361, 178, 169, 293, 146, 58, 192, 8, 9, 1],
  [365, 362, 346, 178, 172, 169, 299, 293, 147, 120, 26, 2],
  [365, 182, 179, 166, 293, 148, 107, 197, 103, 11, 8, 4],
  [365, 183, 324, 336, 155, 127, 202, 192, 12, 0],
  [353, 179, 237, 144, 100, 97, 8, 7, 6, 0],
  [281, 346, 177, 336, 83, 145, 202, 197, 198, 10, 5, 0],
  [188, 360, 323, 86, 80, 202, 197, 192, 10, 9],
  [369, 347, 178, 89, 336, 153, 204, 102, 8, 0],
  [333, 346, 169, 299, 250, 202, 106, 98, 96, 8, 4, 0],
  [185, 347, 238, 336, 298, 154, 197, 99, 10, 5, 6, 0],
  [367, 360, 239, 337, 298, 293, 40, 101, 192, 8, 7, 3],
  [364, 181, 179, 341, 338, 168, 150, 15, 2, 3],
  [364, 360, 346, 341, 86, 242, 106, 198, 5, 2, 1, 0],
  [187, 344, 343, 336, 155, 44, 98, 96, 5, 6],
  [362, 181, 179, 137, 293, 242, 101, 99, 8, 4, 1, 0],
  [362, 179, 268, 46, 105, 97, 10, 8, 5, 9, 2, 3],
  [184, 322, 169, 47, 123, 97, 11, 2, 6, 0],
  [186, 179, 344, 340, 169, 299, 298, 146, 203, 104, 192, 10, 9, 1]]

private def chk8 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (499, 1)] 16209305918505 32380508160000 501 0 wit8).isSome = true) := ⟨by decide +kernel⟩

private lemma main8 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (499, 1)] 501 0 1 :=
  run_sound chk8.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit9 : List (List ℕ) :=
  []

private def chk9 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (499, 2)] 8088443653333995 16157938332856320 501 0 wit9).isSome = true) := ⟨by decide +kernel⟩

private lemma main9 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (499, 2)] 501 0 1 :=
  run_sound chk9.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit10 : List (List ℕ) :=
  []

private def chk10 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 499 499 wit10).isSome = true) := ⟨by decide +kernel⟩

private lemma main10 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 499 499 2 :=
  run_sound chk10.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit11 : List (List ℕ) :=
  []

private def chk11 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 501 503 wit11).isSome = true) := ⟨by decide +kernel⟩

private lemma main11 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 501 503 2 :=
  run_sound chk11.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit12 : List (List ℕ) :=
  [[370, 358, 364, 346, 343, 270, 293, 289, 107, 11, 10, 6],
  [370, 358, 360, 348, 344, 340, 336, 298, 250, 221, 59, 193, 8, 9],
  [370, 358, 136, 298, 297, 120, 192, 24, 1, 0],
  [370, 368, 367, 360, 346, 244, 202, 106, 201, 193, 7, 6, 1, 0],
  [370, 368, 364, 360, 346, 176, 336, 131, 289, 203, 197, 195, 10, 5, 1, 0],
  [370, 368, 330, 173, 336, 312, 214, 50, 10, 8, 7, 0],
  [370, 368, 360, 346, 343, 336, 44, 202, 106, 197, 193, 10, 8, 5, 2, 1],
  [370, 284, 360, 341, 336, 298, 250, 202, 193, 10, 5, 1],
  [370, 188, 186, 143, 337, 298, 250, 153, 107, 199, 193, 12, 1, 0],
  [370, 188, 360, 346, 274, 336, 296, 288, 203, 33, 11, 5, 2, 1],
  [370, 281, 360, 324, 298, 154, 110, 103, 192, 96, 10, 4],
  [370, 369, 361, 238, 85, 149, 288, 107, 101, 49, 5, 2],
  [370, 285, 360, 346, 336, 155, 295, 107, 199, 10, 8, 7, 4, 0],
  [370, 189, 327, 175, 149, 78, 192, 5, 1, 0],
  [370, 189, 346, 176, 174, 299, 145, 53, 2, 3],
  [370, 367, 360, 346, 338, 251, 290, 288, 202, 192, 10, 8, 5, 9, 7, 3],
  [370, 187, 361, 95, 338, 216, 97, 10, 8, 9],
  [370, 187, 360, 348, 316, 82, 107, 101, 198, 4, 1, 0],
  [370, 326, 345, 231, 218, 99, 11, 8, 2, 0],
  [370, 360, 179, 345, 171, 152, 294, 202, 200, 194, 192, 10, 8, 5, 9, 7, 4, 6],
  [370, 178, 336, 251, 205, 31, 6, 0],
  [334, 360, 346, 176, 155, 153, 241, 201, 97, 10, 8, 5, 9, 7, 4, 1],
  [286, 360, 348, 175, 265, 297, 107, 20, 10, 5, 6, 0],
  [190, 355, 304, 153, 145, 202, 17, 10, 5, 0],
  [190, 283, 346, 178, 88, 298, 129, 202, 106, 57, 11, 5, 2, 1],
  [190, 184, 277, 341, 339, 298, 118, 106, 102, 9, 2, 1],
  [190, 184, 180, 341, 314, 293, 147, 144, 198, 192, 96, 2, 6, 0],
  [190, 366, 180, 178, 343, 298, 130, 288, 104, 194, 96, 8, 2, 0],
  [190, 183, 143, 336, 155, 293, 108, 11, 8, 2, 6, 0],
  [368, 327, 91, 293, 148, 144, 106, 7, 2, 1],
  [368, 178, 172, 155, 154, 147, 120, 198, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [365, 184, 277, 341, 342, 299, 248, 145, 199, 192, 10, 8, 6, 0],
  [365, 366, 360, 235, 293, 145, 144, 105, 99, 5, 2, 3],
  [365, 279, 178, 177, 298, 248, 202, 53, 192, 10, 8, 7, 2, 1],
  [365, 360, 179, 320, 336, 155, 82, 145, 106, 101, 192, 10, 8, 5, 7, 3],
  [353, 91, 125, 202, 106, 100, 12, 0],
  [188, 360, 180, 336, 298, 147, 22, 96, 8, 7, 4, 0],
  [369, 181, 95, 314, 46, 202, 197, 198, 192, 11, 7, 1],
  [369, 274, 169, 298, 75, 100, 11, 8, 4, 3],
  [185, 186, 321, 299, 245, 288, 203, 196, 99, 11, 5, 4],
  [185, 181, 323, 170, 293, 112, 196, 192, 10, 4, 1, 0],
  [367, 360, 263, 299, 154, 294, 107, 105, 99, 5, 2, 1],
  [364, 349, 340, 299, 116, 28, 8, 7],
  [187, 275, 85, 292, 202, 104, 14, 2],
  [362, 181, 360, 337, 296, 151, 203, 96, 8, 9],
  [366, 95, 169, 290, 145, 106, 98, 96, 10, 8, 5, 2],
  [282, 176, 169, 155, 152, 150, 107, 53, 48, 4, 1, 0],
  [279, 274, 298, 152, 20, 5, 4, 0],
  [186, 137, 83, 288, 106, 101, 97, 11, 9, 0],
  [536, 329, 490, 173, 155, 293, 76, 202, 196, 192, 8, 7, 4, 0]]

private def chk12 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (503, 1)] 16339240234485 32639552225280 505 0 wit12).isSome = true) := ⟨by decide +kernel⟩

private lemma main12 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (503, 1)] 505 0 1 :=
  run_sound chk12.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit13 : List (List ℕ) :=
  [[468, 265, 490, 434, 83, 385, 298, 101, 102, 11, 8, 9, 3, 0]]

private def chk13 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (503, 2)] 8218637837945955 16417759530332160 505 0 wit13).isSome = true) := ⟨by decide +kernel⟩

private lemma main13 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1), (503, 2)] 505 0 1 :=
  run_sound chk13.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit14 : List (List ℕ) :=
  []

private def chk14 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 503 503 wit14).isSome = true) := ⟨by decide +kernel⟩

private lemma main14 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 503 503 2 :=
  run_sound chk14.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit15 : List (List ℕ) :=
  []

private def chk15 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 505 509 wit15).isSome = true) := ⟨by decide +kernel⟩

private lemma main15 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 505 509 2 :=
  run_sound chk15.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit16 : List (List ℕ) :=
  [[370, 286, 361, 276, 337, 296, 247, 202, 200, 199, 193, 192, 8, 7],
  [370, 286, 360, 347, 341, 90, 296, 292, 240, 192, 96, 10, 8, 4],
  [370, 368, 364, 346, 238, 336, 312, 295, 150, 104, 25, 7],
  [370, 368, 362, 95, 338, 169, 145, 199, 50, 10, 8, 5, 7, 1],
  [370, 368, 88, 131, 61, 192, 96, 10, 5, 3],
  [370, 284, 346, 178, 133, 292, 199, 102, 8, 7, 1, 0],
  [370, 188, 360, 152, 202, 106, 31, 6, 1, 0],
  [370, 365, 363, 346, 316, 298, 249, 202, 197, 192, 96, 10, 8, 5, 9, 2, 6, 0],
  [370, 353, 179, 313, 127, 106, 98, 7, 2, 1],
  [370, 185, 360, 273, 149, 145, 200, 195, 10, 8, 5, 2],
  [370, 189, 183, 346, 269, 224, 202, 32, 192, 7, 2, 1],
  [370, 367, 186, 260, 248, 241, 200, 100, 96, 1],
  [370, 367, 183, 177, 85, 245, 288, 23, 97, 10, 8, 5, 2, 0],
  [370, 283, 360, 176, 336, 168, 223, 202, 200, 100, 192, 11, 4, 1],
  [370, 364, 346, 322, 229, 127, 202, 100, 8, 7],
  [370, 184, 360, 178, 336, 312, 153, 102, 7, 2],
  [370, 362, 360, 180, 176, 342, 299, 150, 34, 7, 4, 0],
  [370, 360, 276, 343, 296, 288, 144, 102, 11, 9, 1, 0],
  [286, 279, 94, 336, 264, 59, 18, 4, 1, 0],
  [286, 361, 346, 343, 336, 84, 205, 100, 96, 11, 10, 7, 1, 0],
  [286, 167, 336, 168, 145, 202, 106, 57, 10, 8, 2, 0],
  [190, 364, 181, 310, 168, 79, 59, 102, 24, 2],
  [190, 280, 346, 142, 336, 298, 242, 202, 104, 54, 8, 7, 6, 0],
  [190, 184, 181, 346, 345, 336, 155, 294, 202, 106, 194, 11, 5, 0],
  [190, 182, 178, 342, 168, 81, 202, 103, 97, 10, 8, 7, 1, 0],
  [190, 183, 180, 308, 130, 144, 106, 100, 192, 96, 10, 6],
  [190, 360, 345, 169, 298, 292, 205, 198, 192, 96, 5, 0],
  [368, 183, 347, 172, 264, 148, 73, 201, 30, 5, 6, 0],
  [332, 95, 265, 148, 288, 144, 192, 8, 9, 1],
  [365, 184, 360, 275, 169, 151, 107, 99, 96, 10, 5, 0],
  [365, 363, 347, 86, 125, 106, 196, 99, 96, 5, 1, 0],
  [365, 360, 346, 172, 155, 291, 196, 192, 10, 8, 5, 6, 1, 0],
  [281, 181, 346, 341, 342, 155, 292, 147, 36, 96, 10, 7, 3, 0],
  [188, 179, 235, 155, 74, 106, 198, 13, 6, 0],
  [369, 181, 347, 341, 172, 299, 212, 34, 48, 6, 1, 0],
  [285, 360, 347, 236, 336, 148, 144, 106, 97, 96, 10, 7, 6, 0],
  [185, 361, 268, 292, 145, 202, 58, 99, 24, 1],
  [185, 360, 178, 172, 299, 154, 148, 106, 196, 11, 8, 9],
  [367, 361, 179, 319, 298, 293, 294, 105, 11, 2],
  [367, 360, 179, 317, 47, 106, 196, 49, 5, 6, 1, 0],
  [364, 347, 344, 230, 293, 110, 99, 96, 5, 1],
  [362, 181, 179, 273, 336, 298, 149, 63, 50, 10, 8, 5, 7, 0],
  [182, 347, 293, 206, 10, 7],
  [327, 341, 315, 80, 107, 103, 192, 10, 8, 5, 6, 0],
  [180, 155, 77, 107, 29, 96, 7, 1],
  [512, 490, 487, 84, 203, 202, 198, 192, 11, 6, 1, 0],
  [539, 536, 378, 167, 408, 39, 101, 288, 11, 9, 1, 0]]

private def chk16 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 509 521 wit16).isSome = true) := ⟨by decide +kernel⟩

private lemma main16 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 509 521 2 :=
  run_sound chk16.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit17 : List (List ℕ) :=
  [[370, 368, 355, 88, 298, 291, 196, 193, 10, 8, 5, 7, 6, 0],
  [370, 368, 360, 348, 346, 269, 336, 312, 250, 217, 192, 96, 10, 8, 9, 6],
  [370, 284, 361, 347, 336, 298, 112, 53, 96, 4],
  [370, 365, 327, 269, 336, 298, 250, 244, 203, 56, 27, 7, 1, 0],
  [370, 329, 360, 271, 336, 296, 78, 202, 53, 192, 96, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [370, 185, 181, 268, 298, 118, 106, 54, 5, 2, 1, 0],
  [370, 185, 347, 272, 337, 298, 78, 202, 199, 102, 10, 8, 5, 9, 7, 4, 2, 6],
  [370, 285, 180, 173, 85, 247, 204, 102, 10, 7],
  [370, 367, 360, 348, 346, 137, 83, 220, 105, 193, 24, 6],
  [370, 187, 360, 276, 173, 298, 154, 246, 101, 11],
  [370, 280, 176, 267, 295, 288, 240, 200, 195, 10, 8, 2, 6, 0],
  [370, 184, 346, 343, 46, 107, 55, 8, 7, 1],
  [370, 366, 169, 296, 146, 103, 192, 11, 7, 1],
  [370, 181, 137, 155, 151, 240, 50, 10, 8, 0],
  [358, 275, 133, 222, 57, 10, 8, 5, 7, 6],
  [334, 360, 347, 174, 155, 81, 288, 59, 99, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [286, 276, 175, 336, 168, 288, 59, 103, 193, 11, 7, 6, 1, 0],
  [190, 184, 346, 308, 83, 288, 202, 58, 192, 4],
  [190, 362, 324, 171, 298, 125, 107, 105, 6, 0],
  [190, 366, 275, 271, 336, 152, 150, 106, 102, 24, 2, 0],
  [190, 183, 347, 174, 248, 73, 34, 8, 7, 3],
  [190, 180, 94, 169, 298, 154, 148, 144, 98, 10, 9, 3],
  [368, 362, 324, 336, 168, 248, 39, 97, 4, 3],
  [368, 181, 269, 250, 222, 198, 192, 11, 8, 3],
  [356, 346, 178, 172, 336, 250, 122, 103, 49, 8, 1, 0],
  [284, 361, 269, 82, 104, 52, 11, 7, 2, 1],
  [365, 350, 163, 116, 107, 103, 49, 8, 9, 0],
  [365, 325, 235, 46, 202, 32, 9, 0],
  [188, 181, 346, 236, 336, 79, 202, 104, 52, 10, 8, 4, 6, 0],
  [369, 181, 180, 336, 298, 73, 22, 2, 1, 0],
  [285, 181, 346, 316, 249, 107, 55, 96, 5, 6, 1, 0],
  [185, 360, 179, 308, 155, 72, 8, 7],
  [189, 327, 336, 227, 246, 202, 101, 97, 10, 8, 9, 0],
  [189, 277, 178, 172, 133, 292, 145, 202, 106, 52, 10, 8, 5, 7, 4, 0],
  [331, 178, 91, 252, 75, 198, 192, 11, 10, 2, 1, 0],
  [364, 181, 179, 309, 83, 106, 196, 49, 8, 7, 2, 0],
  [364, 346, 345, 336, 107, 196, 50, 10, 8, 7, 3, 0],
  [362, 181, 179, 272, 171, 84, 219, 197, 98, 5, 4, 3],
  [362, 95, 91, 245, 59, 19, 5, 4],
  [277, 137, 144, 101, 15, 2, 1, 0]]

private def chk17 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 521 523 wit17).isSome = true) := ⟨by decide +kernel⟩

private lemma main17 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 521 523 2 :=
  run_sound chk17.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit18 : List (List ℕ) :=
  [[370, 368, 94, 336, 298, 250, 78, 202, 52, 11, 7, 2],
  [370, 284, 360, 347, 269, 298, 250, 290, 288, 240, 57, 192, 11, 8, 9, 0],
  [370, 365, 277, 272, 87, 79, 288, 105, 192, 96, 9, 3],
  [370, 281, 181, 92, 336, 296, 208, 105, 192, 96, 10, 8, 5, 7, 3, 0],
  [370, 185, 346, 140, 81, 288, 194, 192, 10, 8, 5, 9, 7, 4, 2, 6],
  [370, 369, 85, 242, 202, 55, 192, 5],
  [370, 189, 360, 347, 233, 251, 220, 202, 195, 8, 2, 3],
  [370, 367, 94, 298, 153, 288, 240, 200, 48, 7, 2, 1],
  [370, 364, 360, 94, 336, 296, 75, 200, 102, 10, 8, 5, 9, 6],
  [370, 362, 360, 348, 346, 343, 264, 290, 144, 195, 10, 8, 5, 2],
  [370, 362, 275, 343, 245, 288, 216, 102, 11, 8, 6, 0],
  [370, 327, 237, 248, 75, 58, 30, 8, 1, 0],
  [370, 262, 251, 242, 107, 196, 10, 8, 5, 9, 1, 0],
  [334, 360, 345, 336, 298, 294, 101, 51, 8, 2, 1, 0],
  [286, 278, 272, 337, 154, 288, 203, 199, 192, 96, 10, 2],
  [190, 352, 178, 342, 155, 151, 288, 106, 8, 1],
  [190, 362, 342, 245, 104, 192, 48, 0],
  [190, 366, 180, 272, 169, 250, 242, 107, 101, 102, 9, 2],
  [190, 363, 179, 340, 148, 288, 202, 32, 10, 8, 5, 4],
  [190, 360, 348, 176, 336, 84, 222, 100, 10, 5, 1, 0],
  [368, 362, 178, 162, 77, 288, 29, 11, 8, 2],
  [368, 366, 180, 94, 298, 224, 58, 99, 96, 8, 7, 1],
  [368, 270, 82, 240, 105, 97, 10, 8, 5, 6],
  [284, 327, 272, 336, 83, 66, 19, 8, 4, 1],
  [284, 360, 178, 266, 298, 154, 291, 202, 200, 97, 8, 9, 1, 0],
  [365, 330, 141, 298, 154, 291, 202, 201, 11, 10, 9, 1],
  [365, 347, 272, 336, 155, 248, 101, 10, 7, 6, 1, 0],
  [188, 178, 266, 298, 130, 288, 202, 105, 193, 10, 9, 0],
  [369, 179, 227, 288, 202, 104, 198, 10, 8, 5, 7, 6],
  [285, 178, 169, 298, 249, 145, 108, 27, 1, 0],
  [189, 182, 173, 68, 107, 98, 10, 8, 5, 2, 6, 0],
  [189, 277, 307, 244, 107, 197, 198, 192, 10, 8, 2, 1],
  [189, 347, 266, 226, 145, 202, 106, 97, 10, 7, 6, 0],
  [364, 183, 178, 271, 154, 66, 33, 8, 9, 0],
  [364, 178, 177, 336, 155, 212, 106, 100, 96, 10, 8, 4, 1, 0],
  [187, 179, 235, 209, 107, 100, 192, 8, 9, 3],
  [362, 274, 90, 225, 97, 96, 10, 5, 6, 0],
  [366, 346, 340, 149, 58, 14, 5, 6],
  [239, 336, 292, 145, 106, 17, 2, 0]]

private def chk18 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 523 541 wit18).isSome = true) := ⟨by decide +kernel⟩

private lemma main18 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 523 541 2 :=
  run_sound chk18.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit19 : List (List ℕ) :=
  [[370, 281, 95, 229, 288, 202, 106, 199, 193, 8, 4, 3],
  [370, 189, 346, 272, 270, 77, 120, 49, 8, 2, 1, 0],
  [370, 367, 277, 274, 338, 336, 298, 248, 37, 19, 7, 3],
  [370, 283, 346, 322, 299, 247, 55, 192, 10, 4, 1, 0],
  [370, 364, 360, 179, 336, 298, 250, 64, 200, 27, 5, 3],
  [370, 362, 360, 348, 346, 177, 242, 202, 58, 50, 10, 8, 5, 9, 7, 4],
  [370, 277, 94, 250, 288, 144, 194, 192, 10, 8, 5, 9, 7, 6],
  [334, 360, 311, 313, 292, 57, 96, 2, 6, 0],
  [286, 278, 323, 315, 45, 202, 33, 8, 1, 0],
  [286, 282, 347, 269, 336, 227, 203, 194, 192, 96, 10, 8, 5, 7],
  [286, 360, 276, 164, 83, 146, 59, 199, 192, 96, 10, 7, 1, 0],
  [190, 278, 272, 312, 241, 202, 53, 192, 10, 8, 7, 1],
  [190, 186, 264, 297, 240, 103, 49, 5, 2, 1],
  [190, 183, 346, 266, 299, 249, 288, 202, 106, 57, 48, 2],
  [368, 362, 360, 346, 91, 251, 151, 288, 59, 57, 49, 8, 4, 1],
  [368, 361, 269, 226, 59, 52, 192, 10, 8, 2, 1, 0],
  [368, 360, 347, 168, 247, 288, 144, 56, 11, 10, 2, 0],
  [332, 360, 346, 268, 336, 149, 106, 16, 5, 2],
  [284, 183, 179, 309, 151, 288, 202, 200, 99, 10, 8, 5, 2, 3],
  [284, 271, 168, 151, 73, 201, 96, 10],
  [365, 366, 346, 178, 231, 76, 144, 56, 193, 10, 8, 5, 9, 2, 6, 0],
  [353, 344, 86, 298, 218, 197, 96, 9, 2, 1],
  [281, 183, 346, 343, 312, 73, 200, 198, 2, 3],
  [369, 361, 346, 340, 168, 224, 288, 202, 97, 10, 8, 5, 9, 1],
  [185, 361, 346, 317, 168, 224, 288, 202, 106, 194, 10, 6],
  [189, 279, 92, 244, 59, 199, 192, 11, 8, 0],
  [367, 360, 347, 86, 250, 289, 106, 103, 10, 8, 5, 9, 4, 1],
  [364, 181, 309, 250, 246, 107, 104, 198, 96, 5, 2, 1],
  [184, 361, 343, 154, 151, 104, 31, 10, 8, 5, 2, 1],
  [362, 346, 273, 228, 207, 11, 10, 4, 6, 0],
  [282, 236, 299, 130, 203, 103, 99, 11, 10, 6, 1, 0],
  [183, 276, 339, 298, 77, 288, 107, 104, 198, 96, 10, 8, 7, 2],
  [191, 453, 238, 154, 292, 121, 48, 3],
  [539, 190, 265, 140, 203, 384, 107, 105, 5, 2]]

private def chk19 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 541 547 wit19).isSome = true) := ⟨by decide +kernel⟩

private lemma main19 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 541 547 2 :=
  run_sound chk19.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit20 : List (List ℕ) :=
  [[370, 367, 360, 348, 346, 322, 315, 62, 52, 2],
  [370, 283, 274, 264, 245, 199, 195, 10, 8, 5, 9, 0],
  [370, 184, 346, 257, 83, 242, 35, 10, 8, 5, 4, 1],
  [370, 362, 360, 347, 127, 202, 53, 195, 9, 0],
  [370, 363, 346, 94, 306, 243, 202, 200, 55, 192, 96, 8, 4, 3],
  [334, 347, 341, 336, 300, 72, 57, 192, 96, 10, 9, 1],
  [286, 278, 347, 173, 336, 298, 128, 202, 58, 97, 10, 2, 6, 0],
  [286, 361, 346, 274, 88, 155, 110, 103, 96, 6, 1, 0],
  [286, 360, 180, 177, 336, 296, 147, 33, 11, 9, 1, 0],
  [190, 186, 95, 93, 336, 80, 202, 58, 192, 96, 2, 3],
  [190, 360, 276, 273, 299, 127, 202, 57, 8, 7],
  [368, 328, 346, 94, 154, 63, 199, 192, 48, 5, 3, 0],
  [368, 280, 275, 273, 85, 298, 76, 288, 201, 192, 10, 7, 3, 0],
  [368, 279, 142, 251, 223, 202, 106, 199, 97, 10, 8, 5, 4, 3],
  [284, 366, 176, 174, 70, 36, 98, 48],
  [284, 186, 347, 231, 77, 144, 21, 5, 6, 0],
  [284, 325, 172, 336, 298, 154, 147, 59, 199, 193, 1, 0],
  [365, 330, 94, 266, 298, 213, 202, 8, 7, 6, 1, 0],
  [365, 277, 346, 140, 154, 242, 202, 104, 99, 10, 5, 6],
  [365, 360, 179, 235, 154, 124, 58, 96, 2, 0],
  [281, 180, 233, 71, 107, 53, 97, 10, 7, 6],
  [369, 360, 344, 231, 148, 288, 202, 199, 8, 7],
  [185, 360, 348, 338, 250, 246, 10, 9, 6, 0],
  [189, 183, 347, 341, 135, 246, 101, 26, 8, 7],
  [367, 179, 232, 226, 144, 104, 194, 48, 7, 6, 1, 0],
  [364, 360, 347, 320, 168, 209, 202, 201, 99, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [184, 360, 179, 161, 298, 80, 145, 105, 11, 10, 9, 1],
  [282, 347, 341, 90, 298, 128, 201, 97, 11, 8, 3, 0],
  [183, 346, 319, 209, 58, 96, 10, 5, 4, 0],
  [274, 231, 153, 107, 201, 15]]

private def chk20 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 547 557 wit20).isSome = true) := ⟨by decide +kernel⟩

private lemma main20 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 547 557 2 :=
  run_sound chk20.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit21 : List (List ℕ) :=
  [[370, 278, 276, 341, 298, 40, 55, 10, 8, 5, 6, 0],
  [370, 325, 93, 336, 298, 250, 62, 53, 18, 7, 4, 0],
  [370, 360, 94, 336, 84, 247, 288, 72, 199, 10, 8, 7, 1, 0],
  [286, 280, 360, 179, 303, 295, 72, 199, 49, 8, 7, 2, 1, 0],
  [286, 363, 346, 238, 252, 288, 57, 193, 10, 8, 7, 1],
  [286, 346, 238, 336, 250, 112, 104, 96, 9, 1],
  [190, 360, 275, 259, 250, 124, 57, 10, 8, 5, 9, 2, 6, 0],
  [190, 346, 175, 83, 153, 202, 58, 193, 11, 7, 2, 0],
  [368, 280, 275, 93, 336, 84, 150, 34, 11, 8, 4, 0],
  [368, 278, 276, 233, 298, 292, 59, 52, 10, 8, 5, 9, 6, 0],
  [368, 186, 177, 298, 249, 73, 200, 194, 192, 10, 8, 5, 9, 4, 1, 0],
  [368, 183, 319, 155, 246, 106, 193, 5, 6, 0],
  [284, 186, 275, 235, 250, 79, 240, 104, 198, 96],
  [188, 186, 346, 272, 87, 76, 288, 57, 97, 5, 6, 0],
  [188, 183, 179, 259, 298, 75, 106, 54, 11, 5, 2, 1],
  [365, 360, 179, 169, 152, 75, 58, 98, 10, 8, 5, 4],
  [281, 363, 272, 230, 127, 202, 58, 51, 10, 8, 5, 9, 7, 4, 2, 6],
  [281, 360, 269, 85, 130, 288, 53, 192, 96, 8, 7, 2],
  [369, 360, 348, 138, 247, 288, 202, 58, 198, 10, 8, 9, 2, 1],
  [285, 274, 266, 168, 291, 197, 50, 10, 8, 5, 9, 7, 4, 1],
  [189, 277, 346, 269, 265, 298, 77, 202, 58, 97, 10, 8, 9, 3],
  [367, 360, 276, 235, 296, 288, 107, 53, 192, 48, 8, 3],
  [283, 275, 264, 127, 106, 16, 8, 2, 6, 0],
  [184, 181, 272, 174, 148, 288, 106, 98, 11, 10, 3, 0],
  [366, 346, 173, 85, 154, 241, 53, 10, 8, 5, 9, 2, 6, 0],
  [360, 275, 259, 145, 202, 104, 102, 10, 8, 5, 4, 1]]

private def chk21 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 557 563 wit21).isSome = true) := ⟨by decide +kernel⟩

private lemma main21 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 557 563 2 :=
  run_sound chk21.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit22 : List (List ℕ) :=
  [[334, 360, 346, 272, 251, 290, 58, 98, 11, 5, 6, 0],
  [286, 328, 274, 87, 290, 203, 196, 11, 10, 4, 6, 0],
  [286, 362, 346, 272, 339, 298, 250, 112, 199, 193, 48, 8, 4, 3],
  [286, 180, 245, 240, 56, 192, 96, 10, 3, 0],
  [190, 344, 131, 219, 57, 97, 5, 1],
  [368, 280, 360, 275, 88, 264, 293, 39, 7, 2, 1, 0],
  [368, 184, 347, 309, 298, 212, 202, 56, 11, 8, 2, 0],
  [368, 278, 272, 264, 246, 59, 193, 10, 8, 5, 9, 7, 4, 6],
  [368, 277, 346, 272, 270, 298, 214, 72, 56, 10, 8, 5, 9, 7, 6, 0],
  [356, 239, 90, 83, 294, 194, 10, 8, 5, 2],
  [332, 275, 91, 298, 128, 107, 103, 11, 8, 7],
  [284, 347, 93, 85, 248, 202, 32, 48],
  [365, 344, 169, 152, 59, 98, 10, 8, 5, 9, 4, 0],
  [329, 95, 338, 336, 83, 223, 202, 201, 192, 6, 1, 0],
  [281, 279, 336, 250, 145, 202, 52, 5, 4, 3],
  [369, 360, 276, 87, 247, 288, 59, 105, 48, 8, 3, 0],
  [185, 360, 346, 233, 149, 288, 202, 196, 10, 8, 1, 0],
  [185, 137, 64, 56, 192, 24],
  [367, 277, 178, 170, 298, 244, 288, 202, 101, 11, 10, 7, 2, 0],
  [367, 269, 296, 243, 202, 58, 198, 10, 5, 3],
  [283, 272, 267, 298, 248, 111, 199, 192, 48, 4, 6, 0],
  [280, 272, 337, 243, 29, 8, 7, 6, 1, 0],
  [182, 179, 343, 154, 244, 106, 50, 48, 7, 0],
  [360, 347, 173, 171, 127, 202, 58, 98, 192, 10, 7, 6, 1, 0]]

private def chk22 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 563 569 wit22).isSome = true) := ⟨by decide +kernel⟩

private lemma main22 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 563 569 2 :=
  run_sound chk22.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit23 : List (List ℕ) :=
  [[286, 362, 360, 341, 87, 251, 81, 203, 21, 10],
  [286, 327, 339, 82, 290, 72, 196, 192, 11, 2, 1, 0],
  [368, 283, 360, 346, 92, 133, 42, 104, 192, 24],
  [368, 280, 360, 238, 251, 81, 289, 103, 11, 7],
  [368, 278, 360, 344, 313, 112, 56, 54, 11, 5, 2, 1],
  [368, 330, 269, 265, 250, 290, 202, 56, 193, 11, 10, 2, 1, 0],
  [368, 360, 348, 273, 336, 83, 69, 202, 199, 99, 6, 0],
  [284, 362, 346, 236, 168, 148, 202, 106, 57, 192, 5, 6, 1, 0],
  [284, 282, 275, 271, 85, 81, 121, 199, 192, 11, 10, 6],
  [284, 279, 347, 88, 300, 241, 202, 17, 10, 8, 5, 7, 4, 0],
  [188, 276, 271, 229, 81, 288, 202, 101, 192, 8, 2, 3],
  [281, 361, 346, 232, 126, 55, 10, 7, 6, 0],
  [281, 360, 276, 175, 247, 37, 54, 10, 8, 5, 7, 1],
  [369, 179, 256, 248, 122, 104, 102, 5, 2, 3],
  [285, 361, 271, 298, 118, 107, 29, 11, 10, 9, 6, 0],
  [189, 277, 95, 343, 85, 152, 243, 203, 48, 2],
  [189, 360, 275, 89, 298, 288, 202, 104, 98, 11, 9, 0],
  [283, 360, 238, 85, 298, 293, 144, 101, 97, 7, 2, 1],
  [364, 311, 298, 245, 73, 197, 195, 11, 5, 6, 1, 0],
  [184, 360, 180, 269, 171, 298, 248, 147, 202, 106, 194, 10, 7, 2, 1, 0],
  [354, 237, 251, 244, 107, 197, 51, 10, 8, 7, 1, 0],
  [324, 136, 248, 197, 192, 10, 8, 5, 3, 0],
  [286, 361, 346, 272, 298, 248, 242, 72, 101, 10, 8, 2, 6, 0],
  [368, 187, 93, 169, 74, 59, 199, 192, 10, 8, 9, 0],
  [368, 362, 277, 272, 270, 264, 248, 288, 59, 103, 10, 8, 5, 1],
  [368, 282, 348, 267, 250, 76, 240, 104, 192, 6, 1, 0],
  [368, 363, 259, 82, 246, 199, 49, 6, 1, 0],
  [368, 346, 271, 229, 79, 120, 10, 8, 5, 7, 2, 0],
  [284, 278, 95, 343, 298, 82, 288, 106, 193, 10, 6, 0],
  [284, 279, 275, 137, 83, 249, 202, 106, 55, 4, 6, 0],
  [284, 361, 94, 85, 247, 288, 72, 98, 11, 7, 4, 0],
  [365, 317, 82, 241, 35, 49, 9, 0],
  [281, 360, 275, 271, 133, 79, 288, 72, 52, 192, 10, 8, 7, 6, 1, 0],
  [281, 274, 264, 247, 288, 203, 97, 10, 8, 7, 1, 0],
  [333, 307, 152, 288, 203, 55, 192, 2, 1, 0],
  [285, 360, 346, 272, 266, 251, 290, 240, 104, 10, 8, 9, 6, 0],
  [189, 360, 269, 336, 83, 295, 59, 199, 192, 4],
  [367, 361, 346, 267, 298, 296, 294, 202, 55, 192, 11, 4, 6, 0],
  [364, 360, 95, 340, 215, 145, 106, 100, 192, 10, 4, 0],
  [280, 360, 180, 321, 298, 293, 74, 53, 97, 10, 8, 5, 9, 7, 4, 6],
  [362, 360, 341, 265, 245, 73, 202, 17, 10, 4, 1, 0],
  [363, 274, 264, 149, 288, 59, 199, 192, 11, 8, 4, 0],
  [236, 443, 137, 341, 73, 106, 28, 4]]

private def chk23 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 569 577 wit23).isSome = true) := ⟨by decide +kernel⟩

private lemma main23 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 569 577 2 :=
  run_sound chk23.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit24 : List (List ℕ) :=
  [[368, 362, 360, 348, 346, 93, 85, 298, 77, 73, 202, 54, 11, 10, 7, 6, 1, 0],
  [368, 282, 323, 230, 81, 202, 52, 192, 11, 8, 7, 6],
  [368, 360, 346, 94, 264, 81, 288, 202, 106, 55, 193, 10, 5, 2, 1, 0],
  [356, 275, 314, 248, 246, 288, 197, 49, 3, 0],
  [284, 278, 95, 343, 83, 249, 35, 10, 8, 5, 2, 3],
  [284, 349, 270, 251, 79, 202, 52, 9],
  [188, 361, 178, 298, 248, 39, 55, 96, 3, 0],
  [188, 360, 276, 265, 249, 73, 202, 58, 192, 96, 5, 4],
  [281, 183, 274, 232, 250, 79, 61, 51, 11, 10, 2, 0],
  [185, 346, 177, 298, 151, 59, 199, 10, 4, 0],
  [285, 361, 346, 343, 336, 298, 80, 210, 33, 11, 4, 1],
  [285, 167, 336, 299, 242, 240, 33, 8, 4, 0],
  [367, 361, 346, 176, 171, 248, 289, 202, 106, 52, 192, 10, 8, 9],
  [331, 321, 252, 73, 197, 10, 8, 6, 1, 0],
  [283, 181, 269, 265, 250, 151, 144, 193, 10, 0],
  [184, 276, 89, 85, 245, 289, 97, 10, 8, 7, 1, 0],
  [278, 360, 95, 172, 250, 289, 194, 96, 8, 9, 1, 0],
  [327, 267, 155, 240, 106, 97, 10, 8, 5, 9, 1, 0],
  [371, 281, 457, 176, 227, 75, 104, 30, 8, 3],
  [539, 533, 183, 242, 394, 386, 107, 50, 10, 2, 6, 0]]

private def chk24 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 577 587 wit24).isSome = true) := ⟨by decide +kernel⟩

private lemma main24 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 577 587 2 :=
  run_sound chk24.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit25 : List (List ℕ) :=
  [[332, 273, 339, 298, 109, 194, 192, 10, 6, 0],
  [284, 282, 276, 343, 242, 72, 53, 192, 96, 4, 6, 0],
  [284, 279, 276, 85, 298, 80, 73, 202, 11, 10, 9, 0],
  [188, 360, 275, 271, 133, 244, 202, 53, 49, 5, 2, 0],
  [353, 346, 140, 312, 78, 56, 50, 192, 11, 2],
  [281, 282, 276, 177, 250, 151, 202, 99, 9, 2],
  [281, 327, 90, 82, 79, 106, 51, 8, 9, 1],
  [285, 183, 272, 169, 249, 219, 56, 99, 10, 8, 5, 1],
  [367, 361, 92, 265, 80, 289, 59, 198, 11, 5, 4, 0],
  [367, 360, 347, 298, 70, 100, 48, 8, 7, 6, 1, 0],
  [283, 361, 95, 270, 296, 246, 203, 8, 7, 2],
  [364, 180, 273, 336, 298, 248, 242, 49, 2, 3],
  [184, 360, 346, 337, 298, 295, 75, 194, 192, 10, 7, 0],
  [362, 360, 95, 314, 250, 151, 288, 201, 10, 8, 5, 9, 7, 4, 2, 0],
  [277, 274, 259, 250, 122, 199, 192, 8, 7, 3],
  [232, 127, 202, 58, 196, 192, 8, 0],
  [284, 360, 276, 93, 87, 298, 292, 240, 200, 192, 96, 8, 4, 1],
  [284, 310, 336, 248, 58, 52, 49, 10, 8, 2, 6, 0],
  [353, 336, 299, 44, 202, 57, 54, 2, 6, 0],
  [369, 279, 276, 92, 253, 110, 50, 10, 6, 0],
  [369, 360, 347, 135, 79, 73, 202, 105, 10, 8, 5, 7, 4, 0],
  [369, 142, 298, 76, 288, 59, 52, 49, 10, 7],
  [189, 347, 90, 298, 129, 202, 58, 49, 10, 8, 5, 2],
  [283, 277, 95, 319, 83, 295, 288, 72, 201, 51, 11, 5, 6, 0],
  [283, 360, 346, 94, 146, 104, 49, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [352, 269, 265, 298, 296, 123, 56, 51, 48, 8, 2, 0],
  [184, 274, 85, 250, 288, 202, 200, 54, 11, 8, 2, 1],
  [182, 95, 273, 298, 248, 104, 49, 10, 5, 3],
  [363, 95, 256, 296, 145, 104, 193, 8, 4, 3]]

private def chk25 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 587 599 wit25).isSome = true) := ⟨by decide +kernel⟩

private lemma main25 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 587 599 2 :=
  run_sound chk25.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit26 : List (List ℕ) :=
  [[329, 348, 298, 245, 288, 202, 56, 51, 48, 10, 2, 3],
  [369, 279, 347, 85, 47, 66, 192, 10, 8, 4, 6, 0],
  [281, 310, 264, 82, 76, 240, 22, 11, 10, 2],
  [285, 327, 271, 298, 241, 202, 52, 49, 11, 4, 6, 0],
  [285, 361, 346, 260, 250, 78, 60, 192, 96, 10, 7, 2],
  [367, 346, 308, 156, 289, 202, 56, 194, 192, 8, 4, 1],
  [280, 277, 346, 272, 336, 84, 149, 202, 58, 52, 192, 8, 7, 1],
  [280, 360, 346, 303, 290, 107, 54, 7, 2, 1],
  [362, 348, 85, 250, 45, 59, 57, 49, 10, 9, 3, 0],
  [282, 179, 336, 131, 78, 72, 58, 48, 5, 6, 1, 0],
  [360, 276, 273, 156, 240, 199, 193, 8, 7, 1],
  [179, 338, 336, 225, 56, 98, 10, 8, 5, 9, 2, 3],
  [369, 325, 91, 336, 248, 124, 200, 11, 8, 7, 6, 0],
  [285, 282, 360, 136, 248, 291, 28, 10, 9, 6],
  [285, 361, 346, 236, 298, 81, 288, 23, 192, 7, 2, 0],
  [285, 360, 276, 271, 265, 298, 248, 242, 59, 21, 10, 8, 7, 6],
  [283, 361, 275, 272, 255, 202, 58, 100, 11, 4, 1, 0],
  [280, 360, 161, 298, 295, 289, 59, 54, 10, 8, 7, 6, 1, 0],
  [184, 95, 271, 336, 84, 152, 240, 106, 51, 11, 5, 2, 6, 0],
  [366, 360, 95, 337, 250, 79, 241, 202, 201, 51, 10, 5, 3, 0],
  [279, 95, 237, 298, 152, 288, 202, 53, 192, 10, 8, 7, 6, 0],
  [310, 336, 245, 206, 199, 5, 2, 3],
  [285, 360, 276, 272, 268, 84, 75, 55, 11, 10, 1, 0],
  [367, 279, 275, 92, 90, 299, 79, 202, 200, 18, 2, 1],
  [367, 277, 275, 92, 339, 207, 199, 192, 24, 0],
  [352, 238, 336, 296, 246, 59, 56, 194, 11, 9, 2, 1],
  [366, 276, 343, 336, 249, 73, 104, 192, 7, 6],
  [282, 360, 345, 90, 148, 194, 11, 10, 3, 0],
  [183, 343, 85, 296, 246, 202, 58, 96, 7, 2],
  [466, 178, 85, 392, 144, 52, 49, 10, 1, 0],
  [538, 273, 456, 136, 317, 295, 49, 10, 7, 6, 1, 0],
  [331, 275, 336, 251, 79, 240, 58, 52, 11, 8, 2, 0],
  [283, 361, 95, 175, 290, 240, 56, 98, 7, 6],
  [362, 360, 346, 92, 298, 211, 194, 192, 48, 8, 9, 1],
  [361, 308, 84, 247, 58, 198, 48, 10, 3, 0],
  [360, 180, 337, 298, 225, 57, 54, 11, 10, 4, 6, 0],
  [283, 95, 257, 295, 288, 72, 55, 49, 10, 8],
  [366, 346, 90, 298, 248, 240, 202, 28, 3, 0],
  [273, 159, 45, 59, 105, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [282, 179, 336, 298, 296, 289, 200, 52, 5, 6, 1, 0]]

private def chk26 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 32483578995 64761016320 599 0 wit26).isSome = true) := ⟨by decide +kernel⟩

private lemma main26 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 1)] 599 0 2 :=
  run_sound chk26.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit27 : List (List ℕ) :=
  [[552, 538, 532, 491, 490, 247, 241, 443, 104, 56, 11, 5, 4, 3],
  [536, 265, 395, 483, 480, 440, 432, 298, 152, 150, 144, 4]]

private def chk27 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 15559634338605 31020661736064 481 499 wit27).isSome = true) := ⟨by decide +kernel⟩

private lemma main27 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 481 499 2 :=
  run_sound chk27.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit28 : List (List ℕ) :=
  []

private def chk28 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 15559634338605 31020661736064 499 503 wit28).isSome = true) := ⟨by decide +kernel⟩

private lemma main28 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 499 503 2 :=
  run_sound chk28.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit29 : List (List ℕ) :=
  [[552, 532, 409, 247, 200, 296, 145, 144, 10, 7, 6, 0],
  [516, 265, 251, 209, 197, 193, 299, 293, 146, 288, 10, 8, 5, 9, 4, 3]]

private def chk29 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 15559634338605 31020661736064 503 521 wit29).isSome = true) := ⟨by decide +kernel⟩

private lemma main29 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 503 521 2 :=
  run_sound chk29.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit30 : List (List ℕ) :=
  [[552, 477, 248, 199, 192, 22, 48, 5, 1, 0]]

private def chk30 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 15559634338605 31020661736064 521 547 wit30).isSome = true) := ⟨by decide +kernel⟩

private lemma main30 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 521 547 2 :=
  run_sound chk30.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit31 : List (List ℕ) :=
  []

private def chk31 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 15559634338605 31020661736064 547 569 wit31).isSome = true) := ⟨by decide +kernel⟩

private lemma main31 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 547 569 2 :=
  run_sound chk31.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit32 : List (List ℕ) :=
  [[275, 230, 218, 165, 296, 51, 7, 2, 1, 0],
  [552, 274, 410, 264, 242, 202, 37, 50, 10, 5, 6, 0],
  [536, 534, 490, 391, 480, 197, 432, 57, 49, 8, 9, 3],
  [276, 535, 409, 466, 480, 442, 344, 157, 52, 12, 6, 0],
  [418, 412, 528, 395, 120, 338, 298, 53, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1]]

private def chk32 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 15559634338605 31020661736064 569 0 wit32).isSome = true) := ⟨by decide +kernel⟩

private lemma main32 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (479, 2)] 569 0 2 :=
  run_sound chk32.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit33 : List (List ℕ) :=
  []

private def chk33 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 469 479 wit33).isSome = true) := ⟨by decide +kernel⟩

private lemma main33 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 469 479 3 :=
  run_sound chk33.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit34 : List (List ℕ) :=
  []

private def chk34 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 481 487 wit34).isSome = true) := ⟨by decide +kernel⟩

private lemma main34 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 481 487 3 :=
  run_sound chk34.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit35 : List (List ℕ) :=
  [[370, 358, 367, 362, 347, 344, 259, 296, 288, 240, 35, 8, 9, 0],
  [370, 358, 367, 363, 346, 336, 156, 241, 102, 0],
  [370, 358, 187, 346, 344, 343, 313, 293, 289, 203, 200, 19],
  [370, 358, 186, 341, 234, 296, 122, 200, 194, 24, 3, 0],
  [370, 358, 361, 360, 344, 163, 224, 202, 106, 51],
  [370, 368, 367, 363, 346, 344, 339, 298, 296, 126, 197, 193, 24, 2],
  [370, 368, 331, 239, 336, 215, 37, 194, 11, 10, 4, 0],
  [370, 368, 362, 360, 324, 338, 336, 298, 288, 103, 192, 10, 8, 6, 1, 0],
  [370, 368, 363, 346, 178, 337, 154, 145, 106, 194, 192, 11, 10, 7],
  [370, 356, 347, 176, 171, 296, 122, 106, 192, 9],
  [370, 332, 360, 179, 339, 296, 144, 199, 102, 11, 5, 4],
  [370, 188, 363, 179, 139, 299, 151, 288, 36, 194, 1, 0],
  [370, 365, 360, 348, 346, 344, 336, 312, 298, 288, 240, 106, 100, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [370, 281, 140, 224, 288, 144, 197, 192, 10, 4, 1, 0],
  [370, 369, 181, 344, 337, 155, 288, 202, 196, 96, 8, 2, 6, 0],
  [370, 369, 180, 321, 298, 296, 290, 100, 10, 8, 5, 9, 1, 0],
  [370, 189, 183, 347, 342, 209, 104, 28, 7, 3],
  [370, 189, 137, 40, 202, 34, 97, 10, 9, 1],
  [370, 367, 181, 345, 337, 153, 144, 200, 102, 24, 4, 1],
  [370, 367, 180, 177, 336, 250, 203, 199, 193, 10, 3, 0],
  [370, 184, 360, 180, 178, 175, 336, 154, 107, 100, 192, 10, 8, 5, 9, 7, 1, 0],
  [370, 186, 347, 138, 130, 217, 20, 10, 8, 5, 2, 3],
  [370, 183, 180, 303, 290, 203, 194, 10, 7, 6],
  [370, 360, 179, 175, 336, 155, 152, 288, 36, 194, 96, 8, 2, 3],
  [334, 361, 171, 155, 295, 144, 106, 193, 10, 8, 6, 0],
  [190, 189, 346, 178, 340, 229, 122, 105, 193, 5, 4, 0],
  [190, 367, 181, 180, 337, 154, 294, 144, 106, 31, 8, 7, 2, 1],
  [190, 364, 181, 322, 337, 148, 144, 106, 194, 10, 8, 5, 9, 7, 6, 0],
  [190, 364, 178, 297, 147, 107, 28, 10, 8, 5, 9, 4, 1, 0],
  [190, 184, 360, 180, 322, 133, 202, 106, 192, 10, 3, 0],
  [190, 366, 347, 346, 172, 251, 288, 144, 201, 192, 96, 9],
  [190, 325, 317, 298, 154, 144, 100, 96, 10, 7, 6, 0],
  [368, 183, 360, 173, 298, 148, 35, 10, 8, 5, 7, 6],
  [332, 181, 173, 168, 226, 288, 202, 200, 97, 96, 4, 3],
  [365, 184, 181, 347, 317, 336, 299, 224, 288, 202, 197, 198, 24, 6, 1, 0],
  [365, 350, 340, 312, 216, 99, 96, 10, 8, 7],
  [365, 182, 257, 298, 153, 144, 101, 25, 9, 0],
  [365, 183, 179, 173, 169, 155, 154, 148, 107, 196, 49, 11, 6, 0],
  [353, 339, 298, 292, 288, 202, 196, 26, 7, 1],
  [188, 361, 169, 299, 293, 40, 101, 195, 10, 5, 1, 0],
  [188, 360, 178, 177, 138, 154, 124, 202, 197, 99, 10, 8, 5, 3],
  [369, 143, 169, 147, 106, 105, 11, 5, 6, 0],
  [333, 346, 176, 299, 298, 148, 288, 106, 198, 192, 7, 6, 1, 0],
  [185, 179, 169, 152, 145, 203, 106, 198, 96, 48, 10, 6, 1, 0],
  [367, 360, 344, 169, 154, 148, 145, 35, 198, 8, 2, 3],
  [364, 181, 268, 148, 203, 197, 97, 96, 7, 2, 1, 0],
  [364, 347, 344, 343, 299, 127, 202, 105, 97, 10, 8, 2, 6, 0],
  [362, 181, 347, 344, 169, 299, 127, 200, 101, 102, 96, 10, 2, 3],
  [362, 360, 311, 299, 298, 290, 197, 16, 2, 3],
  [350, 89, 295, 196, 102, 8, 1, 0],
  [366, 360, 233, 336, 296, 149, 288, 202, 200, 30, 10, 6],
  [186, 321, 226, 103, 97, 10, 4, 1]]

private def chk35 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1), (491, 1)] 16215816197385 32393460363264 493 0 wit35).isSome = true) := ⟨by decide +kernel⟩

private lemma main35 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1), (491, 1)] 493 0 1 :=
  run_sound chk35.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit36 : List (List ℕ) :=
  []

private def chk36 : PLift ((go 1 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1), (491, 2)] 7961965752916035 15905254878729216 493 0 wit36).isSome = true) := ⟨by decide +kernel⟩

private lemma main36 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1), (491, 2)] 493 0 1 :=
  run_sound chk36.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit37 : List (List ℕ) :=
  []

private def chk37 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 489 491 wit37).isSome = true) := ⟨by decide +kernel⟩

private lemma main37 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 489 491 2 :=
  run_sound chk37.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit38 : List (List ℕ) :=
  []

private def chk38 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 493 499 wit38).isSome = true) := ⟨by decide +kernel⟩

private lemma main38 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 493 499 2 :=
  run_sound chk38.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit39 : List (List ℕ) :=
  [[370, 358, 364, 360, 347, 89, 296, 290, 61, 194, 192, 10, 2, 1],
  [370, 358, 362, 324, 90, 65, 202, 106, 197, 193, 192, 8, 9, 3],
  [370, 334, 360, 257, 298, 226, 289, 200, 194, 97, 8, 3],
  [370, 286, 360, 346, 260, 299, 41, 203, 98, 10, 7, 6],
  [370, 368, 364, 360, 180, 343, 336, 156, 289, 203, 32, 24, 4, 0],
  [370, 368, 362, 360, 348, 340, 46, 289, 35, 192, 96, 10, 4, 1],
  [370, 368, 360, 346, 322, 93, 296, 127, 203, 103, 192, 96, 7, 2],
  [370, 284, 347, 309, 298, 130, 288, 202, 106, 101, 192, 24, 7, 0],
  [370, 188, 181, 307, 296, 62, 101, 99, 10, 6],
  [370, 188, 180, 141, 155, 291, 104, 193, 11, 10, 4, 0],
  [370, 365, 360, 346, 322, 337, 154, 294, 195, 5, 1, 0],
  [370, 185, 181, 178, 337, 298, 224, 288, 203, 194, 192, 96, 10, 8, 7, 0],
  [370, 285, 179, 170, 168, 145, 104, 98, 10, 8, 5, 9, 2, 0],
  [370, 189, 360, 343, 227, 146, 107, 199, 99, 8, 2, 0],
  [370, 367, 186, 228, 150, 200, 11, 5, 3, 0],
  [370, 367, 239, 336, 298, 293, 288, 202, 103, 192, 96, 10, 8, 6, 1, 0],
  [370, 187, 360, 320, 298, 149, 147, 101, 99, 10, 5, 2],
  [370, 184, 181, 346, 178, 138, 296, 147, 202, 106, 199, 193, 10, 8, 5, 9, 4, 0],
  [370, 184, 360, 142, 336, 252, 219, 200, 100, 10, 8, 5, 9, 7, 2, 0],
  [370, 361, 346, 178, 340, 298, 295, 202, 106, 199, 192, 10, 8, 5, 6, 0],
  [334, 360, 180, 344, 336, 168, 127, 202, 105, 195, 2, 1],
  [334, 346, 322, 231, 130, 288, 19, 10, 2, 1],
  [286, 141, 152, 147, 107, 102, 5, 2, 1, 0],
  [190, 364, 183, 346, 177, 298, 38, 104, 10, 8, 5, 9, 7, 0],
  [190, 364, 346, 310, 132, 124, 202, 200, 98, 8, 7, 3],
  [190, 328, 320, 131, 150, 106, 199, 193, 5, 6, 1, 0],
  [190, 366, 180, 260, 298, 224, 36, 98, 8, 9, 3, 0],
  [190, 363, 180, 171, 70, 106, 103, 192, 10, 8, 5, 4],
  [190, 181, 179, 237, 221, 202, 104, 97, 8, 3],
  [368, 363, 179, 177, 293, 40, 101, 96, 10, 1],
  [356, 346, 341, 337, 122, 97, 96, 7, 6, 0],
  [365, 184, 361, 317, 336, 84, 147, 202, 106, 57, 10, 8, 7, 1],
  [365, 366, 178, 170, 153, 288, 107, 196, 8, 4, 1, 0],
  [365, 181, 347, 142, 169, 168, 197, 55, 8, 2, 1, 0],
  [353, 316, 154, 294, 144, 197, 192, 10],
  [188, 181, 237, 299, 118, 202, 106, 196, 99, 11, 10, 7, 6, 0],
  [188, 340, 229, 292, 121, 53, 10, 8, 2, 1],
  [357, 167, 336, 227, 147, 144, 196, 97, 96, 10, 8, 5],
  [185, 186, 346, 318, 210, 105, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [185, 181, 347, 178, 336, 147, 144, 33, 96, 2, 6, 0],
  [367, 327, 178, 137, 299, 154, 76, 197, 14, 6],
  [367, 349, 234, 150, 101, 98, 3, 0],
  [364, 181, 179, 344, 337, 130, 203, 102, 8, 3],
  [187, 179, 178, 298, 293, 206, 100, 97, 10, 8, 5, 7],
  [366, 346, 343, 253, 114, 97, 96, 10, 8, 5, 9, 2],
  [182, 360, 346, 343, 87, 153, 288, 106, 28, 10, 8, 9],
  [181, 346, 260, 155, 290, 203, 29, 96, 10, 6, 1, 0],
  [360, 344, 141, 155, 224, 107, 32, 96, 10, 8, 7, 2, 1, 0],
  [467, 265, 490, 140, 216, 148, 106, 28, 7, 6]]

private def chk39 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 499 503 wit39).isSome = true) := ⟨by decide +kernel⟩

private lemma main39 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 499 503 2 :=
  run_sound chk39.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit40 : List (List ℕ) :=
  [[370, 358, 363, 346, 341, 342, 298, 293, 240, 194, 192, 8, 9, 0],
  [370, 190, 325, 92, 336, 298, 250, 41, 288, 195, 2, 1],
  [370, 190, 360, 344, 343, 125, 199, 193, 10, 8, 9, 2],
  [370, 368, 362, 361, 346, 343, 159, 242, 202, 17, 10, 8, 7, 2, 1, 0],
  [370, 368, 186, 346, 322, 343, 162, 213, 202, 199, 99, 10, 8, 4, 1, 0],
  [370, 332, 346, 134, 296, 294, 53, 10, 8, 9, 3, 0],
  [370, 188, 181, 346, 141, 298, 125, 288, 32, 192, 10, 8, 5, 7, 6, 0],
  [370, 365, 361, 180, 173, 336, 312, 298, 241, 105, 193, 96, 5, 6],
  [370, 365, 360, 348, 236, 336, 298, 288, 202, 104, 18, 7, 4, 0],
  [370, 281, 179, 175, 298, 130, 289, 105, 192, 48],
  [370, 333, 320, 298, 295, 147, 202, 102, 48, 2],
  [370, 189, 360, 343, 337, 298, 214, 104, 102, 11, 7, 2, 1, 0],
  [370, 367, 181, 343, 87, 45, 120, 194, 192, 96, 5, 1],
  [370, 367, 347, 345, 298, 153, 202, 104, 193, 11, 5, 6],
  [370, 187, 360, 268, 226, 37, 105, 193, 10, 8, 7, 6],
  [370, 184, 360, 338, 168, 152, 288, 36, 100, 48, 3, 0],
  [370, 362, 346, 171, 47, 290, 202, 199, 49, 11, 5, 0],
  [370, 366, 347, 235, 298, 214, 107, 30, 9, 6],
  [358, 344, 230, 152, 121, 194, 192, 11, 10, 7, 6, 0],
  [286, 346, 178, 90, 151, 288, 144, 200, 102, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [190, 331, 89, 298, 154, 62, 98, 11, 8, 7],
  [190, 364, 181, 167, 300, 289, 201, 198, 192, 10, 9, 1],
  [190, 280, 346, 322, 221, 202, 106, 100, 8, 9, 1, 0],
  [190, 184, 346, 341, 85, 218, 202, 104, 102, 96, 6, 0],
  [190, 362, 180, 339, 298, 154, 148, 202, 104, 194, 4, 1],
  [190, 361, 178, 340, 168, 296, 241, 105, 10, 7, 4, 0],
  [190, 360, 173, 168, 46, 288, 203, 192, 96, 8, 7, 2, 1, 0],
  [368, 363, 180, 308, 298, 154, 290, 202, 34, 97, 8, 7, 3, 0],
  [368, 347, 274, 336, 155, 153, 288, 202, 28, 10, 8, 2, 1, 0],
  [284, 178, 171, 168, 297, 288, 107, 105, 12, 1],
  [365, 366, 360, 346, 133, 153, 202, 106, 99, 11, 9, 1],
  [365, 181, 239, 172, 168, 129, 144, 28, 8, 2, 1, 0],
  [329, 179, 237, 336, 154, 145, 144, 196, 192, 8, 6, 0],
  [188, 274, 336, 65, 106, 101, 192, 11, 7, 2],
  [369, 360, 263, 228, 110, 31, 10, 9],
  [333, 360, 346, 178, 162, 148, 121, 101, 97, 10, 5, 6],
  [185, 181, 347, 274, 125, 216, 100, 96, 4, 3],
  [189, 182, 179, 345, 154, 292, 288, 59, 98, 10, 8, 5, 9, 7, 4, 2],
  [189, 183, 360, 259, 67, 21, 8, 6],
  [367, 346, 176, 154, 292, 145, 144, 198, 192, 10, 8, 5, 9, 7, 3, 0],
  [283, 341, 170, 298, 293, 146, 34, 96, 10, 8, 5, 6],
  [187, 95, 170, 154, 146, 59, 8, 7, 3, 0],
  [366, 360, 137, 299, 130, 203, 106, 99, 8, 4, 1, 0],
  [181, 324, 154, 292, 288, 106, 105, 99, 10, 8, 5, 9],
  [181, 237, 155, 293, 148, 202, 101, 51, 5, 3]]

private def chk40 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 503 509 wit40).isSome = true) := ⟨by decide +kernel⟩

private lemma main40 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 503 509 2 :=
  run_sound chk40.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit41 : List (List ℕ) :=
  [[370, 368, 367, 363, 141, 298, 152, 288, 202, 194, 193, 10, 8, 1],
  [370, 368, 367, 325, 317, 336, 298, 118, 59, 98, 4, 0],
  [370, 368, 363, 346, 322, 271, 296, 290, 120, 18, 9, 3],
  [370, 356, 346, 142, 336, 299, 149, 202, 200, 199, 8, 7, 1, 0],
  [370, 188, 276, 340, 298, 296, 123, 197, 8, 2, 6, 0],
  [370, 365, 181, 89, 84, 288, 202, 106, 103, 48],
  [370, 281, 360, 346, 176, 229, 295, 202, 106, 101, 15, 1],
  [370, 185, 361, 324, 91, 83, 294, 98, 8, 4, 6, 0],
  [370, 369, 268, 151, 108, 193, 96, 9, 6, 0],
  [370, 367, 363, 346, 322, 136, 298, 296, 289, 107, 55, 11, 6, 0],
  [370, 367, 346, 322, 160, 117, 106, 100, 192, 10, 8, 5, 9, 7],
  [370, 187, 346, 178, 336, 132, 148, 72, 11, 10, 2, 0],
  [370, 352, 344, 174, 298, 244, 202, 192, 96, 10, 8, 5, 7, 3],
  [370, 362, 360, 178, 90, 149, 147, 202, 106, 55, 10, 8, 5, 9, 7, 4, 2, 6],
  [370, 186, 346, 230, 154, 150, 202, 104, 195, 10, 3, 0],
  [370, 181, 238, 168, 149, 32, 192, 96, 8, 0],
  [370, 276, 134, 295, 288, 202, 101, 102, 5, 6],
  [286, 360, 276, 336, 168, 152, 104, 192, 11, 2],
  [190, 328, 260, 297, 145, 202, 200, 192, 11, 8, 6, 0],
  [190, 184, 181, 346, 314, 214, 202, 34, 97, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [190, 184, 344, 336, 298, 147, 193, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [190, 366, 346, 178, 171, 148, 288, 203, 194, 11, 9, 3],
  [190, 183, 179, 93, 148, 288, 60, 48, 4, 3],
  [190, 325, 321, 336, 298, 37, 199, 192, 8, 7, 4, 0],
  [368, 363, 346, 176, 155, 128, 202, 104, 11, 8, 1, 0],
  [368, 277, 177, 133, 295, 202, 105, 192, 10, 8, 5, 9, 7, 2, 6, 0],
  [332, 181, 346, 260, 298, 293, 294, 288, 105, 25, 7, 2],
  [284, 340, 155, 293, 242, 202, 33, 24, 4, 1],
  [365, 182, 178, 340, 336, 155, 46, 288, 144, 105, 99, 10, 3, 0],
  [365, 360, 143, 318, 294, 144, 106, 100, 192, 48, 4, 0],
  [188, 346, 272, 336, 298, 145, 202, 56, 192, 96, 10, 4, 1, 0],
  [369, 360, 346, 92, 312, 218, 31, 192, 2, 0],
  [285, 360, 346, 341, 88, 130, 145, 107, 100, 97, 9, 0],
  [185, 360, 347, 92, 336, 155, 123, 101, 25, 0],
  [189, 182, 143, 134, 298, 204, 99, 24, 1, 0],
  [189, 181, 346, 336, 299, 292, 60, 7, 4, 0],
  [331, 263, 336, 299, 243, 201, 193, 7, 3, 0],
  [364, 183, 179, 340, 169, 154, 110, 101, 11, 8, 6, 0],
  [328, 346, 269, 299, 295, 101, 11, 8, 3, 0],
  [187, 340, 265, 292, 63, 97, 10, 8, 5, 9, 7, 4, 2, 1],
  [182, 263, 169, 151, 99, 10, 5, 3],
  [360, 346, 340, 169, 299, 292, 75, 101, 99, 10, 8, 5, 7, 6, 1, 0]]

private def chk41 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 509 521 wit41).isSome = true) := ⟨by decide +kernel⟩

private lemma main41 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 509 521 2 :=
  run_sound chk41.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit42 : List (List ℕ) :=
  [[370, 368, 362, 360, 347, 344, 298, 296, 289, 72, 194, 11, 10, 7, 2, 1],
  [370, 188, 360, 323, 136, 298, 296, 244, 200, 194, 11, 8, 9, 2],
  [370, 365, 279, 343, 337, 227, 242, 34, 97, 6],
  [370, 281, 344, 336, 312, 295, 241, 197, 193, 10, 8, 9, 1, 0],
  [370, 333, 360, 346, 343, 265, 68, 202, 200, 103, 10, 6, 1, 0],
  [370, 189, 275, 234, 298, 75, 200, 196, 10, 2, 6, 0],
  [370, 367, 186, 143, 342, 118, 240, 57, 192, 11, 8, 0],
  [370, 367, 276, 338, 336, 298, 295, 111, 199, 192, 96, 10, 8, 7, 2, 0],
  [370, 280, 89, 336, 298, 148, 120, 100, 192, 11, 9, 2],
  [370, 278, 346, 344, 338, 298, 214, 107, 98, 192, 7, 2, 1, 0],
  [370, 361, 346, 322, 336, 251, 79, 203, 53, 192, 11, 7],
  [370, 360, 180, 237, 228, 115, 192, 96, 10, 4],
  [334, 277, 86, 117, 33, 10, 8, 9, 1, 0],
  [286, 279, 93, 336, 153, 73, 104, 192, 7, 0],
  [286, 360, 346, 178, 318, 126, 200, 26, 7, 6],
  [190, 328, 346, 178, 265, 224, 73, 101, 10, 8, 5, 1],
  [190, 366, 178, 231, 74, 99, 11, 8, 7, 3],
  [190, 360, 262, 312, 79, 202, 105, 27, 4, 1],
  [190, 256, 148, 107, 100, 5, 3, 0],
  [368, 362, 179, 175, 224, 200, 194, 11, 8, 7, 2, 1],
  [368, 363, 346, 178, 318, 154, 39, 101, 18, 6, 1, 0],
  [368, 360, 346, 320, 264, 148, 288, 49, 7, 3],
  [368, 172, 168, 152, 147, 200, 98, 96, 8, 9],
  [365, 362, 360, 262, 155, 152, 288, 59, 31, 10, 8, 5, 2, 1],
  [365, 366, 323, 87, 154, 42, 200, 192, 96, 10, 4, 1],
  [365, 183, 179, 177, 336, 298, 223, 144, 199, 13, 3, 0],
  [329, 360, 346, 166, 83, 218, 202, 104, 99, 11, 7, 6],
  [369, 349, 172, 336, 46, 203, 30, 9, 3, 0],
  [333, 178, 340, 169, 298, 249, 288, 105, 192, 3],
  [189, 363, 178, 235, 168, 153, 288, 106, 103, 102, 24, 2],
  [189, 348, 313, 153, 288, 36, 26, 10, 7, 1],
  [331, 307, 149, 108, 97, 10, 8, 9],
  [364, 360, 347, 340, 312, 292, 288, 107, 196, 49, 8, 4, 6, 0],
  [328, 95, 172, 215, 288, 144, 51, 10, 5, 0],
  [184, 360, 346, 169, 298, 221, 202, 100, 10, 8, 2, 3],
  [366, 95, 171, 84, 73, 196, 192, 11, 10, 9, 6, 0],
  [363, 346, 166, 155, 43, 202, 28, 10, 5, 6, 1, 0],
  [360, 143, 231, 288, 202, 10, 2, 0],
  [275, 533, 423, 241, 394, 389, 147, 106, 52, 10, 8, 5]]

private def chk42 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 521 523 wit42).isSome = true) := ⟨by decide +kernel⟩

private lemma main42 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 521 523 2 :=
  run_sound chk42.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit43 : List (List ℕ) :=
  [[370, 365, 278, 346, 309, 295, 288, 203, 53, 96, 3, 0],
  [370, 365, 360, 348, 346, 344, 131, 200, 194, 11, 9, 1],
  [370, 185, 239, 270, 298, 216, 194, 25, 9, 3],
  [370, 285, 360, 346, 274, 312, 121, 194, 192, 11, 2, 0],
  [370, 367, 186, 94, 138, 296, 288, 240, 58, 30, 10, 7, 2, 0],
  [370, 367, 183, 88, 298, 148, 202, 200, 100, 5, 4, 0],
  [370, 283, 360, 346, 307, 296, 290, 288, 203, 57, 10, 8, 9, 3],
  [370, 362, 360, 348, 346, 336, 154, 147, 26, 5, 2, 1],
  [370, 282, 319, 132, 124, 202, 106, 33, 11, 10, 2, 3],
  [370, 360, 346, 269, 85, 116, 35, 98, 192, 4],
  [358, 360, 93, 228, 101, 192, 11, 8, 4, 1],
  [334, 179, 338, 155, 150, 32, 10, 8, 5, 9],
  [286, 277, 177, 336, 46, 58, 54, 8, 3, 0],
  [190, 280, 179, 85, 77, 203, 103, 24, 7, 0],
  [190, 184, 360, 346, 345, 46, 101, 99, 2, 1],
  [190, 363, 343, 336, 113, 34, 192, 10, 8, 5, 7, 2],
  [368, 184, 180, 345, 253, 112, 15, 7, 3, 0],
  [368, 362, 360, 178, 230, 298, 297, 145, 202, 104, 193, 10, 9, 2],
  [368, 366, 346, 178, 85, 221, 202, 104, 50, 9],
  [368, 361, 346, 93, 213, 202, 34, 11, 8, 4, 6, 0],
  [356, 340, 169, 298, 154, 288, 58, 195, 8, 7, 3, 0],
  [332, 360, 346, 340, 336, 298, 152, 203, 192, 10, 8, 5, 6, 0],
  [365, 278, 94, 168, 147, 60, 48, 4, 6, 0],
  [365, 363, 179, 89, 168, 118, 72, 100, 192, 11, 5, 0],
  [365, 360, 180, 269, 119, 288, 36, 100, 192, 96, 10, 7, 4, 0],
  [281, 181, 178, 172, 169, 298, 147, 202, 106, 99, 96, 8, 7, 6],
  [369, 347, 178, 340, 119, 145, 107, 201, 99, 96, 7, 2],
  [285, 346, 341, 230, 293, 242, 200, 25, 7, 6],
  [189, 361, 89, 336, 298, 292, 288, 120, 97, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [367, 137, 155, 294, 107, 104, 100, 10, 2, 3],
  [364, 277, 178, 301, 292, 288, 107, 20, 10, 8, 2, 3],
  [328, 95, 301, 147, 106, 29, 96, 10, 8, 7, 2, 1],
  [184, 183, 137, 299, 41, 202, 106, 100, 11, 8, 7, 2, 1, 0],
  [278, 95, 171, 243, 202, 105, 48, 7, 2, 1],
  [363, 346, 172, 85, 149, 107, 53, 13, 2, 3],
  [183, 274, 169, 298, 293, 150, 100, 96, 8, 2, 6, 0],
  [538, 533, 267, 419, 241, 83, 294, 288, 48, 2, 6, 0]]

private def chk43 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 523 541 wit43).isSome = true) := ⟨by decide +kernel⟩

private lemma main43 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 523 541 2 :=
  run_sound chk43.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit44 : List (List ℕ) :=
  [[370, 367, 278, 346, 336, 251, 288, 58, 195, 6, 1, 0],
  [370, 283, 360, 95, 299, 81, 202, 200, 196, 192, 8, 9],
  [370, 280, 360, 343, 264, 79, 202, 199, 193, 10, 8, 5, 7, 0],
  [370, 278, 347, 93, 298, 240, 197, 195, 10, 8, 5, 7, 1, 0],
  [370, 282, 311, 87, 296, 246, 201, 192, 10, 9, 2, 1],
  [370, 360, 346, 140, 83, 151, 53, 15, 3, 0],
  [286, 278, 275, 271, 336, 298, 69, 202, 56, 192, 96, 10, 8, 5, 3, 0],
  [286, 361, 346, 273, 336, 264, 81, 73, 200, 30, 8, 4, 1, 0],
  [190, 366, 165, 118, 202, 106, 101, 10, 8, 5, 9, 3],
  [190, 186, 346, 272, 157, 76, 144, 49, 10, 4, 1, 0],
  [190, 360, 347, 273, 336, 128, 288, 104, 192, 10, 8, 9, 1, 0],
  [368, 280, 360, 256, 249, 288, 202, 200, 30, 9, 2, 1],
  [368, 362, 360, 347, 273, 336, 298, 212, 202, 106, 99, 4, 6, 0],
  [368, 362, 322, 87, 298, 296, 219, 101, 99, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [368, 346, 92, 336, 298, 151, 194, 6, 1, 0],
  [284, 181, 346, 345, 298, 297, 289, 201, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [284, 360, 93, 85, 224, 109, 52, 192, 8, 4, 1, 0],
  [365, 354, 175, 336, 227, 126, 106, 55, 96, 8, 3, 0],
  [365, 277, 346, 93, 247, 31, 10, 8, 7, 2, 1, 0],
  [329, 360, 238, 228, 220, 200, 194, 192, 10, 8, 5, 9, 7, 3],
  [281, 183, 275, 340, 85, 154, 294, 202, 106, 103, 97, 10, 5, 4],
  [357, 345, 336, 70, 202, 53, 5, 3],
  [185, 360, 95, 271, 336, 132, 76, 202, 200, 98, 96, 10, 1, 0],
  [189, 279, 95, 271, 228, 291, 22, 8, 7, 2],
  [189, 177, 298, 82, 241, 101, 97, 11, 5, 2],
  [364, 181, 143, 230, 42, 199, 192, 10, 2, 1],
  [184, 349, 316, 225, 103, 15, 2, 0],
  [366, 89, 336, 298, 249, 200, 10, 8, 4, 3],
  [277, 137, 336, 151, 203, 57, 10, 7, 3, 0],
  [538, 464, 143, 170, 152, 23, 96, 5, 4, 3]]

private def chk44 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 541 547 wit44).isSome = true) := ⟨by decide +kernel⟩

private lemma main44 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 541 547 2 :=
  run_sound chk44.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit45 : List (List ℕ) :=
  [[370, 280, 276, 270, 298, 81, 73, 202, 30, 8, 7, 2],
  [370, 278, 346, 344, 336, 168, 289, 202, 58, 193, 48, 7, 2, 0],
  [370, 181, 269, 336, 84, 247, 35, 195, 10, 8, 5, 9, 7, 2],
  [370, 347, 93, 133, 244, 36, 54, 10, 8, 6, 1, 0],
  [334, 360, 93, 336, 264, 45, 35, 11, 9, 0],
  [286, 361, 346, 142, 298, 124, 200, 16, 8, 7],
  [190, 363, 346, 163, 149, 107, 194, 10, 8, 5, 9, 7, 2, 3],
  [190, 360, 178, 336, 155, 111, 199, 25, 5, 2, 6, 0],
  [368, 187, 360, 346, 319, 298, 250, 72, 51, 8, 9, 0],
  [368, 184, 360, 310, 264, 213, 202, 57, 49, 8, 7, 6, 1, 0],
  [368, 278, 346, 272, 169, 248, 53, 27, 5, 6, 1, 0],
  [368, 327, 320, 250, 76, 58, 192, 11, 10, 9, 1, 0],
  [368, 361, 346, 272, 85, 288, 106, 194, 192, 96, 10, 8],
  [284, 279, 272, 90, 125, 103, 97, 10, 2, 1],
  [188, 351, 302, 80, 288, 202, 106, 100, 25, 3],
  [188, 183, 176, 169, 154, 78, 202, 201, 192, 9, 3, 0],
  [365, 360, 137, 84, 288, 203, 193, 10, 8, 9],
  [281, 183, 179, 174, 82, 241, 51, 4],
  [369, 325, 137, 291, 22, 96, 8, 2, 6, 0],
  [369, 360, 263, 133, 81, 288, 144, 55, 192, 11, 6, 0],
  [189, 327, 271, 336, 131, 42, 104, 98, 96, 8, 7, 6, 1, 0],
  [189, 181, 346, 341, 265, 298, 38, 56, 96, 10, 7, 1],
  [367, 360, 143, 336, 131, 147, 28, 10, 8, 5, 4, 0],
  [364, 181, 179, 173, 155, 244, 202, 55, 3, 0],
  [184, 360, 180, 170, 155, 223, 120, 98, 192, 96, 5, 2, 6, 0],
  [330, 346, 266, 148, 23, 48, 5, 6],
  [360, 178, 340, 295, 104, 51, 8, 7]]

private def chk45 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 547 557 wit45).isSome = true) := ⟨by decide +kernel⟩

private lemma main45 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 547 557 2 :=
  run_sound chk45.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit46 : List (List ℕ) :=
  [[334, 361, 360, 235, 81, 55, 192, 96, 10, 8, 5, 2, 6, 0],
  [286, 362, 360, 348, 236, 298, 82, 146, 199, 195, 10, 8, 5, 9, 7, 6, 1, 0],
  [286, 362, 346, 269, 336, 264, 68, 59, 51, 10, 3, 0],
  [286, 183, 340, 251, 290, 202, 106, 53, 195, 10, 9, 6],
  [368, 283, 360, 348, 298, 296, 61, 193, 12, 1],
  [368, 328, 142, 336, 298, 81, 202, 106, 31, 10, 8, 5, 2, 0],
  [368, 362, 95, 175, 82, 62, 105, 192, 11, 10, 9, 0],
  [368, 278, 346, 238, 87, 250, 75, 202, 53, 192, 11, 10, 7, 3],
  [368, 361, 92, 336, 299, 76, 288, 202, 53, 49, 10, 8, 2, 3],
  [332, 360, 180, 160, 149, 288, 103, 2, 1, 0],
  [284, 282, 346, 238, 87, 130, 289, 197, 11, 8, 6, 0],
  [284, 279, 239, 174, 296, 59, 199, 51, 7, 6],
  [188, 360, 276, 261, 80, 75, 202, 199, 51, 8, 7, 2],
  [281, 361, 179, 162, 249, 107, 29, 96, 9, 1],
  [281, 360, 348, 236, 298, 154, 288, 203, 193, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [369, 360, 239, 230, 151, 240, 56, 192, 10, 8, 5, 2, 6, 0],
  [185, 323, 266, 296, 144, 105, 192, 10, 4, 0],
  [189, 183, 95, 339, 152, 73, 50, 10, 8, 9],
  [189, 277, 178, 169, 250, 147, 202, 106, 199, 25, 7, 2, 1, 0],
  [283, 360, 276, 172, 336, 298, 82, 288, 72, 52, 192, 10, 8, 5, 9, 7, 4, 6],
  [364, 360, 180, 313, 128, 240, 29, 192, 10, 8, 1, 0],
  [280, 179, 343, 336, 131, 242, 202, 29, 10, 6, 1, 0],
  [278, 263, 83, 124, 200, 195, 10, 9, 6, 0],
  [181, 141, 298, 127, 202, 200, 97, 8, 7, 6, 1, 0],
  [286, 282, 347, 89, 251, 77, 241, 28, 7, 2, 1, 0],
  [286, 279, 275, 340, 299, 210, 51, 11, 7, 1],
  [190, 360, 95, 319, 84, 293, 207, 196, 8, 7],
  [368, 280, 360, 179, 83, 40, 202, 199, 30, 2, 6, 0],
  [368, 326, 346, 173, 47, 202, 106, 21, 10, 9, 2, 1],
  [368, 183, 161, 117, 22, 7],
  [368, 181, 90, 298, 73, 197, 48, 6],
  [332, 276, 92, 83, 146, 200, 52, 192, 12, 3],
  [284, 279, 262, 250, 76, 288, 199, 193, 10, 8, 5, 2, 6, 0],
  [284, 360, 274, 172, 298, 46, 288, 202, 58, 30, 10, 7, 2, 0],
  [188, 279, 346, 271, 336, 84, 76, 240, 57, 192, 10, 8, 5, 4],
  [281, 186, 346, 238, 313, 81, 288, 60, 27, 4, 1, 0],
  [369, 274, 258, 148, 202, 106, 103, 192, 48, 0],
  [333, 323, 134, 151, 200, 51, 11, 1],
  [285, 181, 274, 338, 298, 154, 202, 194, 192, 4],
  [189, 181, 89, 155, 247, 288, 202, 101, 99, 10, 8, 5, 4, 1],
  [367, 360, 276, 136, 298, 124, 202, 56, 49, 10, 8, 5, 6, 0],
  [367, 179, 340, 298, 245, 291, 99, 11, 8, 0],
  [280, 360, 95, 338, 84, 39, 104, 192, 11, 9, 6, 0],
  [184, 276, 236, 227, 202, 58, 193, 8, 9, 3],
  [278, 171, 295, 37, 53, 10, 8, 7, 2, 0],
  [277, 169, 45, 103, 11, 8, 7, 0]]

private def chk46 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 557 569 wit46).isSome = true) := ⟨by decide +kernel⟩

private lemma main46 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 557 569 2 :=
  run_sound chk46.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit47 : List (List ℕ) :=
  [[286, 94, 86, 46, 288, 203, 57, 192, 96, 3],
  [368, 187, 142, 298, 247, 241, 20, 10, 8, 5, 9, 7, 2, 0],
  [368, 278, 360, 341, 298, 291, 202, 57, 49, 8, 9, 0],
  [368, 361, 346, 94, 88, 83, 290, 202, 33, 11, 9, 2],
  [332, 360, 276, 319, 251, 242, 288, 56, 99, 1],
  [332, 346, 314, 79, 202, 55, 192, 48, 2, 0],
  [284, 279, 266, 251, 207, 199, 99, 8, 2, 3],
  [188, 361, 141, 251, 127, 203, 192, 96, 10, 5, 6, 0],
  [188, 346, 137, 299, 77, 54, 8, 3],
  [365, 276, 271, 83, 40, 202, 56, 50, 10, 8, 7, 3],
  [281, 143, 337, 298, 112, 101, 192, 96, 9, 0],
  [285, 360, 95, 270, 83, 151, 59, 198, 10, 8, 5, 7, 2, 1],
  [285, 85, 154, 288, 72, 199, 51, 10, 8, 0],
  [189, 275, 269, 168, 81, 288, 35, 193, 10, 8, 5, 9, 7, 4, 3, 0],
  [367, 95, 273, 168, 81, 241, 33, 11, 10, 2, 1, 0],
  [283, 95, 267, 82, 76, 58, 52, 192, 24, 1],
  [364, 360, 257, 71, 288, 72, 56, 18, 6, 0],
  [278, 324, 266, 228, 127, 58, 98, 11, 5, 4],
  [282, 271, 168, 77, 144, 98, 10, 8, 7, 6],
  [360, 324, 295, 73, 202, 105, 10, 8, 5, 9, 3, 0],
  [368, 364, 94, 314, 250, 73, 202, 200, 193, 7, 2, 1],
  [368, 282, 324, 265, 81, 288, 202, 106, 199, 97, 7, 6, 1, 0],
  [368, 360, 275, 93, 265, 81, 144, 194, 192, 8, 7, 6, 1, 0],
  [332, 273, 135, 296, 288, 202, 197, 11, 7, 2],
  [284, 366, 346, 337, 128, 288, 108, 54],
  [284, 277, 271, 336, 298, 70, 144, 192, 11, 1],
  [188, 360, 346, 343, 298, 76, 240, 55, 10, 8, 5, 9, 7, 4, 1, 0],
  [365, 275, 91, 336, 250, 220, 35, 98, 10, 7, 1, 0],
  [329, 360, 95, 141, 227, 110, 52, 192, 12, 3],
  [369, 344, 302, 249, 240, 57, 192, 10, 8, 2, 6, 0],
  [189, 277, 346, 178, 83, 81, 121, 56, 99, 11, 7, 2, 1, 0],
  [189, 360, 143, 88, 44, 203, 194, 96, 8, 6],
  [367, 277, 346, 344, 265, 298, 149, 98, 96, 5, 2, 3],
  [283, 277, 346, 137, 336, 250, 62, 98, 96, 9, 1, 0],
  [364, 275, 321, 312, 244, 73, 57, 27],
  [328, 164, 83, 222, 202, 11, 8, 7, 1, 0],
  [182, 346, 269, 336, 250, 148, 202, 106, 52, 11, 10, 7, 6, 0],
  [183, 179, 89, 156, 240, 57, 192, 24, 2, 1],
  [178, 90, 39, 53, 96, 8, 9, 2]]

private def chk47 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 569 577 wit47).isSome = true) := ⟨by decide +kernel⟩

private lemma main47 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 569 577 2 :=
  run_sound chk47.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit48 : List (List ℕ) :=
  [[368, 360, 346, 341, 155, 73, 202, 197, 10, 8, 5, 7, 6, 0],
  [284, 350, 236, 299, 79, 58, 52, 192, 11, 5, 2, 0],
  [284, 279, 317, 336, 251, 81, 50, 10, 9, 1],
  [284, 277, 269, 85, 298, 44, 288, 202, 34, 11, 8, 9],
  [188, 274, 254, 44, 288, 202, 199, 193, 8, 2, 6, 0],
  [329, 180, 314, 106, 54, 10, 8, 0],
  [281, 279, 346, 308, 298, 220, 58, 192, 48, 2, 6, 0],
  [281, 277, 95, 256, 81, 288, 200, 52, 192, 10, 5, 1],
  [285, 360, 276, 272, 131, 222, 202, 199, 48, 5, 4, 0],
  [367, 360, 347, 91, 336, 81, 288, 59, 16, 5, 3, 0],
  [367, 346, 173, 83, 148, 202, 199, 49, 3, 0],
  [283, 360, 180, 266, 215, 75, 103, 192, 8, 6],
  [328, 274, 171, 297, 52, 10, 7, 2, 1, 0],
  [362, 360, 346, 272, 234, 123, 199, 97, 8, 4, 6, 0],
  [362, 170, 250, 219, 201, 49, 9, 6],
  [360, 274, 267, 298, 295, 241, 200, 102, 9, 1],
  [284, 360, 346, 273, 250, 74, 35, 193, 10, 5, 2, 3],
  [365, 276, 269, 299, 292, 72, 200, 192, 10, 9, 1, 0],
  [329, 360, 323, 135, 245, 59, 53, 99, 7, 1],
  [281, 279, 310, 336, 250, 79, 288, 56, 50, 7, 2, 1],
  [357, 346, 316, 298, 82, 246, 72, 54, 8, 7],
  [285, 279, 346, 164, 248, 288, 36, 54, 192, 8, 2, 3],
  [285, 277, 346, 344, 266, 336, 298, 82, 75, 202, 58, 192, 10, 8, 5, 9, 7, 0],
  [367, 346, 92, 267, 41, 120, 192, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [280, 277, 265, 71, 73, 52, 10, 5, 3, 0],
  [280, 324, 231, 125, 240, 32, 192, 10, 8, 5, 9, 4, 1, 0],
  [362, 324, 128, 73, 199, 96, 4, 1],
  [282, 346, 260, 82, 59, 103, 10, 8, 5, 9, 7, 6, 1, 0],
  [360, 180, 269, 267, 250, 247, 202, 106, 14, 1],
  [143, 336, 298, 241, 56, 198, 11, 9, 1, 0],
  [369, 282, 95, 318, 115, 56, 54, 10, 9, 6],
  [369, 279, 346, 94, 313, 293, 217, 53, 49, 10, 8, 4, 6, 0],
  [185, 346, 92, 336, 298, 293, 241, 202, 104, 192, 8, 9, 1, 0],
  [285, 277, 346, 271, 337, 298, 81, 144, 54, 4],
  [189, 275, 273, 298, 82, 288, 59, 55, 193, 11, 4, 3],
  [367, 279, 346, 272, 253, 244, 98, 10, 8, 5, 2, 0],
  [187, 324, 256, 242, 195, 5, 4, 3],
  [362, 344, 90, 119, 37, 101, 10, 8, 5, 4, 6, 0],
  [366, 180, 338, 131, 78, 72, 200, 54, 192, 8, 7, 2],
  [351, 134, 249, 216, 52, 10, 8, 5, 9, 2, 1, 0],
  [276, 165, 298, 290, 58, 52, 192, 7]]

private def chk48 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 577 599 wit48).isSome = true) := ⟨by decide +kernel⟩

private lemma main48 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 577 599 2 :=
  run_sound chk48.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit49 : List (List ℕ) :=
  [[333, 360, 322, 267, 250, 247, 240, 55, 192, 10, 5, 6],
  [285, 277, 346, 272, 138, 249, 241, 202, 53, 49, 5, 1],
  [367, 279, 273, 85, 224, 202, 55, 8, 2, 1],
  [367, 276, 173, 251, 78, 202, 106, 49, 10, 9, 3, 0],
  [331, 95, 141, 251, 75, 56, 192, 48, 7, 3],
  [184, 95, 321, 84, 75, 202, 58, 55, 11, 10, 2, 3],
  [279, 95, 338, 251, 240, 57, 192, 9],
  [277, 275, 229, 295, 288, 59, 199, 97, 7, 0],
  [141, 152, 202, 106, 16, 8, 6, 0],
  [285, 360, 308, 83, 241, 53, 51, 48, 8, 6, 1, 0],
  [367, 181, 319, 82, 219, 49, 10, 8, 5, 9, 7, 4, 3, 0],
  [331, 346, 308, 84, 249, 202, 52, 192, 48, 10, 1, 0],
  [283, 277, 346, 92, 264, 82, 79, 240, 56, 194, 48, 8, 2, 3],
  [362, 276, 271, 336, 227, 240, 201, 195, 4, 3],
  [277, 346, 272, 265, 246, 202, 58, 55, 192, 10, 8, 2, 6, 0],
  [360, 346, 85, 296, 40, 202, 56, 54, 10, 1],
  [283, 277, 346, 92, 249, 241, 202, 193, 10, 8, 5, 9, 7, 4, 6, 0],
  [364, 95, 345, 83, 65, 202, 56, 27, 11, 8, 7, 2, 1, 0],
  [280, 277, 346, 343, 157, 76, 55, 11, 9, 6],
  [363, 271, 264, 218, 49, 10, 5, 4],
  [362, 360, 276, 271, 228, 76, 73, 56, 50, 192, 10, 6, 1, 0],
  [362, 346, 319, 299, 79, 217, 57, 54, 9, 6],
  [346, 344, 83, 249, 288, 60, 193, 7, 1, 0],
  [282, 324, 91, 298, 224, 202, 56, 50, 10, 8, 9, 6]]

private def chk49 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 33026102235 65840366592 599 0 wit49).isSome = true) := ⟨by decide +kernel⟩

private lemma main49 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 1)] 599 0 2 :=
  run_sound chk49.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit50 : List (List ℕ) :=
  [[539, 506, 490, 115, 46, 298, 292, 145, 144, 8, 9, 2]]

private def chk50 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 16083711788445 32064393449088 489 503 wit50).isSome = true) := ⟨by decide +kernel⟩

private lemma main50 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 489 503 2 :=
  run_sound chk50.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit51 : List (List ℕ) :=
  [[515, 268, 251, 243, 203, 305, 58, 145, 144, 10]]

private def chk51 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 16083711788445 32064393449088 503 523 wit51).isSome = true) := ⟨by decide +kernel⟩

private lemma main51 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 503 523 2 :=
  run_sound chk51.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit52 : List (List ℕ) :=
  [[275, 377, 224, 480, 442, 437, 194, 154, 292, 145, 11, 9, 2, 1],
  [383, 268, 468, 484, 384, 432, 154, 151, 15, 2, 6, 0]]

private def chk52 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 16083711788445 32064393449088 523 569 wit52).isSome = true) := ⟨by decide +kernel⟩

private lemma main52 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 523 569 2 :=
  run_sound chk52.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit53 : List (List ℕ) :=
  []

private def chk53 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 16083711788445 32064393449088 569 0 wit53).isSome = true) := ⟨by decide +kernel⟩

private lemma main53 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (487, 2)] 569 0 2 :=
  run_sound chk53.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit54 : List (List ℕ) :=
  []

private def chk54 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 487 487 wit54).isSome = true) := ⟨by decide +kernel⟩

private lemma main54 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 487 487 3 :=
  run_sound chk54.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit55 : List (List ℕ) :=
  []

private def chk55 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 489 491 wit55).isSome = true) := ⟨by decide +kernel⟩

private lemma main55 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 489 491 3 :=
  run_sound chk55.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit56 : List (List ℕ) :=
  [[370, 358, 362, 325, 161, 296, 291, 120, 11, 1],
  [370, 358, 363, 341, 339, 296, 127, 56, 3, 0],
  [370, 190, 181, 261, 298, 128, 288, 107, 26, 10],
  [370, 190, 324, 339, 298, 250, 295, 78, 198, 11, 2, 3],
  [370, 368, 362, 361, 343, 336, 312, 214, 202, 101, 193, 6, 1, 0],
  [370, 368, 186, 346, 319, 131, 37, 14, 2, 0],
  [370, 332, 346, 322, 93, 41, 201, 192, 10, 8, 7, 6, 1, 0],
  [370, 188, 181, 343, 255, 115, 197, 10, 8, 5, 9, 7, 2, 1],
  [370, 365, 361, 323, 338, 336, 299, 128, 288, 240, 200, 16, 9, 1],
  [370, 365, 360, 180, 321, 296, 62, 105, 192, 96, 10, 8, 5, 7, 1, 0],
  [370, 281, 338, 336, 168, 40, 200, 31, 11, 8, 9, 0],
  [370, 333, 142, 336, 154, 288, 240, 31, 10, 8, 5, 7, 4, 0],
  [370, 189, 180, 343, 298, 211, 106, 98, 10, 8, 5, 1],
  [370, 367, 360, 348, 344, 303, 45, 107, 105, 193, 10, 8, 5, 9, 7, 4, 3, 0],
  [370, 367, 167, 336, 155, 218, 202, 106, 100, 192, 96, 5, 4, 3],
  [370, 187, 180, 235, 228, 218, 202, 20, 11, 7, 3, 0],
  [370, 184, 180, 235, 152, 288, 216, 100, 5, 0],
  [370, 362, 133, 146, 101, 192, 96, 10, 5, 4],
  [370, 366, 143, 135, 68, 202, 197, 192, 10, 5, 2, 3],
  [334, 351, 141, 227, 290, 144, 29, 5],
  [190, 355, 142, 336, 131, 124, 107, 100, 96, 2, 1, 0],
  [190, 283, 346, 233, 336, 312, 288, 120, 99, 192, 5, 3],
  [190, 364, 181, 346, 232, 212, 104, 193, 11, 7, 3, 0],
  [190, 280, 176, 169, 294, 100, 97, 8, 7, 6],
  [190, 184, 176, 298, 122, 103, 5, 4],
  [190, 362, 179, 336, 131, 106, 103, 192, 96, 10, 4, 3],
  [190, 325, 344, 171, 168, 151, 145, 106, 193, 10, 7, 1],
  [190, 180, 178, 336, 298, 296, 123, 104, 98, 8, 9, 2],
  [368, 363, 179, 341, 342, 168, 297, 147, 107, 106, 97, 10, 8, 5, 9, 7, 4, 3],
  [368, 323, 342, 298, 245, 106, 198, 10, 3, 0],
  [365, 184, 277, 340, 298, 297, 145, 108, 11, 1],
  [365, 366, 348, 134, 298, 41, 288, 201, 5, 6],
  [365, 181, 346, 178, 342, 288, 201, 99, 10, 8],
  [329, 239, 172, 265, 147, 106, 193, 2, 6, 0],
  [369, 186, 238, 85, 150, 106, 193, 7],
  [369, 360, 346, 178, 172, 336, 299, 292, 147, 106, 100, 96, 10, 5, 6, 0],
  [333, 360, 143, 266, 148, 36, 198, 192, 10, 7, 2, 0],
  [185, 181, 323, 170, 298, 113, 202, 198, 10, 8, 5, 7, 6, 0],
  [189, 182, 346, 340, 169, 84, 145, 202, 197, 31, 11, 7, 2, 1],
  [189, 183, 347, 166, 132, 294, 144, 106, 105, 99, 10, 5, 2, 0],
  [367, 140, 155, 220, 202, 106, 100, 97, 96, 4, 6, 0],
  [364, 361, 360, 94, 226, 147, 144, 103, 48, 3],
  [187, 344, 318, 297, 197, 10, 7, 3],
  [366, 347, 344, 342, 299, 151, 106, 101, 98, 96, 10, 8, 5, 9, 3, 0],
  [181, 347, 319, 154, 149, 147, 203, 28, 10, 8, 5, 9, 3, 0],
  [360, 179, 344, 338, 154, 125, 288, 202, 197, 100, 25, 5, 1, 0]]

private def chk56 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 493 503 wit56).isSome = true) := ⟨by decide +kernel⟩

private lemma main56 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 493 503 2 :=
  run_sound chk56.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit57 : List (List ℕ) :=
  [[370, 358, 346, 322, 343, 47, 290, 288, 240, 202, 197, 195, 5, 2],
  [370, 368, 367, 366, 267, 62, 199, 10, 8, 7, 1, 0],
  [370, 368, 367, 327, 94, 336, 128, 144, 193, 10, 8, 5, 7, 1],
  [370, 368, 366, 346, 238, 337, 296, 37, 193, 11, 7, 0],
  [370, 368, 360, 143, 229, 126, 55, 10, 5, 1],
  [370, 188, 325, 237, 228, 295, 200, 195, 11, 8, 9, 1],
  [370, 365, 183, 346, 344, 338, 336, 298, 295, 42, 101, 193, 192, 9, 3, 0],
  [370, 329, 360, 347, 236, 296, 220, 202, 106, 201, 192, 2, 6, 0],
  [370, 329, 337, 226, 288, 202, 200, 196, 192, 10, 4, 1],
  [370, 185, 360, 338, 336, 128, 144, 100, 192, 11, 10, 0],
  [370, 189, 276, 337, 298, 219, 8, 7, 2, 0],
  [370, 367, 181, 173, 336, 298, 290, 288, 107, 194, 192, 8, 9, 3],
  [370, 187, 181, 235, 71, 107, 103, 192, 4, 0],
  [370, 187, 180, 136, 298, 154, 290, 288, 101, 192, 96, 10, 5, 1],
  [370, 184, 347, 177, 336, 312, 296, 37, 192, 8, 2, 3],
  [370, 366, 346, 322, 174, 155, 153, 121, 101, 195, 8, 4, 1, 0],
  [370, 183, 323, 313, 225, 104, 99, 96, 9, 1],
  [370, 325, 343, 336, 298, 130, 145, 202, 200, 194, 192, 9, 6, 0],
  [334, 346, 344, 171, 298, 152, 123, 52, 10, 7],
  [190, 187, 360, 166, 168, 224, 120, 103, 192, 48, 1, 0],
  [190, 187, 175, 169, 298, 148, 200, 102, 5, 2, 1, 0],
  [190, 184, 360, 348, 317, 336, 132, 148, 145, 96, 11, 10, 7, 2, 1, 0],
  [190, 362, 346, 176, 230, 65, 57, 10, 8, 5, 7, 3],
  [190, 363, 324, 268, 294, 144, 51, 9, 1, 0],
  [190, 327, 178, 229, 152, 122, 194, 192, 10, 5, 2, 0],
  [368, 366, 346, 235, 214, 36, 99, 96, 8, 9, 1, 0],
  [368, 327, 172, 155, 152, 150, 202, 200, 96, 8, 7, 6],
  [368, 324, 342, 290, 20, 10, 8, 5, 3, 0],
  [284, 360, 346, 321, 227, 148, 288, 102, 11, 8, 2, 0],
  [365, 366, 360, 141, 168, 154, 43, 202, 200, 192, 96, 8, 4, 1],
  [365, 183, 320, 46, 34, 8, 9, 3],
  [329, 179, 47, 243, 53, 10, 8, 7, 4, 0],
  [369, 183, 92, 222, 202, 52, 10, 7, 4, 0],
  [357, 179, 133, 77, 197, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [185, 183, 179, 178, 134, 298, 148, 144, 196, 99, 11, 4, 6, 0],
  [185, 360, 347, 173, 336, 41, 107, 57, 10, 8, 5, 9, 4, 1],
  [189, 183, 324, 135, 153, 107, 96, 10, 8, 5, 7, 0],
  [189, 360, 236, 229, 293, 145, 107, 197, 196, 97, 7, 6, 1, 0],
  [331, 347, 340, 44, 216, 196, 48, 2],
  [364, 360, 179, 177, 336, 155, 293, 37, 105, 9, 6, 0],
  [328, 179, 342, 298, 75, 195, 10, 8, 7, 0],
  [366, 347, 344, 338, 336, 224, 203, 202, 8, 2],
  [361, 262, 298, 222, 202, 192, 11, 10]]

private def chk57 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 503 509 wit57).isSome = true) := ⟨by decide +kernel⟩

private lemma main57 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 503 509 2 :=
  run_sound chk57.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit58 : List (List ℕ) :=
  [[370, 368, 367, 310, 299, 221, 36, 194, 192, 11, 10, 7],
  [370, 368, 283, 141, 47, 146, 200, 26, 10, 7, 6, 0],
  [370, 368, 275, 90, 81, 202, 197, 195, 10, 8, 5, 2],
  [370, 284, 347, 134, 298, 212, 104, 193, 11, 10, 2, 1],
  [370, 365, 361, 346, 336, 312, 296, 124, 202, 31, 11, 10, 7, 6, 1, 0],
  [370, 329, 346, 262, 298, 151, 202, 197, 15, 6, 1, 0],
  [370, 185, 347, 176, 336, 298, 44, 35, 102, 10, 8, 4, 6, 0],
  [370, 369, 346, 322, 338, 336, 83, 72, 54, 5, 4, 0],
  [370, 189, 360, 348, 346, 336, 47, 40, 202, 106, 97, 9, 3, 0],
  [370, 367, 263, 336, 168, 219, 106, 194, 192, 9, 6, 0],
  [370, 187, 346, 237, 225, 202, 104, 18, 7, 6],
  [370, 184, 142, 337, 113, 202, 192, 11, 8, 7, 1, 0],
  [370, 362, 360, 164, 250, 289, 59, 192, 10, 8, 9, 6],
  [370, 186, 230, 118, 144, 101, 192, 96, 10, 2, 1, 0],
  [370, 323, 318, 149, 147, 106, 194, 11, 10, 4],
  [334, 183, 346, 319, 154, 63, 100, 11, 8, 9, 3, 0],
  [334, 181, 346, 172, 132, 217, 104, 99, 11, 10, 2, 1],
  [190, 187, 176, 336, 264, 106, 103, 97, 10, 7, 2, 0],
  [190, 362, 143, 315, 246, 101, 27, 5, 3, 0],
  [190, 278, 344, 86, 153, 107, 21, 10, 9, 6],
  [190, 363, 324, 175, 336, 264, 200, 98, 192, 11],
  [190, 181, 346, 238, 87, 116, 106, 98, 192, 96, 8, 2, 1, 0],
  [368, 362, 275, 159, 147, 104, 98, 1],
  [368, 278, 344, 171, 298, 154, 218, 202, 56, 10, 5, 3],
  [368, 179, 300, 150, 51, 8],
  [332, 360, 180, 164, 40, 202, 103, 30, 9, 1],
  [284, 341, 169, 145, 35, 192, 7, 6],
  [365, 366, 346, 266, 154, 148, 288, 107, 104, 194, 11, 6, 1, 0],
  [365, 360, 346, 163, 82, 288, 106, 55, 7, 6],
  [188, 275, 336, 168, 64, 55, 9, 0],
  [369, 347, 322, 171, 154, 295, 35, 195, 48, 1],
  [185, 325, 341, 171, 168, 197, 102, 0],
  [189, 182, 179, 257, 131, 145, 107, 199, 11, 9, 6, 0],
  [189, 183, 172, 169, 298, 225, 288, 106, 100, 97, 10, 8, 4, 3],
  [189, 360, 178, 171, 250, 202, 104, 10, 8, 6, 1, 0],
  [364, 183, 311, 336, 155, 248, 144, 99, 96, 5, 4, 3],
  [364, 323, 336, 131, 145, 106, 101, 51, 9, 3],
  [280, 343, 220, 144, 196, 26, 10, 7, 6, 0],
  [362, 323, 172, 169, 130, 145, 23, 192, 24, 4],
  [366, 347, 235, 225, 202, 58, 192, 10, 8, 7, 1, 0],
  [360, 340, 301, 222, 197, 98, 96, 10, 8, 5, 9, 4, 1, 0]]

private def chk58 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 509 521 wit58).isSome = true) := ⟨by decide +kernel⟩

private lemma main58 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 509 521 2 :=
  run_sound chk58.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit59 : List (List ℕ) :=
  [[370, 368, 363, 324, 338, 298, 225, 288, 202, 106, 29, 10, 5, 4],
  [370, 365, 363, 346, 322, 273, 298, 46, 145, 199, 193, 192, 9, 2],
  [370, 353, 274, 336, 296, 244, 203, 102, 10, 7, 2, 1],
  [370, 369, 92, 265, 221, 288, 216, 103, 10, 4, 6, 0],
  [370, 189, 276, 234, 222, 34, 192, 5, 4, 0],
  [370, 367, 361, 272, 336, 298, 130, 123, 32, 25, 9, 1],
  [370, 367, 360, 346, 236, 43, 202, 106, 57, 96, 11, 5, 1, 0],
  [370, 187, 346, 343, 135, 221, 202, 106, 20, 10, 8, 4, 6, 0],
  [370, 326, 307, 46, 288, 203, 101, 51, 10, 9, 6, 0],
  [370, 361, 95, 88, 298, 212, 202, 106, 101, 193, 8, 4],
  [334, 363, 231, 44, 104, 193, 10, 8, 5, 9, 4, 0],
  [334, 361, 346, 166, 298, 76, 202, 56, 192, 10, 5, 2, 6, 0],
  [286, 183, 143, 338, 153, 288, 72, 28, 10, 9, 3, 0],
  [190, 280, 346, 161, 298, 154, 37, 29, 10, 8, 5, 9, 7, 4, 1, 0],
  [190, 362, 360, 348, 232, 298, 250, 122, 105, 192, 4, 0],
  [190, 362, 180, 169, 295, 288, 107, 192, 96, 10, 2, 1],
  [190, 181, 320, 229, 152, 288, 202, 106, 105, 192, 2, 3],
  [368, 326, 346, 238, 300, 145, 202, 194, 2, 0],
  [368, 366, 95, 172, 264, 289, 105, 97, 10, 6, 1, 0],
  [368, 279, 346, 88, 154, 148, 240, 21, 8, 6, 1, 0],
  [368, 179, 161, 154, 112, 105, 27, 0],
  [332, 346, 320, 336, 298, 152, 123, 106, 99, 96, 9, 2],
  [284, 181, 346, 341, 230, 298, 151, 288, 106, 103, 193, 10, 4, 0],
  [365, 363, 346, 272, 169, 298, 225, 202, 106, 28, 10, 8, 5, 7, 4, 0],
  [365, 277, 142, 133, 153, 216, 199, 192, 10, 8, 5, 9, 7, 4, 6, 0],
  [188, 360, 179, 177, 229, 44, 240, 103, 99, 11, 9, 2],
  [369, 183, 347, 236, 154, 289, 201, 51, 4, 1],
  [333, 346, 165, 298, 77, 107, 29, 96, 4, 0],
  [189, 363, 347, 340, 336, 251, 114, 100, 97, 10, 8, 9, 6, 0],
  [189, 346, 341, 342, 298, 44, 288, 72, 102, 8, 9, 3],
  [364, 183, 178, 172, 336, 47, 147, 202, 103, 54, 8, 9],
  [364, 321, 299, 225, 288, 59, 97, 2, 1, 0],
  [184, 181, 180, 171, 47, 222, 202, 196, 26, 10, 8, 9],
  [184, 179, 230, 246, 202, 29, 11, 5, 2, 3],
  [182, 237, 131, 124, 202, 53, 192, 1],
  [181, 347, 91, 299, 148, 288, 106, 29, 11, 8, 2, 0],
  [179, 341, 336, 155, 297, 120, 31, 10, 8, 5, 7, 2, 1, 0]]

private def chk59 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 521 523 wit59).isSome = true) := ⟨by decide +kernel⟩

private lemma main59 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 521 523 2 :=
  run_sound chk59.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit60 : List (List ℕ) :=
  [[370, 365, 361, 346, 344, 302, 244, 203, 200, 19, 8, 7, 2, 1],
  [370, 329, 346, 338, 336, 46, 288, 240, 202, 192, 96, 8, 4, 3],
  [370, 333, 176, 336, 298, 225, 35, 54, 10, 4],
  [370, 367, 282, 346, 340, 298, 128, 202, 55, 10, 8, 9, 3, 0],
  [370, 367, 348, 87, 226, 63, 28, 10, 8, 5, 9, 6, 1, 0],
  [370, 331, 95, 337, 248, 73, 57, 10, 8, 5, 9, 7, 3, 0],
  [370, 352, 272, 288, 58, 193, 10, 9, 2, 1],
  [370, 282, 238, 229, 81, 288, 22, 10, 8, 5, 7, 0],
  [370, 360, 346, 344, 133, 209, 202, 106, 194, 192, 96, 10, 7, 0],
  [334, 325, 237, 227, 218, 202, 199, 99, 8, 9, 1, 0],
  [334, 360, 346, 319, 228, 289, 104, 99, 11, 2, 6, 0],
  [286, 181, 346, 232, 298, 296, 123, 199, 49, 9],
  [190, 184, 142, 47, 218, 202, 100, 192, 11, 6, 1, 0],
  [190, 350, 336, 296, 147, 56, 25, 5, 1, 0],
  [190, 366, 275, 314, 298, 70, 23, 49, 6, 0],
  [190, 238, 171, 131, 146, 202, 17, 10, 7, 0],
  [368, 330, 178, 252, 147, 105, 48, 7, 3, 0],
  [368, 186, 346, 92, 298, 224, 288, 55, 11, 7, 2, 1],
  [368, 181, 346, 178, 254, 41, 106, 100, 192, 10, 8, 5, 9, 7, 6, 0],
  [332, 181, 142, 336, 83, 146, 202, 102, 7, 2, 1, 0],
  [284, 360, 180, 94, 87, 154, 294, 144, 199, 97, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [284, 179, 235, 155, 115, 101, 192, 11, 10, 2, 6, 0],
  [365, 361, 322, 171, 168, 218, 106, 97, 5, 4],
  [365, 347, 252, 240, 198, 192, 7, 3],
  [281, 181, 322, 171, 84, 288, 106, 198, 192, 10, 8, 9, 2, 1],
  [369, 360, 348, 231, 292, 145, 201, 97, 8, 4, 1, 0],
  [285, 178, 171, 298, 295, 103, 51, 8, 2, 0],
  [189, 183, 346, 341, 174, 153, 240, 103, 192, 8, 2, 3],
  [331, 276, 177, 336, 298, 224, 73, 201, 102, 10, 8, 7, 3, 0],
  [364, 360, 274, 174, 154, 211, 104, 100, 96, 7, 2, 1],
  [184, 183, 346, 166, 154, 148, 203, 193, 8, 6, 1, 0],
  [184, 346, 178, 171, 299, 294, 197, 195, 11, 0],
  [366, 275, 254, 292, 288, 202, 197, 196, 192, 10, 8, 4],
  [183, 95, 172, 264, 292, 109, 198, 192, 11, 5, 4, 3],
  [143, 231, 153, 144, 106, 33, 5, 1]]

private def chk60 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 523 541 wit60).isSome = true) := ⟨by decide +kernel⟩

private lemma main60 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 523 541 2 :=
  run_sound chk60.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit61 : List (List ℕ) :=
  [[370, 367, 361, 343, 228, 288, 202, 106, 199, 13, 1, 0],
  [370, 328, 346, 322, 157, 290, 202, 56, 195, 10, 8, 5, 9, 7],
  [370, 350, 317, 336, 80, 203, 199, 49, 7, 6, 1, 0],
  [370, 361, 143, 172, 211, 202, 100, 10, 2, 1],
  [370, 360, 347, 269, 336, 83, 241, 58, 50, 11, 8, 9, 1, 0],
  [334, 325, 161, 298, 250, 288, 202, 200, 14, 7, 6, 0],
  [286, 361, 346, 322, 336, 300, 126, 56, 193, 8, 7, 3],
  [190, 282, 346, 140, 247, 216, 100, 192, 10, 5, 2, 3],
  [190, 360, 348, 322, 87, 242, 202, 200, 31, 10, 8, 5, 2, 0],
  [190, 276, 270, 298, 248, 42, 106, 54, 8, 2],
  [368, 280, 276, 336, 296, 217, 56, 51, 10, 8, 4, 0],
  [368, 350, 345, 154, 123, 56, 193, 10, 5, 6],
  [368, 186, 323, 338, 84, 220, 200, 18, 7, 1],
  [368, 279, 236, 336, 84, 249, 202, 56, 192, 10, 8, 5, 7, 3],
  [284, 327, 269, 132, 246, 200, 52, 10, 8, 5, 9, 7, 4, 3],
  [188, 282, 314, 250, 62, 33, 192, 10, 9, 2],
  [188, 327, 136, 298, 154, 42, 104, 97, 10, 1],
  [365, 360, 348, 236, 81, 288, 120, 195, 4, 0],
  [329, 180, 88, 168, 44, 200, 194, 11, 10, 7, 2, 1],
  [281, 275, 265, 298, 59, 99, 10, 8, 5, 9, 6, 0],
  [369, 277, 93, 298, 130, 288, 202, 101, 26, 8, 9, 2],
  [189, 363, 180, 272, 336, 154, 242, 120, 49, 8, 3, 0],
  [189, 361, 95, 336, 298, 82, 217, 200, 26, 10, 7, 6],
  [367, 181, 143, 339, 250, 241, 28, 10, 8, 5, 9, 3],
  [283, 323, 254, 293, 288, 144, 102, 10, 8, 5, 2, 3],
  [184, 277, 142, 85, 116, 202, 201, 193, 9, 2],
  [278, 346, 336, 71, 121, 201, 8, 9],
  [181, 346, 137, 250, 123, 57, 48, 4, 6, 0]]

private def chk61 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 541 547 wit61).isSome = true) := ⟨by decide +kernel⟩

private lemma main61 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 541 547 2 :=
  run_sound chk61.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit62 : List (List ℕ) :=
  [[370, 326, 274, 169, 216, 52, 10, 8, 5, 9, 7, 4],
  [370, 361, 341, 300, 61, 192, 10, 7, 2, 1],
  [334, 183, 316, 296, 150, 58, 49, 10, 5, 2],
  [334, 360, 348, 346, 269, 336, 45, 202, 106, 53, 192, 96, 10, 8, 5, 9, 2, 3],
  [286, 366, 140, 133, 245, 288, 36, 19, 10, 4],
  [190, 279, 346, 344, 227, 42, 32, 192, 48, 2, 6, 0],
  [190, 346, 238, 157, 122, 202, 194, 192, 10, 8, 5, 7, 2, 0],
  [368, 328, 141, 81, 202, 101, 193, 3],
  [368, 184, 360, 88, 130, 39, 32, 10, 8, 7, 2, 1],
  [368, 278, 166, 84, 76, 120, 194, 10, 8, 9],
  [368, 361, 233, 336, 227, 288, 202, 55, 192, 4, 6, 0],
  [368, 270, 298, 127, 36, 194, 192, 10, 8, 5, 9, 7, 4, 3],
  [332, 181, 236, 299, 81, 202, 102, 10, 8, 5, 9, 4, 1, 0],
  [188, 282, 323, 254, 115, 54, 10, 8, 5, 9, 3, 0],
  [188, 176, 87, 151, 36, 100, 192, 11, 8, 6, 1, 0],
  [329, 360, 180, 271, 298, 80, 241, 200, 99, 11, 8, 6],
  [281, 361, 346, 137, 336, 298, 221, 288, 202, 58, 102, 10, 8, 5, 9, 1],
  [369, 360, 348, 236, 85, 76, 104, 98, 8, 6],
  [333, 274, 264, 297, 59, 199, 193, 10, 8, 5, 9, 1],
  [185, 346, 260, 155, 243, 202, 56, 193, 10, 8, 7, 3],
  [367, 325, 269, 132, 148, 107, 105, 96, 10, 2, 6, 0],
  [367, 346, 320, 155, 45, 202, 104, 26, 5, 0],
  [364, 277, 137, 298, 212, 107, 101, 54, 10, 8, 5, 9, 2, 3],
  [280, 340, 131, 74, 202, 34, 96, 4, 6, 0],
  [330, 260, 299, 289, 53, 192, 10, 9],
  [181, 273, 169, 224, 144, 104, 192, 11, 10, 7, 1, 0]]

private def chk62 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 547 557 wit62).isSome = true) := ⟨by decide +kernel⟩

private lemma main62 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 547 557 2 :=
  run_sound chk62.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit63 : List (List ℕ) :=
  [[286, 362, 277, 274, 265, 289, 53, 192, 48, 3],
  [286, 282, 346, 322, 270, 293, 59, 57, 25, 2, 6, 0],
  [286, 279, 346, 341, 296, 78, 202, 106, 53, 195, 6, 0],
  [190, 360, 348, 274, 134, 221, 59, 196, 2, 3],
  [368, 328, 346, 274, 88, 298, 248, 289, 202, 29, 192, 11, 8, 7, 1, 0],
  [368, 362, 143, 88, 81, 37, 195, 10, 8, 7, 2, 1],
  [368, 279, 95, 343, 336, 250, 123, 58, 192, 48, 5, 6, 1, 0],
  [368, 361, 90, 44, 288, 200, 50, 10, 4, 3],
  [332, 360, 348, 140, 133, 35, 192, 11, 2, 0],
  [284, 279, 346, 177, 299, 247, 197, 192, 96, 10, 2, 0],
  [284, 360, 346, 320, 84, 37, 57, 193, 10, 8, 5, 9, 7, 4],
  [188, 363, 177, 264, 292, 106, 192, 9, 3, 0],
  [329, 180, 92, 336, 228, 242, 144, 55, 96, 4],
  [369, 276, 161, 250, 124, 107, 57, 10, 7, 3],
  [333, 360, 275, 273, 248, 217, 200, 30, 2, 3],
  [285, 277, 346, 232, 83, 148, 202, 192, 96, 7],
  [189, 325, 89, 296, 73, 200, 99, 11, 8, 2],
  [367, 277, 177, 336, 251, 38, 48, 2, 1, 0],
  [367, 360, 274, 338, 247, 288, 59, 194, 10, 8, 5, 9, 7, 4, 3, 0],
  [328, 346, 233, 298, 76, 72, 103, 96],
  [184, 360, 275, 89, 85, 152, 39, 56, 97, 10, 8, 5, 7, 2],
  [278, 275, 237, 300, 109, 194, 11, 10, 4, 1],
  [361, 178, 171, 293, 126, 202, 105, 192, 10, 8, 5, 7, 6, 0]]

private def chk63 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 557 563 wit63).isSome = true) := ⟨by decide +kernel⟩

private lemma main63 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 557 563 2 :=
  run_sound chk63.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit64 : List (List ℕ) :=
  [[286, 360, 275, 273, 298, 82, 59, 201, 8, 7, 2, 1],
  [190, 360, 271, 85, 293, 42, 24, 4, 1, 0],
  [368, 283, 346, 272, 298, 221, 240, 101, 11, 8, 7, 2, 1, 0],
  [368, 350, 269, 301, 73, 197, 192, 96, 10, 8, 2, 3],
  [368, 183, 269, 85, 250, 291, 202, 57, 192, 3],
  [332, 325, 176, 224, 288, 35, 193, 5, 4, 3],
  [332, 360, 346, 92, 296, 203, 50, 192],
  [284, 279, 174, 127, 202, 199, 25, 7, 2, 1],
  [188, 361, 311, 336, 132, 290, 200, 52, 10, 8, 5, 7, 2, 1],
  [188, 276, 177, 132, 291, 202, 192, 11, 5, 0],
  [365, 360, 95, 270, 298, 149, 107, 199, 13, 1],
  [281, 323, 316, 298, 151, 200, 193, 10, 5, 4],
  [285, 360, 347, 266, 130, 241, 202, 192, 48, 5, 4, 3],
  [285, 346, 237, 226, 289, 53, 10, 8, 5, 1],
  [189, 360, 322, 336, 288, 72, 55, 10, 9, 2],
  [367, 360, 235, 298, 149, 240, 57, 192, 96, 2, 6, 0],
  [283, 180, 341, 298, 130, 75, 202, 56, 193, 11, 3, 0],
  [364, 360, 323, 88, 250, 219, 104, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [326, 95, 85, 298, 244, 72, 55, 11, 7, 6, 1, 0],
  [182, 178, 171, 298, 294, 202, 58, 99, 10, 5],
  [277, 321, 298, 117, 58, 192, 10, 6],
  [368, 283, 346, 344, 255, 76, 202, 200, 192, 10, 4, 1],
  [368, 184, 272, 301, 292, 107, 11, 10, 9, 0],
  [368, 361, 179, 336, 293, 73, 18, 4, 6, 0],
  [332, 181, 141, 264, 77, 73, 57, 193, 10, 4, 6, 0],
  [284, 186, 310, 83, 225, 200, 31, 11, 10, 7],
  [284, 183, 94, 162, 63, 194, 192, 96, 9, 6],
  [188, 181, 344, 298, 248, 291, 202, 29, 10, 8, 2, 3],
  [365, 275, 316, 130, 121, 57, 192, 96, 2, 3],
  [329, 346, 271, 253, 242, 202, 58, 192, 96, 10, 5, 6, 1, 0],
  [281, 279, 143, 174, 247, 288, 202, 53, 7, 2, 1, 0],
  [285, 183, 269, 154, 289, 103, 192, 11, 8, 9],
  [367, 183, 346, 176, 44, 240, 99, 10, 8, 5, 9, 7, 2, 1],
  [367, 277, 92, 312, 39, 192, 48, 8, 3, 0],
  [331, 360, 337, 130, 288, 72, 31, 11, 8, 9, 1, 0],
  [364, 360, 275, 141, 84, 206, 32, 192, 10, 8, 7, 2],
  [280, 95, 136, 245, 207, 57, 51, 3],
  [184, 180, 321, 247, 288, 49, 1, 0],
  [361, 95, 268, 264, 288, 72, 33, 11, 5, 2, 1, 0],
  [276, 165, 153, 288, 192, 48, 7, 2]]

private def chk64 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 563 571 wit64).isSome = true) := ⟨by decide +kernel⟩

private lemma main64 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 563 571 2 :=
  run_sound chk64.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit65 : List (List ℕ) :=
  [[368, 362, 360, 346, 305, 298, 46, 217, 20, 10, 5, 6, 1, 0],
  [368, 360, 347, 269, 298, 45, 58, 194, 192, 48, 4, 0],
  [332, 275, 93, 169, 247, 241, 202, 58, 194, 192, 48, 6],
  [284, 183, 94, 336, 299, 45, 203, 53, 192, 8],
  [284, 181, 269, 312, 247, 37, 194, 11, 10, 6],
  [188, 275, 345, 336, 46, 75, 100, 10, 8, 6],
  [329, 360, 263, 85, 298, 43, 104, 192, 8, 7, 2, 0],
  [281, 279, 346, 94, 336, 250, 73, 101, 10, 8, 5, 7, 3, 0],
  [281, 325, 273, 169, 223, 60, 192, 96, 10, 5, 4, 0],
  [285, 360, 348, 89, 312, 115, 104, 48, 5, 2, 6, 0],
  [367, 360, 348, 344, 270, 247, 288, 202, 58, 11, 8, 7, 1, 0],
  [367, 180, 138, 241, 202, 200, 102, 8, 9, 2],
  [283, 360, 324, 343, 298, 127, 98, 8, 4, 3],
  [352, 134, 116, 59, 57, 192, 96, 10, 2, 3],
  [184, 346, 237, 299, 242, 202, 17, 10, 2, 3],
  [362, 95, 261, 152, 73, 202, 9, 3],
  [360, 275, 309, 298, 149, 288, 36, 193, 10, 7, 6, 0],
  [332, 346, 341, 83, 291, 202, 58, 52, 10, 4, 6, 0],
  [284, 279, 94, 336, 84, 288, 100, 10, 8, 9, 3, 0],
  [188, 360, 92, 265, 298, 296, 108, 192, 11, 10, 2, 1],
  [365, 349, 336, 131, 78, 200, 194, 8, 3, 0],
  [329, 324, 265, 298, 76, 288, 202, 58, 51, 11, 4, 1],
  [281, 277, 142, 135, 118, 202, 33, 48, 8, 4, 1, 0],
  [369, 95, 319, 84, 109, 51, 8, 4, 6, 0],
  [185, 95, 270, 83, 40, 58, 28, 10, 8, 5, 9, 7],
  [367, 279, 91, 336, 130, 241, 23, 10, 2, 1],
  [283, 360, 345, 131, 246, 202, 32, 96, 9, 6],
  [187, 360, 346, 178, 336, 298, 224, 216, 198, 96, 5, 2, 6, 0],
  [280, 360, 323, 175, 46, 106, 27, 4],
  [362, 263, 299, 78, 200, 98, 10, 8, 5, 7, 6, 0],
  [363, 179, 314, 298, 149, 59, 49, 4, 6, 0],
  [279, 178, 234, 250, 150, 199, 97, 10, 9, 1]]

private def chk65 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 571 587 wit65).isSome = true) := ⟨by decide +kernel⟩

private lemma main65 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 571 587 2 :=
  run_sound chk65.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit66 : List (List ℕ) :=
  [[365, 276, 308, 298, 77, 289, 192, 96, 10, 4, 1, 0],
  [281, 282, 178, 298, 226, 288, 202, 199, 11, 10, 7, 0],
  [281, 279, 344, 47, 242, 200, 52, 10, 8, 2, 6, 0],
  [357, 92, 264, 248, 64, 32, 13, 6],
  [285, 277, 272, 337, 298, 248, 242, 107, 194, 11, 2, 3],
  [189, 347, 273, 265, 83, 242, 288, 202, 200, 196, 7, 6, 1, 0],
  [367, 279, 95, 343, 83, 69, 202, 103, 24, 6],
  [187, 360, 272, 134, 247, 240, 55, 48, 8, 7],
  [362, 346, 137, 336, 298, 224, 288, 202, 56, 194, 10, 8, 5, 9, 7, 0],
  [278, 276, 175, 296, 72, 56, 98, 11, 8, 1],
  [363, 176, 83, 242, 198, 8, 4, 3],
  [324, 271, 265, 128, 37, 26, 2, 3],
  [369, 360, 266, 298, 82, 220, 202, 57, 51, 11, 8, 7, 2, 0],
  [333, 360, 275, 270, 298, 202, 200, 28, 11, 9, 3, 0],
  [285, 277, 317, 336, 298, 43, 202, 200, 51, 11, 8, 7, 3, 0],
  [367, 279, 161, 221, 58, 27, 8, 7, 4, 0],
  [367, 276, 272, 90, 154, 241, 200, 52, 48, 8, 7, 6],
  [331, 323, 266, 298, 212, 202, 58, 51, 10, 8, 2, 3],
  [184, 179, 337, 47, 78, 58, 98, 11, 2, 3],
  [279, 95, 91, 84, 81, 288, 202, 101, 96, 2],
  [325, 321, 298, 46, 72, 55, 10, 8, 4, 1],
  [236, 47, 40, 201, 54, 11, 2, 1],
  [285, 277, 346, 271, 299, 113, 33, 192, 8, 7, 2, 1],
  [367, 361, 347, 273, 85, 298, 214, 202, 53, 50, 10, 8, 5, 9, 6, 0],
  [331, 346, 272, 170, 79, 202, 56, 50, 192, 5, 2, 3],
  [283, 276, 273, 169, 292, 202, 58, 50, 10, 8, 4, 0],
  [364, 95, 92, 337, 203, 57, 96, 11, 2, 1],
  [282, 360, 274, 169, 249, 120, 48, 7, 1, 0],
  [452, 257, 47, 385, 202, 58, 97, 5, 2, 1],
  [466, 235, 440, 90, 118, 298, 58, 31, 10, 8, 7, 6]]

private def chk66 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 587 601 wit66).isSome = true) := ⟨by decide +kernel⟩

private lemma main66 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 587 601 2 :=
  run_sound chk66.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit67 : List (List ℕ) :=
  [[367, 360, 348, 344, 85, 298, 82, 66, 55, 192, 48, 4],
  [283, 277, 271, 337, 76, 73, 201, 192, 3, 0],
  [364, 346, 344, 160, 248, 242, 288, 50, 7, 0],
  [280, 277, 273, 296, 202, 106, 10, 8, 5, 0],
  [351, 338, 168, 66, 33, 10, 8, 5, 9, 7, 4, 3],
  [280, 277, 234, 82, 246, 35, 194, 192, 48, 9, 1, 0],
  [362, 360, 275, 140, 297, 202, 55, 192, 10, 8, 5, 4, 1, 0],
  [362, 341, 249, 288, 72, 199, 193, 10],
  [274, 254, 149, 49, 8, 7, 2, 1],
  [282, 347, 298, 76, 31, 10, 8, 4, 6, 0],
  [279, 323, 314, 298, 82, 246, 288, 56, 51, 11, 10, 0],
  [360, 346, 320, 251, 75, 56, 54, 192, 5, 2, 6, 0]]

private def chk67 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 33297363855 66380041728 601 0 wit67).isSome = true) := ⟨by decide +kernel⟩

private lemma main67 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 1)] 601 0 2 :=
  run_sound chk67.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit68 : List (List ℕ) :=
  []

private def chk68 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 16349005652805 32592735407232 493 509 wit68).isSome = true) := ⟨by decide +kernel⟩

private lemma main68 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 493 509 2 :=
  run_sound chk68.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit69 : List (List ℕ) :=
  []

private def chk69 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 16349005652805 32592735407232 509 541 wit69).isSome = true) := ⟨by decide +kernel⟩

private lemma main69 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 509 541 2 :=
  run_sound chk69.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit70 : List (List ℕ) :=
  []

private def chk70 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 16349005652805 32592735407232 541 571 wit70).isSome = true) := ⟨by decide +kernel⟩

private lemma main70 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 541 571 2 :=
  run_sound chk70.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit71 : List (List ℕ) :=
  [[538, 137, 394, 480, 442, 41, 298, 297, 49, 6],
  [419, 401, 394, 386, 343, 313, 290, 11, 8, 7, 3, 0]]

private def chk71 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 16349005652805 32592735407232 571 0 wit71).isSome = true) := ⟨by decide +kernel⟩

private lemma main71 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (491, 2)] 571 0 2 :=
  run_sound chk71.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit72 : List (List ℕ) :=
  []

private def chk72 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 491 491 wit72).isSome = true) := ⟨by decide +kernel⟩

private lemma main72 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 491 491 3 :=
  run_sound chk72.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit73 : List (List ℕ) :=
  []

private def chk73 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 493 499 wit73).isSome = true) := ⟨by decide +kernel⟩

private lemma main73 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 493 499 3 :=
  run_sound chk73.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit74 : List (List ℕ) :=
  [[370, 368, 367, 362, 360, 323, 340, 132, 288, 202, 106, 200, 192, 11, 8, 7, 6, 0],
  [370, 368, 364, 361, 346, 322, 341, 337, 299, 46, 289, 203, 33, 192, 10, 4],
  [370, 368, 364, 360, 346, 142, 298, 203, 34, 192, 10, 8, 5, 0],
  [370, 332, 277, 313, 295, 288, 240, 202, 103, 11, 8, 9, 1, 0],
  [370, 188, 360, 324, 343, 234, 128, 121, 32, 11, 8, 9, 3, 0],
  [370, 365, 143, 340, 336, 127, 202, 200, 192, 7, 3, 0],
  [370, 185, 361, 344, 136, 224, 289, 103, 8, 4],
  [370, 357, 338, 336, 312, 298, 295, 147, 20, 10, 5, 0],
  [370, 333, 346, 322, 314, 298, 46, 288, 202, 106, 199, 192, 7, 3],
  [370, 367, 330, 235, 298, 250, 217, 103, 192, 10, 8, 5, 9, 4, 1, 0],
  [370, 187, 181, 317, 336, 168, 43, 106, 198, 3],
  [370, 328, 233, 336, 152, 289, 35, 194, 10, 8, 5, 9, 3, 0],
  [370, 362, 319, 131, 64, 105, 96, 8, 3, 0],
  [370, 366, 346, 262, 298, 154, 73, 14, 2, 3],
  [370, 181, 346, 344, 136, 129, 144, 105, 99, 10, 8, 7],
  [334, 186, 347, 235, 336, 130, 39, 202, 192, 11, 8, 7, 6, 0],
  [334, 325, 344, 229, 296, 289, 200, 192, 11, 10, 4, 0],
  [334, 360, 346, 166, 119, 202, 200, 18, 7, 2],
  [190, 184, 360, 180, 233, 336, 45, 202, 106, 103, 11, 8, 2, 3],
  [190, 182, 346, 176, 336, 168, 149, 289, 202, 104, 193, 10, 8, 5, 7, 0],
  [190, 186, 239, 268, 294, 216, 199, 11, 10, 4],
  [190, 361, 346, 345, 336, 168, 129, 203, 198, 10, 8, 0],
  [368, 184, 346, 178, 172, 298, 221, 121, 100, 7],
  [368, 354, 319, 336, 296, 202, 106, 28, 11, 10, 4, 1],
  [368, 363, 263, 169, 148, 144, 201, 193, 10, 7],
  [332, 181, 179, 321, 336, 298, 293, 204, 192, 11, 10, 2, 6, 0],
  [332, 141, 168, 152, 291, 199, 10, 8, 2, 3],
  [365, 362, 179, 172, 169, 298, 294, 204, 99, 9, 1, 0],
  [365, 183, 360, 346, 174, 298, 153, 37, 28, 10, 5, 2, 6, 0],
  [329, 181, 340, 169, 298, 224, 288, 106, 105, 99, 9, 6],
  [369, 183, 180, 234, 149, 53, 10, 5],
  [333, 347, 322, 169, 298, 222, 202, 26, 10, 8, 3, 0],
  [185, 346, 172, 169, 82, 202, 200, 97, 24, 0],
  [189, 183, 346, 344, 336, 154, 202, 96, 10, 1],
  [189, 179, 343, 168, 129, 288, 202, 101, 96, 10, 8, 7, 1, 0],
  [331, 347, 236, 312, 125, 288, 9, 6],
  [364, 360, 340, 336, 130, 144, 100, 10, 8, 5, 7, 2, 1, 0],
  [187, 178, 165, 130, 202, 103, 11, 10, 7, 6],
  [184, 181, 137, 298, 292, 145, 144, 197, 103, 96, 10, 8, 5, 6, 1, 0],
  [354, 233, 168, 59, 192, 10, 8, 1],
  [363, 319, 153, 288, 120, 102, 10, 8, 4, 1]]

private def chk74 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 501 509 wit74).isSome = true) := ⟨by decide +kernel⟩

private lemma main74 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 501 509 2 :=
  run_sound chk74.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit75 : List (List ℕ) :=
  [[370, 368, 362, 277, 338, 313, 296, 290, 203, 193, 11, 7, 2, 1],
  [370, 368, 362, 263, 336, 298, 44, 288, 202, 104, 10, 8, 5, 2, 6, 0],
  [370, 188, 346, 322, 319, 153, 288, 202, 197, 192, 96, 11, 2, 1],
  [370, 365, 361, 346, 343, 315, 298, 68, 107, 10, 8, 5, 9, 7, 4, 3],
  [370, 185, 360, 95, 336, 312, 290, 202, 200, 30, 10, 8, 6, 0],
  [370, 333, 180, 93, 83, 288, 202, 101, 193, 96, 5, 1],
  [370, 367, 330, 346, 233, 85, 127, 288, 201, 11, 10, 4],
  [370, 367, 351, 141, 226, 288, 200, 194, 11, 8, 1, 0],
  [370, 331, 360, 346, 233, 336, 131, 122, 192, 96, 10, 5],
  [370, 184, 346, 344, 337, 226, 126, 202, 192, 96, 8, 2, 1, 0],
  [370, 366, 344, 174, 298, 151, 107, 105, 10, 8, 5, 6, 1, 0],
  [370, 360, 348, 346, 175, 298, 296, 147, 200, 194, 192, 10, 8, 4, 6, 0],
  [370, 323, 169, 153, 33, 192, 10, 7, 2, 1],
  [334, 183, 237, 47, 291, 104, 30, 8, 3, 0],
  [286, 360, 317, 46, 288, 216, 103, 8, 7, 2, 1, 0],
  [190, 328, 180, 237, 298, 213, 202, 201, 96, 5, 1, 0],
  [190, 184, 360, 348, 346, 338, 131, 218, 107, 28, 2, 0],
  [190, 186, 180, 320, 171, 298, 41, 288, 202, 106, 199, 192, 5, 2],
  [190, 169, 154, 202, 29, 11, 7, 1],
  [368, 184, 346, 320, 337, 298, 125, 202, 106, 102, 11, 8, 9, 3],
  [368, 326, 171, 155, 297, 288, 101, 194, 10, 8, 5, 9, 7, 4, 2, 3],
  [368, 183, 323, 319, 155, 41, 144, 200, 30, 10, 8, 7, 2, 0],
  [368, 178, 298, 214, 144, 200, 192, 5, 2, 3],
  [332, 183, 344, 336, 228, 124, 200, 8, 2, 3],
  [365, 362, 133, 295, 216, 199, 10, 8, 5, 2, 1, 0],
  [365, 282, 236, 336, 132, 218, 202, 101, 8, 6],
  [365, 181, 323, 340, 229, 130, 37, 104, 52, 1],
  [188, 347, 321, 336, 152, 288, 202, 106, 199, 97, 8, 4],
  [369, 360, 347, 236, 298, 223, 33, 192, 5, 2],
  [285, 143, 339, 148, 288, 101, 10, 4, 1, 0],
  [189, 183, 347, 341, 234, 226, 38, 202, 106, 193, 8, 6, 1, 0],
  [367, 348, 169, 70, 196, 99, 11, 8, 9, 3],
  [364, 183, 239, 231, 154, 222, 32, 8, 7, 2, 1, 0],
  [364, 179, 176, 168, 125, 107, 56, 8, 7, 6, 1, 0],
  [187, 346, 178, 169, 297, 202, 198, 6, 1, 0],
  [184, 340, 299, 293, 148, 109, 99, 11, 6, 0],
  [182, 347, 172, 169, 155, 293, 288, 197, 194, 8, 7, 0],
  [183, 360, 166, 155, 293, 43, 53, 11, 8, 1],
  [238, 315, 298, 292, 145, 202, 197, 103, 96, 10, 2, 3]]

private def chk75 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 509 521 wit75).isSome = true) := ⟨by decide +kernel⟩

private lemma main75 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 509 521 2 :=
  run_sound chk75.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit76 : List (List ℕ) :=
  [[370, 332, 360, 346, 141, 68, 202, 32, 192, 7, 3, 0],
  [370, 281, 360, 322, 267, 225, 36, 192, 10, 8, 5, 9, 7, 3],
  [370, 369, 344, 338, 336, 298, 226, 288, 104, 25, 8, 7, 3, 0],
  [370, 367, 327, 314, 118, 240, 196, 11, 10, 9],
  [370, 331, 347, 174, 298, 124, 202, 106, 32, 193, 10, 5, 6, 0],
  [370, 328, 347, 272, 336, 298, 77, 203, 105, 192, 10, 8, 5, 6, 1, 0],
  [370, 184, 347, 257, 130, 108, 27, 10, 1, 0],
  [370, 182, 346, 142, 133, 295, 37, 52, 10, 8, 3, 0],
  [358, 346, 344, 134, 296, 288, 35, 194, 10, 8, 2, 3],
  [334, 360, 348, 139, 228, 117, 34, 7, 2, 0],
  [286, 360, 322, 159, 121, 29, 11, 10, 7, 6, 1, 0],
  [190, 184, 95, 133, 152, 217, 53, 11, 10, 7],
  [190, 278, 175, 312, 153, 194, 192, 96, 7, 6],
  [190, 183, 346, 236, 337, 298, 224, 288, 59, 193, 8, 7, 2, 1],
  [190, 360, 179, 235, 298, 149, 36, 102, 24, 7, 6, 0],
  [190, 346, 177, 168, 150, 202, 10, 4, 1, 0],
  [368, 330, 176, 336, 264, 76, 202, 105, 48, 6],
  [356, 310, 168, 44, 288, 36, 50, 4],
  [332, 325, 314, 298, 128, 107, 192, 96, 5, 4],
  [332, 132, 295, 288, 202, 104, 192, 96, 5, 6, 1, 0],
  [365, 362, 233, 169, 298, 295, 106, 28, 11, 7, 3, 0],
  [365, 363, 271, 298, 221, 288, 107, 100, 97, 10, 8, 5, 7, 6],
  [365, 183, 322, 339, 131, 294, 202, 192, 96, 8, 6, 0],
  [281, 360, 273, 298, 223, 199, 10, 6],
  [369, 361, 346, 236, 336, 154, 147, 106, 25, 7],
  [357, 172, 336, 155, 244, 202, 34, 99, 96, 8, 1, 0],
  [189, 282, 236, 336, 155, 249, 288, 202, 104, 7, 1, 0],
  [189, 323, 172, 168, 77, 120, 31, 8],
  [283, 143, 339, 294, 106, 103, 102, 10, 5, 6],
  [280, 271, 130, 202, 103, 102, 11, 8, 7, 0],
  [326, 239, 155, 64, 98, 4],
  [363, 275, 133, 41, 288, 107, 197, 97, 11, 8, 4, 3],
  [181, 179, 341, 228, 124, 197, 103, 10, 7, 6, 1, 0],
  [346, 137, 336, 63, 26, 10, 8, 5, 7, 0]]

private def chk76 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 521 523 wit76).isSome = true) := ⟨by decide +kernel⟩

private lemma main76 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 521 523 2 :=
  run_sound chk76.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit77 : List (List ℕ) :=
  [[370, 185, 239, 337, 298, 153, 202, 196, 25, 8, 2, 0],
  [370, 333, 347, 338, 290, 288, 202, 200, 194, 192, 11, 5, 6, 0],
  [370, 367, 181, 136, 155, 289, 202, 106, 198, 8, 2, 0],
  [370, 187, 347, 305, 298, 296, 124, 202, 197, 11, 10, 9, 1, 0],
  [370, 184, 346, 344, 134, 129, 200, 193, 10, 8, 5, 9],
  [370, 362, 360, 347, 273, 298, 247, 199, 193, 10, 8, 9, 1, 0],
  [370, 363, 346, 322, 136, 298, 296, 122, 202, 106, 50, 9, 2, 1],
  [334, 327, 346, 343, 336, 84, 290, 288, 106, 192, 10, 7, 4, 0],
  [286, 183, 346, 322, 88, 224, 202, 34, 10, 8, 5, 4, 1, 0],
  [190, 362, 360, 348, 274, 298, 125, 288, 104, 49, 8, 6, 1, 0],
  [190, 362, 180, 345, 336, 264, 220, 107, 196, 11, 10, 4],
  [190, 186, 179, 175, 312, 81, 202, 32, 192, 24, 7, 3],
  [190, 360, 324, 93, 84, 216, 196, 24, 2, 3],
  [368, 352, 89, 298, 46, 219, 103, 193, 8, 4, 1, 0],
  [368, 280, 320, 229, 149, 288, 106, 98, 24, 4],
  [368, 279, 175, 336, 290, 202, 200, 25, 9, 0],
  [332, 360, 348, 233, 336, 298, 46, 288, 107, 193, 11, 1],
  [332, 323, 139, 298, 224, 73, 28, 8],
  [284, 179, 177, 336, 227, 202, 105, 97, 1, 0],
  [365, 354, 343, 228, 295, 31, 10, 8, 5, 9, 7, 0],
  [365, 325, 94, 83, 150, 202, 104, 98, 11, 8, 4, 3],
  [365, 360, 239, 172, 312, 41, 288, 35, 100, 192, 10, 5, 3, 0],
  [369, 183, 346, 341, 339, 298, 117, 202, 32, 2],
  [369, 360, 322, 298, 224, 120, 192, 10, 8, 5, 9, 7, 4, 1],
  [333, 236, 168, 297, 288, 36, 103, 48, 2, 0],
  [189, 183, 347, 178, 314, 298, 296, 106, 102, 8, 7, 6],
  [367, 179, 317, 133, 243, 100, 192, 10, 2, 1],
  [364, 360, 347, 262, 336, 225, 35, 194, 10, 9],
  [184, 360, 239, 86, 226, 291, 200, 97, 11, 10, 4, 0],
  [330, 346, 89, 41, 288, 108, 192, 10, 8, 6],
  [183, 346, 236, 211, 106, 198, 13, 4],
  [346, 319, 132, 242, 28, 10, 8, 5, 6, 0]]

private def chk77 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 523 541 wit77).isSome = true) := ⟨by decide +kernel⟩

private lemma main77 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 523 541 2 :=
  run_sound chk77.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit78 : List (List ℕ) :=
  [[370, 328, 347, 343, 299, 41, 288, 202, 193, 192, 8, 4, 1, 0],
  [370, 363, 237, 223, 107, 54, 10, 8, 4, 3],
  [358, 276, 87, 44, 202, 57, 192, 96, 8, 7, 2, 1],
  [334, 360, 348, 269, 85, 290, 288, 202, 29, 10, 8, 5, 4, 3],
  [334, 346, 273, 290, 288, 202, 200, 49, 9, 3],
  [286, 181, 344, 337, 298, 117, 194, 48, 4, 0],
  [190, 348, 226, 219, 200, 55, 9, 6],
  [368, 364, 346, 322, 318, 47, 288, 36, 199, 192, 7, 2],
  [368, 362, 360, 239, 270, 298, 219, 199, 192, 96, 10, 6, 1, 0],
  [368, 350, 141, 264, 223, 240, 196, 24, 2, 3],
  [368, 183, 346, 94, 298, 223, 202, 106, 201, 10, 8, 5, 4, 3],
  [356, 346, 233, 251, 290, 196, 10, 8, 5, 2],
  [332, 360, 322, 134, 124, 36, 199, 25, 8, 0],
  [284, 183, 143, 304, 125, 107, 194, 192, 11, 9, 1, 0],
  [188, 349, 231, 298, 147, 202, 197, 48, 9, 3],
  [329, 346, 91, 215, 241, 101, 26, 8, 7, 1],
  [281, 360, 348, 92, 336, 251, 151, 288, 35, 194, 192, 10, 8, 4, 6, 0],
  [369, 277, 321, 169, 81, 202, 103, 97, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [333, 360, 178, 266, 250, 294, 35, 26, 10, 8, 6, 0],
  [189, 351, 93, 336, 168, 81, 202, 101, 5, 0],
  [189, 183, 346, 342, 82, 288, 202, 105, 13, 2, 1, 0],
  [331, 276, 237, 227, 79, 202, 58, 97, 10, 9, 1, 0],
  [364, 277, 322, 131, 124, 202, 199, 49, 5, 1],
  [328, 142, 169, 154, 241, 26, 8, 2],
  [362, 140, 133, 44, 288, 120, 102, 11, 4, 3],
  [361, 341, 169, 298, 75, 202, 198, 192, 11, 10, 7, 2, 1, 0]]

private def chk78 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 541 547 wit78).isSome = true) := ⟨by decide +kernel⟩

private lemma main78 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 541 547 2 :=
  run_sound chk78.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit79 : List (List ℕ) :=
  [[358, 143, 337, 247, 288, 202, 34, 27, 10, 5],
  [334, 360, 311, 336, 228, 244, 203, 199, 195, 10, 8, 7],
  [286, 327, 269, 265, 250, 289, 202, 58, 49, 4, 6, 0],
  [286, 325, 344, 158, 113, 50, 10, 7],
  [190, 360, 348, 346, 268, 336, 43, 202, 194, 11, 5, 0],
  [368, 328, 347, 175, 264, 66, 97, 8, 7, 2],
  [368, 362, 263, 336, 70, 59, 55, 10, 4, 0],
  [368, 327, 93, 336, 84, 129, 288, 194, 192, 11, 8, 7, 4, 0],
  [368, 361, 237, 264, 42, 202, 32, 192, 8, 7, 3, 0],
  [332, 361, 92, 227, 79, 202, 194, 10, 8, 5, 2, 1],
  [284, 361, 179, 265, 68, 202, 51, 10, 8, 7, 4, 0],
  [284, 95, 88, 168, 62, 105, 192, 10, 8, 5],
  [188, 363, 236, 336, 83, 115, 104, 102, 5, 2],
  [329, 360, 239, 134, 226, 288, 216, 194, 10, 8, 5, 9, 7, 6, 1, 0],
  [369, 324, 172, 251, 43, 200, 52, 24, 7, 1],
  [333, 181, 177, 251, 151, 202, 106, 105, 10, 8, 4, 0],
  [285, 181, 272, 336, 298, 212, 59, 55, 192, 8, 7, 6],
  [189, 325, 142, 169, 298, 75, 99, 11, 10, 0],
  [367, 277, 237, 336, 131, 75, 202, 53, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [367, 360, 346, 340, 312, 242, 72, 55, 192, 10, 5, 3],
  [187, 141, 336, 47, 288, 107, 104, 98, 10, 5, 4, 3],
  [184, 360, 347, 155, 290, 104, 194, 96, 4, 0],
  [278, 239, 138, 147, 202, 106, 55, 96, 4, 3],
  [361, 322, 41, 288, 35, 11, 10, 9]]

private def chk79 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 547 557 wit79).isSome = true) := ⟨by decide +kernel⟩

private lemma main79 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 547 557 2 :=
  run_sound chk79.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit80 : List (List ℕ) :=
  [[286, 360, 348, 322, 234, 298, 80, 202, 21, 48, 7, 6],
  [368, 331, 360, 346, 93, 85, 296, 123, 52, 48, 5, 6, 1, 0],
  [368, 283, 360, 143, 265, 82, 246, 202, 199, 51, 10, 8, 7, 6, 1, 0],
  [368, 280, 360, 274, 138, 152, 240, 197, 11, 8, 2, 3],
  [368, 363, 93, 336, 47, 288, 194, 10, 5, 0],
  [368, 93, 133, 45, 202, 22, 10, 8, 5, 9, 7, 4],
  [284, 282, 322, 267, 224, 121, 56, 25, 7, 3],
  [284, 279, 346, 271, 251, 290, 59, 96, 9, 1],
  [188, 183, 320, 336, 132, 247, 288, 202, 197, 192, 10, 5, 1, 0],
  [365, 360, 348, 236, 313, 297, 288, 107, 19, 8, 1, 0],
  [329, 181, 322, 265, 118, 101, 192, 8, 1, 0],
  [329, 324, 342, 125, 200, 51, 10, 8, 7, 2],
  [185, 347, 141, 224, 121, 34, 193, 7, 6, 0],
  [189, 360, 346, 235, 227, 147, 98, 11, 9, 2],
  [367, 183, 95, 235, 297, 54, 10, 8, 5, 4],
  [367, 360, 346, 234, 226, 205, 52, 11, 5, 2, 6, 0],
  [283, 180, 163, 114, 105, 11, 8, 3],
  [328, 322, 337, 82, 217, 58, 99, 11, 8, 2, 6, 0],
  [280, 346, 341, 135, 250, 222, 202, 106, 102, 7, 4, 0],
  [186, 308, 83, 216, 21, 8, 4, 0],
  [181, 346, 236, 336, 81, 121, 200, 96, 9, 2],
  [368, 364, 320, 337, 294, 56, 27, 10, 9, 3],
  [368, 280, 360, 89, 298, 77, 37, 197, 48, 4, 1, 0],
  [368, 278, 347, 88, 83, 295, 203, 197, 192, 96, 10, 8, 5, 1],
  [356, 346, 92, 47, 288, 240, 100, 10, 7, 2],
  [284, 282, 274, 131, 75, 202, 54, 11, 5, 2, 6, 0],
  [284, 360, 88, 82, 146, 200, 98, 10, 8, 5, 9, 4, 6, 0],
  [188, 277, 322, 85, 250, 242, 120, 198, 10, 7, 2, 0],
  [365, 360, 346, 299, 223, 202, 58, 192, 96, 10, 6, 0],
  [281, 327, 269, 336, 299, 81, 288, 204, 192, 11, 5, 2],
  [281, 360, 323, 133, 40, 202, 106, 98, 11, 7, 4, 0],
  [281, 272, 253, 241, 202, 56, 192, 11, 10, 2, 6, 0],
  [189, 277, 91, 298, 249, 288, 202, 199, 27, 2],
  [355, 142, 336, 299, 288, 36, 28, 10, 3, 0],
  [331, 345, 312, 151, 199, 27, 10, 9, 1, 0],
  [364, 360, 347, 342, 73, 56, 99, 10, 8, 5, 9, 7, 4, 2],
  [280, 346, 137, 80, 123, 32, 49, 8, 9, 3],
  [326, 322, 336, 298, 148, 202, 192, 8, 7, 1],
  [366, 274, 267, 47, 242, 58, 99, 10, 8, 7, 2, 1],
  [362, 322, 435, 244, 107, 32, 11, 5, 4, 0],
  [538, 465, 251, 247, 131, 110, 289, 8, 2, 0]]

private def chk80 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 557 569 wit80).isSome = true) := ⟨by decide +kernel⟩

private lemma main80 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 557 569 2 :=
  run_sound chk80.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit81 : List (List ℕ) :=
  [[368, 278, 311, 251, 78, 58, 194, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [368, 277, 274, 338, 298, 249, 200, 52, 10, 0],
  [284, 282, 346, 320, 231, 248, 42, 200, 55, 24, 2, 1],
  [284, 360, 340, 153, 202, 29, 11, 10, 2, 1],
  [365, 360, 348, 274, 85, 248, 145, 52, 192, 11, 10, 2],
  [365, 275, 138, 298, 69, 201, 192, 96, 8, 7, 2, 0],
  [281, 279, 346, 261, 209, 202, 199, 192, 48, 7, 4, 0],
  [369, 360, 272, 171, 130, 53, 5, 6],
  [333, 347, 319, 131, 73, 202, 55, 192, 96, 10, 7, 2],
  [285, 361, 238, 337, 242, 288, 51, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [367, 360, 311, 227, 290, 107, 57, 96, 4, 0],
  [187, 346, 320, 298, 117, 202, 194, 5, 2, 0],
  [328, 274, 229, 82, 206, 16, 7, 2],
  [184, 275, 266, 264, 152, 109, 26, 2, 6, 0],
  [366, 344, 301, 75, 202, 199, 192, 96, 8, 9],
  [361, 341, 227, 76, 240, 196, 10, 5, 2, 0],
  [360, 180, 173, 298, 45, 35, 52, 11, 10, 7, 2, 0],
  [368, 276, 319, 250, 112, 57, 192, 10, 8, 2, 6, 0],
  [284, 279, 346, 94, 314, 298, 112, 197, 49, 8, 7, 3],
  [188, 360, 346, 92, 336, 296, 217, 199, 48, 9, 2, 1],
  [365, 346, 142, 85, 293, 59, 199, 195, 10, 8, 2, 3],
  [329, 360, 348, 322, 267, 298, 246, 23, 10, 4],
  [281, 277, 346, 340, 250, 242, 202, 53, 193, 11, 10, 2],
  [185, 143, 302, 219, 53, 192, 24, 4, 6, 0],
  [285, 361, 303, 247, 288, 72, 101, 11, 2, 3],
  [285, 360, 143, 88, 228, 223, 240, 201, 5, 0],
  [355, 260, 226, 288, 59, 29, 11, 4, 6, 0],
  [280, 360, 275, 171, 76, 59, 53, 6],
  [280, 142, 132, 76, 102, 8, 7, 6],
  [362, 143, 232, 226, 217, 105, 48, 4],
  [363, 346, 94, 132, 220, 35, 99, 10, 8, 5, 9, 7, 2, 3],
  [360, 346, 269, 267, 250, 75, 202, 200, 192, 10, 8, 9, 1, 0],
  [515, 362, 308, 395, 122, 59, 195, 8, 7, 2, 1, 0],
  [468, 233, 370, 323, 337, 34, 99, 11]]

private def chk81 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 569 577 wit81).isSome = true) := ⟨by decide +kernel⟩

private lemma main81 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 569 577 2 :=
  run_sound chk81.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit82 : List (List ℕ) :=
  [[188, 167, 154, 288, 20, 11, 2, 0],
  [365, 267, 288, 200, 99, 8, 2, 1],
  [281, 279, 142, 250, 75, 104, 192, 96, 8, 7, 1, 0],
  [281, 277, 94, 90, 82, 242, 72, 33, 192, 11, 9, 3],
  [333, 360, 346, 238, 336, 249, 240, 200, 50, 11, 10, 7, 4, 0],
  [285, 360, 317, 292, 72, 194, 192, 48, 8, 6],
  [367, 351, 93, 265, 298, 46, 288, 59, 194, 192, 11, 0],
  [367, 361, 95, 273, 251, 76, 288, 32, 192, 96, 8, 9, 3, 0],
  [187, 322, 337, 81, 37, 199, 192, 11, 5, 6],
  [326, 345, 80, 240, 55, 49, 10, 4],
  [354, 233, 298, 76, 59, 54, 10, 8, 5, 7],
  [279, 274, 266, 312, 76, 72, 201, 99, 10, 8, 5, 9, 7, 4, 3, 0],
  [345, 84, 78, 202, 103, 192, 96, 8, 7, 3],
  [281, 360, 176, 214, 192, 96, 8, 7],
  [285, 279, 344, 248, 242, 59, 55, 49, 10, 7, 2, 0],
  [285, 277, 317, 133, 247, 37, 199, 11, 8, 7, 1, 0],
  [367, 279, 346, 266, 264, 248, 291, 56, 193, 10, 8, 5, 9, 4, 6, 0],
  [331, 360, 317, 300, 202, 53, 192, 10, 8, 5, 9, 2, 1, 0],
  [283, 324, 315, 61, 54, 10, 8, 7, 2, 1],
  [187, 346, 319, 131, 241, 202, 58, 192, 96, 8, 9, 0],
  [354, 92, 138, 76, 288, 202, 194, 192, 7, 2],
  [455, 457, 418, 135, 130, 72, 57, 49, 5, 0],
  [515, 463, 181, 224, 156, 78, 298, 288, 10, 8, 7, 2, 1, 0]]

private def chk82 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 577 593 wit82).isSome = true) := ⟨by decide +kernel⟩

private lemma main82 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 577 593 2 :=
  run_sound chk82.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit83 : List (List ℕ) :=
  [[367, 282, 272, 336, 298, 214, 202, 33, 192, 11, 2, 1],
  [367, 279, 93, 135, 292, 60, 48, 8, 2, 0],
  [331, 180, 315, 298, 81, 288, 203, 55, 192, 24, 4, 3],
  [364, 239, 85, 298, 219, 57, 193, 11, 2, 1],
  [280, 180, 338, 47, 76, 202, 106, 25, 8, 0],
  [362, 360, 276, 94, 298, 81, 75, 101, 192, 10, 8, 5, 9, 7, 4, 3],
  [360, 348, 306, 79, 23, 49, 10, 1],
  [331, 323, 303, 81, 241, 202, 194, 10, 8, 5, 9, 2, 1, 0],
  [364, 346, 343, 336, 83, 249, 241, 202, 106, 192, 9, 3],
  [362, 360, 275, 321, 251, 67, 34, 193, 2, 1],
  [366, 275, 229, 124, 202, 50, 11, 4, 1, 0],
  [282, 311, 168, 241, 202, 106, 194, 192, 10, 8, 5, 9, 7, 6],
  [280, 360, 348, 238, 135, 79, 288, 200, 195, 5],
  [350, 164, 298, 244, 58, 193, 3, 0],
  [282, 275, 91, 247, 72, 101, 2, 3],
  [279, 275, 307, 82, 219, 193, 7, 1],
  [279, 95, 304, 45, 72, 56, 54, 24, 7, 2],
  [360, 344, 342, 83, 247, 37, 56, 11, 9, 6],
  [287, 528, 490, 93, 300, 291, 57, 11, 10, 9, 1, 0],
  [383, 460, 490, 436, 394, 342, 23, 288, 10, 8, 5, 7, 2, 0]]

private def chk83 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 33839887095 67459392000 593 0 wit83).isSome = true) := ⟨by decide +kernel⟩

private lemma main83 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 1)] 593 0 2 :=
  run_sound chk83.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit84 : List (List ℕ) :=
  []

private def chk84 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 16886103660405 33662371526784 501 521 wit84).isSome = true) := ⟨by decide +kernel⟩

private lemma main84 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 501 521 2 :=
  run_sound chk84.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit85 : List (List ℕ) :=
  []

private def chk85 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 16886103660405 33662371526784 521 541 wit85).isSome = true) := ⟨by decide +kernel⟩

private lemma main85 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 521 541 2 :=
  run_sound chk85.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit86 : List (List ℕ) :=
  [[383, 530, 467, 208, 437, 36, 52, 11, 10, 6, 1, 0]]

private def chk86 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 16886103660405 33662371526784 541 569 wit86).isSome = true) := ⟨by decide +kernel⟩

private lemma main86 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 541 569 2 :=
  run_sound chk86.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit87 : List (List ℕ) :=
  [[552, 536, 258, 184, 203, 75, 154, 51, 2, 3],
  [540, 135, 392, 480, 180, 319, 300, 147, 10, 8, 5, 9, 4, 0],
  [420, 415, 528, 392, 203, 336, 296, 145]]

private def chk87 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 16886103660405 33662371526784 569 0 wit87).isSome = true) := ⟨by decide +kernel⟩

private lemma main87 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (499, 2)] 569 0 2 :=
  run_sound chk87.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit88 : List (List ℕ) :=
  []

private def chk88 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 499 499 wit88).isSome = true) := ⟨by decide +kernel⟩

private lemma main88 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 499 499 3 :=
  run_sound chk88.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit89 : List (List ℕ) :=
  []

private def chk89 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 501 503 wit89).isSome = true) := ⟨by decide +kernel⟩

private lemma main89 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 501 503 3 :=
  run_sound chk89.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit90 : List (List ℕ) :=
  [[370, 368, 366, 164, 155, 202, 106, 28, 10, 8, 5, 9, 3, 0],
  [370, 368, 351, 343, 339, 296, 38, 202, 106, 31, 192, 8, 7, 3],
  [370, 365, 279, 339, 298, 43, 193, 10, 5, 4],
  [370, 329, 360, 348, 346, 262, 298, 296, 289, 57, 2, 0],
  [370, 333, 360, 348, 137, 70, 202, 104, 97, 10, 2, 3],
  [370, 367, 182, 322, 90, 223, 36, 194, 10, 8, 2, 1],
  [370, 367, 360, 348, 142, 298, 296, 122, 202, 106, 199, 10, 5, 0],
  [370, 367, 346, 344, 138, 298, 153, 202, 104, 192, 96, 10, 8, 5, 9, 2],
  [370, 364, 360, 269, 47, 222, 197, 27, 10, 5, 1, 0],
  [370, 182, 346, 322, 136, 298, 128, 288, 202, 98, 10, 8, 5, 4, 6, 0],
  [370, 181, 238, 157, 66, 199, 192, 96, 10, 5, 4, 0],
  [334, 282, 141, 298, 226, 78, 103, 25, 8, 7, 3, 0],
  [334, 327, 238, 339, 298, 128, 200, 99, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [334, 174, 47, 291, 197, 192, 11, 5, 4, 3],
  [190, 184, 360, 346, 341, 312, 297, 107, 2, 3],
  [190, 362, 360, 343, 336, 227, 288, 36, 192, 10, 8, 5, 9, 7, 3, 0],
  [190, 326, 179, 172, 227, 223, 144, 105, 10, 8, 5, 9, 7, 4, 6, 0],
  [190, 360, 346, 320, 171, 47, 43, 203, 102, 96, 8, 3],
  [368, 366, 180, 178, 230, 296, 147, 202, 103, 193, 10, 8, 5, 6, 1, 0],
  [368, 182, 235, 168, 81, 106, 194, 192, 11, 2, 1, 0],
  [368, 183, 344, 229, 154, 288, 202, 200, 98, 10, 9, 6],
  [356, 346, 178, 171, 248, 202, 100, 97, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [332, 180, 341, 169, 288, 202, 22, 8, 1, 0],
  [284, 142, 336, 168, 41, 202, 96, 10, 7, 0],
  [365, 183, 324, 319, 131, 124, 201, 97, 11, 8, 2, 1],
  [365, 360, 180, 178, 168, 296, 202, 53, 10, 8, 5, 2, 6, 0],
  [188, 179, 317, 298, 130, 105, 99, 10, 8, 7, 1, 0],
  [369, 361, 178, 229, 245, 202, 106, 103, 11, 10, 9, 1],
  [333, 176, 336, 129, 202, 105, 193, 4, 6, 0],
  [189, 327, 178, 170, 212, 120, 19, 4, 6, 0],
  [367, 347, 344, 168, 154, 124, 31, 12, 6, 0],
  [364, 181, 179, 340, 169, 80, 202, 106, 96, 5, 1, 0],
  [328, 346, 142, 336, 298, 151, 202, 196, 99, 10, 7, 0],
  [184, 360, 179, 341, 258, 225, 288, 97, 8, 2],
  [326, 179, 341, 134, 298, 293, 289, 196, 26, 10, 4, 1],
  [327, 235, 228, 121, 34, 102, 10, 5, 2, 3],
  [360, 179, 178, 135, 129, 105, 97, 10, 7, 2],
  [369, 420, 177, 298, 293, 107, 197, 16, 6, 0],
  [515, 427, 491, 418, 480, 203, 389, 384, 107, 26, 10, 8, 5, 9, 7, 6]]

private def chk90 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 505 521 wit90).isSome = true) := ⟨by decide +kernel⟩

private lemma main90 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 505 521 2 :=
  run_sound chk90.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit91 : List (List ℕ) :=
  [[370, 365, 362, 347, 238, 337, 228, 295, 219, 200, 199, 18, 7, 3],
  [370, 369, 360, 346, 238, 337, 46, 289, 202, 197, 26, 8],
  [370, 189, 360, 175, 213, 202, 53, 10, 8, 7, 1, 0],
  [370, 367, 170, 152, 288, 240, 197, 195, 10, 8, 5, 4],
  [370, 364, 346, 322, 91, 298, 43, 22, 11, 5],
  [370, 362, 360, 139, 47, 218, 26, 5, 6, 0],
  [370, 326, 298, 250, 220, 202, 53, 192, 5, 3],
  [370, 349, 313, 129, 288, 104, 192, 10, 8, 0],
  [334, 361, 142, 87, 224, 288, 203, 29, 192, 5, 2, 3],
  [286, 360, 143, 315, 130, 66, 25, 8],
  [190, 326, 346, 322, 318, 221, 217, 105, 193, 5, 3, 0],
  [190, 366, 346, 320, 336, 132, 40, 120, 98, 10, 8, 5, 9, 6],
  [190, 361, 346, 94, 228, 218, 202, 200, 194, 192, 8, 7, 2, 0],
  [368, 364, 346, 322, 306, 209, 35, 25, 8, 7, 6, 0],
  [368, 184, 360, 178, 336, 130, 219, 101, 25, 7, 2, 0],
  [368, 362, 360, 180, 236, 253, 220, 202, 106, 194, 11, 10, 3, 0],
  [368, 360, 324, 175, 298, 154, 210, 103, 11, 2],
  [332, 271, 121, 104, 98, 192, 11, 9, 6, 0],
  [284, 323, 132, 129, 103, 10, 8, 5, 9, 7, 2, 1],
  [365, 326, 346, 176, 134, 154, 219, 202, 200, 99, 11, 10, 4, 1],
  [365, 279, 271, 226, 289, 200, 30, 10, 6, 0],
  [365, 346, 238, 339, 298, 296, 288, 144, 100, 192, 96, 6, 1, 0],
  [188, 142, 253, 151, 120, 97, 10, 8, 5, 9, 3, 0],
  [369, 360, 346, 271, 226, 288, 202, 106, 103, 193, 10, 8, 4, 0],
  [333, 360, 323, 342, 298, 148, 288, 107, 31, 10, 8, 5, 9, 7, 1, 0],
  [189, 282, 94, 336, 39, 31, 8, 4, 6, 0],
  [189, 360, 347, 318, 298, 130, 147, 202, 106, 21, 7, 2, 1, 0],
  [283, 179, 136, 227, 124, 107, 104, 194, 8, 7, 2, 1],
  [328, 323, 255, 292, 144, 197, 96, 0],
  [326, 179, 171, 293, 111, 194, 11, 8, 7, 1],
  [183, 360, 140, 169, 298, 130, 73, 103, 102, 11, 5, 2],
  [348, 312, 41, 106, 100, 10, 5, 1]]

private def chk91 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 521 523 wit91).isSome = true) := ⟨by decide +kernel⟩

private lemma main91 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 521 523 2 :=
  run_sound chk91.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit92 : List (List ℕ) :=
  [[370, 333, 360, 348, 322, 318, 296, 126, 54, 9, 2, 1],
  [370, 367, 366, 346, 142, 313, 154, 202, 194, 192, 10, 2, 1, 0],
  [370, 283, 346, 344, 266, 118, 203, 192, 96, 1],
  [370, 280, 176, 85, 149, 121, 199, 102, 8, 7, 6, 0],
  [370, 182, 275, 174, 288, 240, 103, 192, 8, 1],
  [370, 186, 346, 322, 139, 336, 40, 202, 201, 11, 8, 9, 1, 0],
  [370, 180, 259, 298, 292, 202, 199, 18, 9, 2],
  [334, 360, 319, 132, 290, 202, 20, 10, 8, 1],
  [190, 362, 360, 323, 88, 298, 154, 288, 202, 106, 21, 7, 4, 0],
  [190, 330, 344, 266, 296, 288, 36, 103, 11, 7, 1, 0],
  [190, 363, 346, 298, 152, 202, 53, 11, 5, 0],
  [190, 360, 346, 232, 46, 217, 106, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [368, 280, 341, 155, 147, 202, 196, 8, 7, 3],
  [368, 362, 360, 346, 232, 298, 130, 150, 100, 11, 7, 3],
  [368, 326, 143, 314, 118, 59, 98, 11, 5, 4],
  [356, 323, 253, 288, 203, 11, 8, 9, 3, 0],
  [284, 260, 299, 121, 32, 97, 10, 8, 5, 9, 7, 4, 1, 0],
  [188, 362, 345, 132, 81, 106, 103, 192, 96, 10, 3, 0],
  [365, 330, 271, 125, 202, 200, 99, 10, 4, 3],
  [365, 181, 322, 315, 46, 145, 34, 99, 10, 8, 7, 6, 1, 0],
  [329, 360, 348, 137, 298, 296, 107, 200, 192, 96, 10, 2, 6, 0],
  [329, 180, 136, 298, 41, 61, 98, 192, 10, 8],
  [333, 181, 169, 298, 152, 38, 106, 199, 192, 11, 8, 2],
  [285, 180, 89, 131, 148, 288, 107, 104, 102, 10, 9, 1],
  [189, 183, 180, 178, 298, 152, 42, 8, 1, 0],
  [367, 360, 276, 163, 225, 203, 99, 96, 2, 3],
  [364, 360, 324, 171, 154, 148, 288, 22, 5, 0],
  [184, 181, 179, 341, 339, 154, 292, 240, 50, 10, 8, 2],
  [330, 178, 169, 154, 290, 202, 103, 96, 10, 8, 3, 0],
  [181, 322, 230, 154, 145, 107, 201, 54, 2, 3]]

private def chk92 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 523 541 wit92).isSome = true) := ⟨by decide +kernel⟩

private lemma main92 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 523 541 2 :=
  run_sound chk92.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit93 : List (List ℕ) :=
  [[370, 362, 324, 271, 336, 221, 288, 203, 200, 52, 10, 4, 6, 0],
  [370, 346, 322, 157, 246, 202, 106, 194, 25, 9, 3, 0],
  [334, 361, 323, 316, 299, 289, 33, 11, 10, 9],
  [286, 351, 343, 336, 312, 151, 202, 33, 192, 10, 8, 5, 9, 7, 4, 6],
  [286, 361, 274, 265, 40, 202, 106, 26, 10, 8, 9, 6],
  [190, 361, 143, 44, 288, 202, 200, 196, 10, 6, 1, 0],
  [368, 364, 180, 319, 132, 223, 199, 192, 11, 10, 9, 3],
  [368, 362, 360, 180, 93, 312, 45, 288, 200, 194, 192, 10, 7, 2],
  [368, 186, 239, 90, 223, 216, 27, 10, 4, 1],
  [368, 279, 177, 47, 242, 203, 100, 192, 6, 0],
  [356, 346, 320, 255, 117, 50, 10, 8, 5, 9, 4, 0],
  [332, 320, 231, 81, 59, 49, 8, 3],
  [284, 360, 272, 265, 82, 289, 106, 27, 10, 4],
  [188, 282, 346, 238, 298, 248, 75, 106, 194, 192, 5, 2, 1, 0],
  [329, 361, 344, 241, 11, 8],
  [369, 181, 93, 336, 131, 150, 20, 11, 7, 2, 1, 0],
  [369, 180, 257, 47, 79, 202, 106, 103, 97, 10, 8, 7, 6, 0],
  [333, 324, 266, 298, 154, 210, 98, 192, 10, 9, 1, 0],
  [189, 183, 323, 91, 82, 145, 17, 10, 8, 5, 9, 3],
  [189, 346, 94, 157, 242, 202, 106, 102, 10, 7, 2, 0],
  [367, 181, 95, 338, 144, 102, 10, 7, 2, 1],
  [364, 180, 267, 293, 288, 120, 99, 10, 8, 9, 1, 0],
  [280, 346, 344, 337, 296, 37, 98, 2],
  [362, 346, 178, 337, 295, 202, 104, 193, 10, 8, 9, 0],
  [279, 310, 336, 46, 106, 103, 10, 8, 5, 9, 7, 0]]

private def chk93 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 541 547 wit93).isSome = true) := ⟨by decide +kernel⟩

private lemma main93 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 541 547 2 :=
  run_sound chk93.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit94 : List (List ℕ) :=
  [[334, 361, 346, 341, 229, 296, 219, 200, 193, 11, 8, 2, 1, 0],
  [286, 363, 143, 265, 296, 288, 36, 196, 10, 8, 2, 3],
  [286, 269, 85, 148, 202, 197, 193, 10, 5, 4],
  [190, 360, 348, 139, 225, 202, 32, 192, 10, 9, 2, 1],
  [368, 283, 180, 134, 296, 147, 25, 2],
  [368, 362, 324, 139, 149, 288, 107, 28, 48, 7, 3, 0],
  [368, 351, 318, 47, 76, 200, 194, 192, 5, 6, 1, 0],
  [368, 93, 336, 298, 223, 107, 26, 10, 8, 9, 6, 0],
  [332, 361, 347, 232, 132, 288, 120, 199, 25, 8, 6, 0],
  [284, 361, 275, 291, 106, 194, 11, 8, 9, 3],
  [188, 327, 340, 84, 127, 202, 197, 48, 4, 1],
  [188, 360, 276, 270, 298, 129, 72, 31, 192, 10, 4, 1],
  [188, 143, 136, 83, 123, 199, 49, 6, 1, 0],
  [281, 263, 229, 130, 288, 36, 21, 8, 4, 1],
  [285, 360, 180, 236, 87, 152, 39, 55, 11, 4],
  [285, 95, 174, 298, 247, 240, 53, 10, 8, 5, 9, 7, 3, 0],
  [189, 181, 177, 336, 227, 38, 202, 106, 199, 192, 48, 7, 2, 0],
  [367, 360, 348, 268, 121, 104, 25, 4, 6, 0],
  [283, 360, 346, 343, 336, 298, 296, 288, 56, 97, 5, 2, 1, 0],
  [364, 277, 236, 265, 117, 202, 98, 12],
  [362, 180, 320, 313, 212, 107, 105, 192, 5, 6],
  [366, 346, 343, 298, 77, 240, 97, 8, 7, 1],
  [183, 94, 336, 298, 224, 42, 104, 98, 10, 7, 2, 1]]

private def chk94 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 547 557 wit94).isSome = true) := ⟨by decide +kernel⟩

private lemma main94 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 547 557 2 :=
  run_sound chk94.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit95 : List (List ℕ) :=
  [[368, 367, 95, 268, 336, 221, 59, 51, 10, 4],
  [368, 364, 360, 237, 336, 47, 292, 58, 193, 10, 7, 6, 1, 0],
  [368, 328, 239, 267, 298, 296, 222, 11, 10, 3],
  [368, 350, 176, 298, 296, 210, 53, 192, 10, 8, 5, 9, 7, 0],
  [368, 346, 310, 251, 66, 51, 10, 5, 4, 0],
  [332, 347, 338, 45, 288, 200, 11, 8, 3, 0],
  [284, 360, 346, 142, 87, 298, 152, 288, 202, 106, 50, 7, 3, 0],
  [188, 361, 275, 340, 168, 246, 202, 196, 96, 2],
  [365, 360, 348, 142, 171, 224, 289, 103, 192, 10, 7, 2],
  [329, 360, 346, 138, 124, 202, 52, 192, 2, 0],
  [281, 360, 348, 238, 87, 153, 58, 54, 7, 6, 1, 0],
  [281, 323, 88, 264, 122, 53, 192, 48, 9, 1],
  [285, 342, 241, 202, 103, 10, 8, 5, 9, 7, 2, 3],
  [367, 180, 140, 336, 132, 288, 32, 192, 11, 7, 2, 0],
  [331, 360, 142, 90, 250, 242, 120, 57, 12, 0],
  [283, 346, 234, 154, 240, 56, 51, 10, 8, 5, 7, 3],
  [280, 360, 269, 336, 251, 218, 202, 201, 193, 9],
  [362, 143, 266, 251, 123, 103, 10, 5, 2, 0],
  [278, 347, 298, 245, 34, 193, 5, 2],
  [346, 345, 132, 294, 35, 52, 10, 7],
  [368, 362, 360, 143, 229, 242, 240, 194, 192, 10, 5, 3],
  [368, 326, 95, 268, 296, 74, 202, 200, 7, 1],
  [368, 361, 346, 322, 270, 202, 56, 192, 8, 2, 1, 0],
  [332, 344, 267, 298, 152, 240, 197, 10, 8, 5, 4, 0],
  [284, 360, 346, 233, 251, 72, 55, 192, 96, 8],
  [365, 349, 172, 298, 76, 216, 30, 10, 5, 4],
  [365, 360, 346, 94, 135, 154, 123, 199, 8, 7, 2, 0],
  [329, 346, 344, 85, 218, 58, 192, 10, 8, 7, 6, 0],
  [281, 269, 336, 47, 242, 36, 21, 8, 4, 1],
  [185, 346, 266, 223, 199, 192, 24, 7, 6, 0],
  [333, 346, 319, 298, 45, 288, 29, 48, 7, 3],
  [367, 181, 346, 314, 298, 82, 202, 32, 192, 11, 5, 3],
  [187, 360, 166, 71, 31, 8, 7, 6, 1, 0],
  [352, 141, 227, 127, 107, 17, 4, 3],
  [184, 360, 346, 142, 231, 298, 249, 201, 27, 10, 8, 1],
  [278, 275, 160, 41, 59, 199, 192, 10, 8, 7, 1, 0],
  [183, 95, 88, 298, 245, 75, 197, 96, 2, 1],
  [277, 272, 231, 226, 222, 106, 192, 8, 7, 2, 1, 0]]

private def chk95 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 557 569 wit95).isSome = true) := ⟨by decide +kernel⟩

private lemma main95 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 557 569 2 :=
  run_sound chk95.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit96 : List (List ℕ) :=
  [[368, 361, 346, 321, 299, 40, 202, 106, 50, 11, 8, 0],
  [332, 361, 346, 93, 251, 74, 16, 5, 2, 3],
  [284, 360, 346, 274, 299, 146, 199, 192, 11, 2],
  [365, 277, 136, 298, 224, 108, 192, 10, 8, 7, 2, 1],
  [329, 360, 346, 305, 154, 120, 97, 5, 1, 0],
  [281, 279, 95, 339, 73, 54, 11, 7, 2, 0],
  [369, 360, 178, 336, 250, 208, 28, 24, 3, 0],
  [285, 361, 94, 336, 264, 290, 202, 28, 11, 5, 2, 1],
  [285, 345, 83, 216, 103, 8, 9, 2],
  [189, 276, 271, 298, 248, 126, 202, 50, 48, 5, 4, 3],
  [283, 348, 336, 299, 247, 288, 29, 96, 9, 2],
  [184, 343, 336, 46, 100, 11, 10, 7, 2, 0],
  [362, 95, 139, 251, 74, 202, 106, 100, 11, 10, 7, 2],
  [330, 322, 342, 298, 297, 202, 56, 99, 10, 8, 4, 1],
  [277, 317, 156, 78, 200, 102, 10, 5, 2, 0],
  [332, 360, 95, 93, 250, 219, 56, 192, 10, 8, 9, 1],
  [188, 360, 274, 87, 221, 58, 26, 8, 7, 2],
  [365, 323, 319, 84, 81, 288, 193, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [281, 279, 346, 178, 336, 215, 72, 33, 192, 24, 3, 0],
  [281, 325, 269, 298, 82, 110, 32, 192, 96, 0],
  [185, 322, 265, 154, 42, 31, 10, 7, 6, 0],
  [285, 360, 95, 319, 298, 45, 72, 57, 193, 11, 7, 1],
  [189, 143, 91, 168, 38, 57, 11, 5, 3, 0],
  [367, 279, 317, 336, 298, 226, 36, 103, 24, 2],
  [187, 276, 321, 298, 296, 66, 57, 11, 5, 2, 1, 0],
  [362, 141, 250, 78, 202, 106, 103, 192, 10, 8, 5, 2, 1, 0],
  [278, 346, 142, 336, 298, 38, 17, 4, 1, 0],
  [327, 346, 343, 336, 298, 212, 203, 194, 192, 10, 8, 5, 4, 3],
  [180, 316, 215, 59, 199, 97, 10, 5, 4, 0]]

private def chk96 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 569 577 wit96).isSome = true) := ⟨by decide +kernel⟩

private lemma main96 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 569 577 2 :=
  run_sound chk96.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit97 : List (List ℕ) :=
  [[365, 346, 94, 338, 77, 203, 197, 193, 11, 8, 2, 1],
  [281, 279, 95, 266, 298, 82, 222, 202, 32, 10, 8, 9, 1, 0],
  [369, 143, 255, 218, 197, 97, 5, 6],
  [333, 360, 276, 336, 71, 288, 203, 199, 10, 8, 5, 0],
  [285, 360, 94, 171, 297, 240, 199, 13, 1, 0],
  [367, 361, 95, 136, 251, 127, 72, 33, 8, 7, 1, 0],
  [367, 346, 94, 87, 297, 240, 51, 11, 9, 2],
  [331, 275, 165, 298, 80, 241, 199, 51, 11, 7],
  [362, 360, 324, 136, 132, 117, 202, 52, 192, 8, 7, 2, 1, 0],
  [183, 238, 159, 246, 58, 48, 8, 2],
  [181, 322, 85, 202, 29, 192, 10, 8, 5, 9, 7, 4, 3, 0],
  [538, 511, 276, 487, 264, 294, 199, 193, 10, 8, 5, 9, 7, 4, 6, 0],
  [383, 495, 172, 82, 195, 296, 97, 8, 7, 3],
  [285, 279, 346, 274, 303, 292, 72, 56, 192, 96, 10, 2, 6, 0],
  [367, 282, 95, 314, 155, 145, 199, 10, 8, 5, 4, 3],
  [367, 279, 346, 238, 336, 47, 291, 193, 10, 5],
  [331, 360, 346, 269, 251, 249, 73, 202, 200, 18, 4, 0],
  [187, 269, 85, 249, 75, 59, 57, 27, 5, 6],
  [280, 360, 268, 83, 81, 73, 202, 196, 8, 2],
  [184, 272, 90, 47, 242, 202, 34, 193, 11, 10, 4, 0],
  [277, 232, 74, 106, 198, 8, 2, 3]]

private def chk97 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 577 593 wit97).isSome = true) := ⟨by decide +kernel⟩

private lemma main97 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 577 593 2 :=
  run_sound chk97.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit98 : List (List ℕ) :=
  [[367, 324, 158, 247, 37, 192, 8, 1],
  [331, 360, 161, 76, 216, 52, 192, 8, 7, 6],
  [364, 275, 338, 83, 243, 106, 11, 8, 7, 6, 1, 0],
  [362, 360, 276, 236, 47, 290, 59, 53, 11, 8, 7, 3],
  [366, 276, 139, 226, 37, 52, 12, 3],
  [282, 276, 321, 264, 202, 199, 192, 10, 5, 0],
  [364, 95, 314, 84, 218, 202, 200, 30, 7, 6, 1, 0],
  [362, 360, 323, 91, 298, 248, 240, 55, 192, 5, 2, 0],
  [282, 275, 273, 313, 70, 200, 8, 3],
  [325, 238, 155, 207, 55, 49, 9, 3],
  [360, 95, 251, 79, 203, 33, 192, 11, 10, 7, 6, 0],
  [362, 319, 83, 67, 33, 10, 8, 5, 9, 1],
  [279, 275, 135, 249, 219, 194, 48, 8, 4, 3],
  [360, 346, 345, 298, 128, 202, 52, 192, 48, 8, 2, 0],
  [467, 362, 273, 265, 47, 220, 202, 56, 99, 3],
  [467, 465, 528, 440, 433, 70, 35, 51, 10, 8, 5, 9, 7, 2, 6, 0],
  [538, 536, 507, 417, 82, 246, 202, 34, 195, 10, 7, 1],
  [538, 430, 456, 487, 311, 72, 52, 10, 8, 0]]

private def chk98 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 34111148715 67999067136 593 0 wit98).isSome = true) := ⟨by decide +kernel⟩

private lemma main98 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 1)] 593 0 2 :=
  run_sound chk98.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit99 : List (List ℕ) :=
  [[539, 232, 187, 180, 192, 11, 2, 1],
  [267, 358, 84, 76, 53, 144, 10, 8, 4, 3]]

private def chk99 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 2)] 17157907803645 34203665688192 505 541 wit99).isSome = true) := ⟨by decide +kernel⟩

private lemma main99 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 2)] 505 541 2 :=
  run_sound chk99.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit100 : List (List ℕ) :=
  []

private def chk100 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 2)] 17157907803645 34203665688192 541 569 wit100).isSome = true) := ⟨by decide +kernel⟩

private lemma main100 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 2)] 541 569 2 :=
  run_sound chk100.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit101 : List (List ℕ) :=
  [[276, 375, 250, 480, 442, 320, 298, 296, 25, 6, 1, 0],
  [516, 531, 466, 385, 344, 432, 17, 10, 8, 5, 2, 0],
  [539, 501, 490, 185, 46, 61, 290, 288, 144, 8, 4, 3]]

private def chk101 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 2)] 17157907803645 34203665688192 569 0 wit101).isSome = true) := ⟨by decide +kernel⟩

private lemma main101 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (503, 2)] 569 0 2 :=
  run_sound chk101.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit102 : List (List ℕ) :=
  []

private def chk102 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 503 503 wit102).isSome = true) := ⟨by decide +kernel⟩

private lemma main102 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 503 503 3 :=
  run_sound chk102.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit103 : List (List ℕ) :=
  []

private def chk103 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 505 509 wit103).isSome = true) := ⟨by decide +kernel⟩

private lemma main103 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 505 509 3 :=
  run_sound chk103.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit104 : List (List ℕ) :=
  [[370, 365, 361, 321, 336, 249, 200, 196, 192, 11, 8, 7, 2, 0],
  [370, 367, 326, 346, 322, 235, 299, 76, 201, 192, 96, 10, 8, 7, 4, 0],
  [370, 367, 325, 338, 336, 299, 40, 203, 199, 193, 9, 2],
  [370, 328, 323, 170, 152, 288, 240, 194, 11, 8, 2, 0],
  [370, 326, 143, 270, 295, 289, 203, 102, 10, 8, 5, 6, 1, 0],
  [370, 361, 346, 134, 224, 37, 101, 10, 3, 0],
  [370, 360, 346, 322, 338, 336, 299, 44, 37, 34, 192, 96, 10, 8, 5, 4],
  [334, 186, 346, 322, 343, 229, 38, 32, 11, 10, 4, 3],
  [190, 362, 360, 344, 234, 298, 295, 202, 51, 6, 1, 0],
  [190, 186, 179, 303, 124, 288, 100, 192, 5, 2, 1, 0],
  [190, 360, 276, 230, 298, 250, 63, 103, 8, 3],
  [190, 239, 339, 298, 296, 145, 33, 192, 10, 5, 2, 3],
  [368, 280, 165, 293, 216, 199, 192, 96, 10, 7, 2, 1],
  [368, 326, 143, 175, 312, 126, 202, 104, 18, 6, 1, 0],
  [368, 186, 346, 320, 337, 298, 111, 100, 7, 2],
  [368, 183, 346, 236, 231, 43, 107, 201, 10, 8, 7, 2],
  [332, 360, 341, 131, 223, 203, 198, 7, 3, 0],
  [188, 186, 323, 172, 130, 53, 24, 1],
  [188, 183, 180, 176, 162, 148, 104, 27, 4, 1],
  [365, 360, 180, 345, 336, 224, 73, 25, 8, 2, 1, 0],
  [329, 360, 324, 231, 224, 288, 202, 200, 30, 10, 8, 5, 4, 1],
  [369, 183, 320, 253, 120, 28, 8, 2, 1, 0],
  [369, 181, 274, 168, 152, 123, 34, 51, 9, 0],
  [189, 363, 179, 304, 295, 202, 104, 28, 96, 8, 9, 3],
  [189, 361, 164, 298, 154, 38, 35, 194, 192, 10, 7, 6, 1, 0],
  [367, 181, 94, 132, 223, 288, 198, 192, 10, 8, 2, 3],
  [364, 361, 346, 136, 168, 297, 288, 120, 103, 8, 3, 0],
  [184, 181, 143, 318, 298, 244, 29, 97, 10, 4, 1, 0],
  [366, 239, 319, 299, 115, 104, 103, 96, 7, 6, 1, 0],
  [360, 276, 230, 154, 148, 120, 17, 10, 8, 9, 1, 0]]

private def chk104 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 511 523 wit104).isSome = true) := ⟨by decide +kernel⟩

private lemma main104 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 511 523 2 :=
  run_sound chk104.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit105 : List (List ℕ) :=
  [[370, 367, 330, 344, 170, 212, 202, 31, 192, 8, 7, 6],
  [370, 367, 311, 130, 288, 202, 106, 196, 192, 12, 6, 0],
  [370, 362, 361, 317, 336, 132, 146, 202, 197, 51, 3, 0],
  [370, 330, 274, 336, 296, 126, 197, 27, 7, 1],
  [370, 360, 176, 152, 39, 34, 193, 96, 4, 0],
  [358, 347, 125, 288, 194, 25, 8, 7, 6, 0],
  [334, 361, 324, 259, 46, 291, 101, 193, 10, 8, 5, 9, 7, 4, 2, 6],
  [190, 278, 269, 125, 288, 216, 105, 11, 4, 0],
  [190, 361, 180, 173, 227, 121, 200, 194, 11, 10, 4, 0],
  [368, 187, 360, 346, 238, 318, 298, 200, 99, 10, 8, 5, 1, 0],
  [368, 364, 324, 237, 229, 242, 32, 11, 10, 9, 1, 0],
  [368, 362, 360, 348, 322, 135, 298, 129, 288, 203, 98, 24, 7, 0],
  [368, 330, 238, 336, 47, 39, 32, 10, 4, 0],
  [368, 361, 95, 135, 65, 202, 101, 192, 96, 10, 5, 6],
  [368, 360, 324, 340, 47, 126, 202, 17, 4, 3],
  [284, 167, 336, 228, 151, 36, 103, 193, 10, 2, 6, 0],
  [188, 361, 239, 336, 227, 127, 101, 102, 10, 7, 4, 0],
  [188, 181, 320, 171, 151, 204, 30, 10, 8, 4],
  [353, 346, 342, 128, 204, 51, 9, 6],
  [281, 180, 178, 174, 221, 145, 28, 11, 8, 9, 1, 0],
  [369, 360, 179, 136, 298, 293, 217, 100, 192, 10, 5, 0],
  [369, 178, 231, 41, 288, 203, 98, 11, 8, 7, 4, 0],
  [189, 361, 346, 142, 336, 155, 223, 288, 202, 106, 100, 97, 9, 2],
  [189, 324, 89, 298, 295, 200, 97, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [367, 340, 336, 224, 123, 202, 104, 198, 8, 6, 1, 0],
  [364, 360, 236, 138, 148, 202, 106, 103, 97, 24, 2, 3],
  [184, 346, 319, 130, 37, 34, 30, 5, 1, 0],
  [363, 179, 314, 298, 41, 121, 200, 192, 96, 10, 7, 6, 1, 0],
  [191, 369, 183, 260, 394, 114, 30, 10, 8, 2],
  [539, 274, 254, 398, 200, 302, 7, 2]]

private def chk105 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 523 541 wit105).isSome = true) := ⟨by decide +kernel⟩

private lemma main105 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 523 541 2 :=
  run_sound chk105.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit106 : List (List ℕ) :=
  [[370, 361, 344, 160, 224, 61, 194, 192, 96, 8, 2, 0],
  [334, 361, 239, 314, 298, 218, 202, 200, 192, 96, 10, 5, 3, 0],
  [286, 361, 323, 336, 298, 46, 202, 104, 10, 8, 5, 9],
  [190, 277, 163, 247, 204, 192, 24, 4, 1, 0],
  [190, 360, 236, 149, 288, 240, 197, 51, 8, 2, 1, 0],
  [368, 187, 180, 338, 245, 31, 192, 10, 8, 5, 9, 7, 4, 0],
  [368, 362, 139, 168, 148, 60, 99, 10, 2, 3],
  [368, 183, 344, 270, 298, 218, 199, 192, 96, 10, 4, 1],
  [332, 363, 233, 336, 224, 202, 103, 10, 8, 6],
  [332, 361, 95, 338, 298, 128, 288, 202, 103, 192, 9, 3],
  [284, 360, 348, 269, 84, 220, 200, 52, 11, 7, 6, 0],
  [188, 361, 347, 232, 227, 79, 202, 199, 8, 4],
  [188, 324, 235, 292, 200, 194, 10, 8, 5, 7, 2, 0],
  [365, 360, 143, 340, 298, 45, 288, 202, 56, 192, 11, 8, 9, 3],
  [369, 277, 232, 336, 67, 200, 100, 3],
  [285, 275, 87, 130, 241, 101, 27, 8, 4, 3],
  [189, 183, 346, 176, 253, 126, 202, 106, 19, 8, 7, 6, 1, 0],
  [189, 360, 346, 177, 47, 79, 107, 103, 192, 10, 6, 0],
  [367, 360, 176, 336, 47, 147, 202, 104, 98, 192, 3, 0],
  [283, 178, 264, 211, 106, 194, 192, 10, 8, 5, 9, 7, 4, 1],
  [364, 360, 180, 232, 228, 149, 14, 5, 6, 0],
  [350, 266, 130, 74, 57, 11, 8, 6, 1, 0],
  [330, 230, 154, 73, 32, 7, 2, 0],
  [277, 235, 298, 209, 58, 192, 11, 5, 1, 0]]

private def chk106 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 541 547 wit106).isSome = true) := ⟨by decide +kernel⟩

private lemma main106 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 541 547 2 :=
  run_sound chk106.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit107 : List (List ℕ) :=
  [[286, 279, 237, 250, 246, 32, 192, 96, 10, 8, 7, 3],
  [190, 360, 346, 306, 292, 58, 30, 10, 8, 2, 1, 0],
  [368, 283, 360, 269, 336, 47, 244, 200, 27, 10, 8, 9],
  [368, 187, 319, 336, 298, 248, 203, 201, 48, 1],
  [368, 362, 325, 149, 56, 193, 11, 9, 1, 0],
  [368, 361, 94, 336, 312, 221, 203, 52, 1, 0],
  [332, 183, 322, 336, 264, 247, 200, 100, 96, 9, 6, 0],
  [284, 361, 142, 336, 168, 127, 29, 192, 24, 2],
  [284, 360, 179, 256, 70, 203, 100, 11, 10, 3],
  [188, 360, 348, 319, 228, 76, 197, 10, 8, 9, 1, 0],
  [365, 274, 231, 130, 123, 202, 32, 27, 9, 2],
  [329, 360, 346, 94, 231, 298, 128, 37, 16, 5],
  [281, 277, 142, 135, 298, 221, 202, 104, 30, 10, 8, 5, 9, 7],
  [333, 301, 243, 103, 10, 7, 3, 0],
  [367, 361, 239, 318, 126, 202, 100, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [367, 360, 348, 94, 336, 227, 127, 288, 104, 193, 11, 0],
  [331, 360, 346, 317, 87, 154, 78, 202, 105, 192, 96, 4],
  [364, 360, 322, 342, 40, 34, 99, 10, 8, 5, 4, 0],
  [184, 360, 347, 315, 130, 38, 98, 192, 10, 8, 5, 9, 7, 6],
  [184, 346, 178, 227, 69, 56, 8, 7, 1, 0],
  [361, 172, 227, 208, 101, 192, 96, 0],
  [179, 134, 297, 144, 100, 192, 96, 10, 2, 1]]

private def chk107 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 547 557 wit107).isSome = true) := ⟨by decide +kernel⟩

private lemma main107 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 547 557 2 :=
  run_sound chk107.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit108 : List (List ℕ) :=
  [[368, 328, 360, 176, 224, 289, 202, 200, 196, 11, 5, 3],
  [368, 362, 346, 319, 294, 200, 192, 9, 1, 0],
  [368, 278, 340, 76, 202, 106, 101, 10, 8, 7, 3, 0],
  [368, 360, 348, 322, 337, 75, 202, 193, 48, 9, 6, 0],
  [284, 279, 346, 320, 267, 248, 42, 202, 53, 48, 9, 0],
  [188, 277, 178, 336, 298, 226, 107, 31, 11, 8, 4, 0],
  [365, 360, 347, 273, 336, 84, 124, 203, 101, 25, 8, 7, 3, 0],
  [365, 320, 313, 80, 202, 57, 192, 10, 5, 0],
  [281, 361, 272, 336, 47, 151, 202, 53, 24, 4],
  [369, 347, 90, 128, 240, 49, 7, 6],
  [333, 324, 86, 247, 35, 99, 8, 7, 6, 0],
  [285, 360, 348, 94, 336, 251, 295, 35, 28, 11, 7, 1],
  [367, 360, 274, 298, 118, 36, 199, 51, 4, 3],
  [364, 88, 224, 217, 53, 192, 96, 8, 7, 6, 1, 0],
  [328, 268, 242, 103, 10, 4],
  [184, 344, 132, 247, 36, 55, 10, 8, 3, 0],
  [182, 346, 320, 336, 299, 78, 202, 58, 26, 8, 7, 1],
  [277, 238, 90, 124, 204, 51, 10, 5, 2, 3],
  [360, 346, 236, 85, 123, 58, 10, 8, 5, 9, 7, 4],
  [368, 361, 347, 319, 312, 69, 202, 201, 192, 10, 8, 7, 6, 0],
  [368, 360, 324, 268, 250, 219, 202, 200, 193, 11, 5, 6],
  [332, 277, 344, 299, 247, 288, 202, 58, 11, 5, 2, 0],
  [188, 360, 311, 312, 79, 288, 102, 8, 7, 2],
  [365, 360, 317, 336, 47, 115, 53, 10, 5, 2],
  [329, 95, 313, 248, 42, 28, 8, 4, 6, 0],
  [281, 325, 314, 151, 55, 192, 8, 4, 6, 0],
  [357, 346, 271, 116, 202, 197, 10, 8, 5, 2, 6, 0],
  [285, 360, 143, 86, 293, 288, 144, 52, 10, 8, 5, 9, 7, 0],
  [189, 324, 134, 81, 288, 198, 96, 6, 1, 0],
  [367, 327, 136, 298, 82, 107, 28, 96, 9, 0],
  [187, 360, 346, 233, 336, 46, 107, 199, 11, 2],
  [362, 143, 91, 298, 151, 202, 200, 102, 8, 7, 4, 0],
  [278, 347, 136, 68, 202, 58, 193, 1],
  [363, 346, 141, 336, 215, 241, 202, 194, 10, 8, 5, 0],
  [360, 166, 69, 106, 100, 96, 9, 3]]

private def chk108 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 557 569 wit108).isSome = true) := ⟨by decide +kernel⟩

private lemma main108 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 557 569 2 :=
  run_sound chk108.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit109 : List (List ℕ) :=
  [[332, 277, 234, 298, 250, 62, 11, 8, 9, 2],
  [284, 361, 238, 234, 297, 202, 200, 55, 192, 10, 7, 2],
  [365, 323, 271, 336, 131, 288, 59, 194, 49, 2],
  [281, 279, 94, 87, 298, 293, 288, 203, 199, 195, 2, 0],
  [369, 347, 305, 298, 129, 72, 27, 10, 8, 2],
  [333, 277, 88, 155, 36, 31, 11, 8, 1, 0],
  [285, 360, 172, 298, 223, 202, 201, 49, 8, 6],
  [367, 361, 347, 139, 298, 246, 105, 2],
  [367, 323, 88, 298, 152, 55, 10, 9, 1, 0],
  [331, 360, 164, 298, 153, 288, 101, 192, 96, 10, 8, 4],
  [184, 346, 91, 131, 112, 57, 49, 5, 4, 3],
  [183, 143, 251, 63, 98, 48],
  [277, 310, 83, 126, 56, 193, 7, 3],
  [431, 463, 491, 412, 394, 128, 240, 199, 49, 8, 9, 2],
  [276, 379, 241, 201, 298, 106, 288, 96, 7, 6],
  [284, 360, 275, 338, 251, 223, 202, 106, 31, 10, 8, 9],
  [329, 361, 272, 87, 250, 42, 34, 192, 96, 10, 8, 4, 1, 0],
  [281, 277, 308, 250, 291, 58, 30, 10, 8, 7, 3, 0],
  [333, 360, 348, 346, 273, 133, 212, 59, 194, 192, 8, 0],
  [333, 323, 93, 155, 242, 202, 106, 105, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [189, 360, 254, 222, 194, 192, 11, 10, 1, 0],
  [367, 360, 324, 342, 298, 148, 32, 192, 96, 10, 8, 2],
  [331, 276, 268, 155, 40, 202, 30, 10, 8, 7, 2, 1],
  [283, 360, 346, 142, 336, 298, 214, 35, 103, 11, 10, 9, 1, 0],
  [362, 95, 232, 76, 240, 56, 192, 96, 5, 3],
  [181, 236, 78, 202, 58, 14, 5, 3],
  [276, 319, 264, 290, 101, 97, 8, 7, 2, 1],
  [281, 277, 346, 314, 298, 82, 73, 34, 193, 11, 5, 4],
  [333, 360, 276, 341, 154, 288, 31, 10],
  [285, 347, 177, 250, 76, 240, 32, 192, 11, 10, 2, 3],
  [189, 346, 230, 65, 199, 48, 9, 6],
  [367, 360, 346, 317, 336, 299, 151, 201, 192, 10, 8, 7, 3, 0],
  [283, 276, 273, 336, 119, 144, 193, 11, 8, 2, 1, 0],
  [328, 348, 228, 42, 200, 100, 48, 9, 3, 0],
  [280, 360, 233, 298, 152, 288, 72, 197, 3, 0],
  [279, 142, 299, 246, 202, 32, 15, 6, 1, 0]]

private def chk109 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 569 587 wit109).isSome = true) := ⟨by decide +kernel⟩

private lemma main109 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 569 587 2 :=
  run_sound chk109.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit110 : List (List ℕ) :=
  [[367, 279, 272, 219, 34, 27, 10, 5, 2, 0],
  [331, 360, 272, 267, 298, 68, 59, 194, 10, 5, 4, 0],
  [283, 360, 348, 343, 298, 46, 42, 199, 11, 8, 7, 0],
  [328, 238, 267, 81, 241, 53, 49, 7, 6, 0],
  [362, 269, 336, 228, 38, 197, 192, 10, 8, 9, 1, 0],
  [282, 179, 265, 298, 128, 288, 22, 10, 8, 7, 2, 0],
  [279, 275, 139, 251, 242, 72, 33, 192, 10, 5, 4, 3],
  [364, 94, 264, 224, 288, 202, 31, 10, 8, 5, 9, 6],
  [280, 360, 276, 317, 250, 242, 288, 104, 10, 8, 5, 9, 7, 0],
  [326, 275, 345, 47, 244, 202, 101, 6],
  [279, 274, 314, 71, 72, 33, 7, 2],
  [360, 266, 83, 288, 58, 194, 11, 5, 1, 0],
  [538, 508, 319, 394, 292, 202, 106, 194, 96, 11, 7, 0],
  [538, 533, 371, 482, 345, 145, 296, 48, 7, 1],
  [326, 239, 264, 248, 242, 102, 11, 2],
  [279, 270, 47, 289, 202, 28, 10, 5, 1, 0],
  [360, 348, 346, 271, 336, 298, 224, 288, 202, 200, 194, 192, 10, 8, 7, 1]]

private def chk110 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 34518041145 68808579840 587 0 wit110).isSome = true) := ⟨by decide +kernel⟩

private lemma main110 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 1)] 587 0 2 :=
  run_sound chk110.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit111 : List (List ℕ) :=
  [[420, 507, 490, 488, 203, 100, 154, 147, 10, 8, 9, 3]]

private def chk111 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 2)] 17569682942805 35023702057344 511 547 wit111).isSome = true) := ⟨by decide +kernel⟩

private lemma main111 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 2)] 511 547 2 :=
  run_sound chk111.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit112 : List (List ℕ) :=
  [[516, 137, 528, 264, 86, 74, 298, 152, 51, 8, 4, 0]]

private def chk112 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 2)] 17569682942805 35023702057344 547 571 wit112).isSome = true) := ⟨by decide +kernel⟩

private lemma main112 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 2)] 547 571 2 :=
  run_sound chk112.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit113 : List (List ℕ) :=
  [[503, 469, 389, 480, 443, 318, 298, 33, 288, 144, 8, 7, 6, 0],
  [538, 413, 133, 484, 442, 81, 56, 294, 10, 8, 5, 1]]

private def chk113 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 2)] 17569682942805 35023702057344 571 0 wit113).isSome = true) := ⟨by decide +kernel⟩

private lemma main113 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (509, 2)] 571 0 2 :=
  run_sound chk113.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit114 : List (List ℕ) :=
  []

private def chk114 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 509 509 wit114).isSome = true) := ⟨by decide +kernel⟩

private lemma main114 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 509 509 3 :=
  run_sound chk114.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit115 : List (List ℕ) :=
  []

private def chk115 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 511 521 wit115).isSome = true) := ⟨by decide +kernel⟩

private lemma main115 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 511 521 3 :=
  run_sound chk115.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit116 : List (List ℕ) :=
  [[370, 328, 360, 341, 46, 222, 202, 19, 5, 1],
  [370, 326, 143, 230, 298, 250, 194, 192, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [358, 346, 317, 135, 226, 289, 203, 21, 10, 1],
  [334, 363, 143, 314, 299, 213, 202, 34, 192, 24, 7, 3],
  [334, 173, 336, 298, 152, 121, 200, 196, 10, 8, 5, 9, 7, 4],
  [190, 330, 346, 318, 292, 29, 192, 96, 10, 5, 4, 0],
  [190, 360, 348, 343, 295, 144, 105, 192, 7, 3],
  [368, 328, 360, 317, 132, 126, 23, 193, 7, 2, 1, 0],
  [368, 362, 346, 344, 228, 45, 200, 97, 8, 4, 6, 0],
  [368, 327, 235, 336, 47, 39, 105, 192, 10, 8, 5, 7, 2, 0],
  [368, 325, 238, 338, 113, 200, 27, 10, 6, 0],
  [332, 186, 338, 299, 45, 109, 11, 3],
  [332, 323, 141, 229, 46, 22, 10, 8, 5, 9, 6, 0],
  [188, 330, 161, 47, 148, 202, 200, 102, 10, 8, 5, 9, 7, 2, 1, 0],
  [188, 327, 143, 232, 46, 294, 202, 104, 98, 96, 8, 6, 1, 0],
  [329, 361, 140, 336, 227, 220, 19, 11, 10, 4, 1, 0],
  [369, 180, 338, 298, 296, 123, 104, 99, 8, 4],
  [185, 360, 348, 233, 313, 147, 202, 104, 194, 11, 3, 0],
  [333, 239, 319, 47, 295, 216, 33, 25, 10, 7, 2, 1],
  [189, 325, 137, 46, 294, 105, 193, 10, 8, 5, 7, 2, 1, 0],
  [367, 181, 346, 177, 169, 292, 36, 196, 192, 4, 1, 0],
  [367, 360, 141, 336, 298, 152, 217, 100, 10, 8, 4, 0],
  [328, 324, 321, 300, 145, 199, 97, 5, 4, 3],
  [184, 360, 179, 131, 219, 104, 194, 10, 5, 2, 6, 0],
  [366, 324, 340, 152, 288, 31, 10, 8, 3, 0],
  [361, 227, 218, 29, 97, 24, 7, 0],
  [334, 360, 348, 344, 90, 295, 288, 59, 5, 2, 1, 0],
  [368, 367, 360, 239, 87, 222, 202, 200, 194, 8, 9, 1],
  [368, 364, 360, 324, 317, 336, 47, 223, 288, 202, 197, 192, 10, 9, 1, 0],
  [368, 362, 181, 176, 84, 218, 202, 105, 8, 9],
  [368, 362, 347, 257, 131, 288, 200, 103, 24, 7],
  [368, 327, 93, 298, 224, 199, 193, 11, 9, 0],
  [332, 361, 142, 234, 148, 120, 33, 49, 4, 0],
  [284, 346, 337, 298, 296, 150, 35, 103, 192, 10, 8, 5, 2, 3],
  [188, 179, 301, 292, 59, 194, 192, 10, 8, 5, 9, 7, 6, 0],
  [365, 181, 176, 130, 78, 194, 192, 10, 8, 9, 6, 0],
  [329, 325, 142, 174, 126, 35, 24, 0],
  [369, 325, 346, 345, 313, 298, 81, 202, 101, 97, 8, 7, 4, 0],
  [357, 346, 272, 312, 225, 202, 106, 201, 96, 5, 3, 0],
  [333, 181, 178, 264, 290, 200, 98, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [367, 361, 143, 172, 45, 121, 100, 10, 5, 2, 1, 0],
  [187, 181, 235, 131, 242, 22, 48, 6],
  [187, 180, 260, 298, 130, 218, 192, 8, 3, 0],
  [280, 346, 317, 135, 298, 218, 202, 194, 192, 11, 8, 7, 6, 0],
  [350, 176, 227, 223, 120, 100, 192, 10, 8, 2, 6, 0],
  [351, 336, 298, 154, 202, 106, 100, 192, 96, 5, 4, 0],
  [183, 308, 298, 296, 200, 98, 48, 1]]

private def chk116 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 1)] 35331826005 70427605248 523 547 wit116).isSome = true) := ⟨by decide +kernel⟩

private lemma main116 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 1)] 523 547 2 :=
  run_sound chk116.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit117 : List (List ℕ) :=
  [[368, 364, 360, 323, 271, 298, 218, 35, 55, 10, 8, 0],
  [368, 362, 360, 348, 236, 313, 224, 108, 10, 8, 2, 1],
  [368, 363, 323, 237, 336, 296, 111, 28, 10, 3],
  [368, 361, 276, 235, 168, 290, 200, 14, 3, 0],
  [332, 186, 346, 235, 155, 43, 32, 192, 11, 8, 4, 1],
  [188, 361, 179, 88, 298, 146, 202, 27, 6, 0],
  [365, 361, 175, 168, 150, 202, 106, 98, 10, 8, 5, 7, 3, 0],
  [329, 361, 346, 140, 336, 131, 124, 29, 193, 8, 7, 6, 1, 0],
  [329, 360, 347, 175, 298, 297, 145, 106, 194, 10],
  [369, 360, 347, 269, 84, 127, 200, 28, 96, 5],
  [333, 360, 176, 90, 298, 126, 202, 106, 105, 25, 10, 2],
  [189, 325, 322, 171, 226, 78, 100, 96, 7, 0],
  [189, 360, 95, 132, 297, 37, 104, 99, 10, 8, 5, 9, 7, 2],
  [331, 313, 223, 288, 202, 106, 33, 192, 48, 0],
  [184, 323, 232, 227, 123, 202, 106, 31, 96, 8, 4, 0],
  [362, 360, 138, 131, 45, 288, 107, 8, 1, 0],
  [366, 322, 136, 226, 218, 36, 192, 96, 10, 9, 1, 0],
  [361, 236, 336, 65, 202, 106, 99, 10, 3, 0],
  [508, 335, 412, 360, 124, 120, 53, 96, 5, 0],
  [368, 360, 275, 234, 83, 294, 202, 34, 193, 9],
  [332, 361, 346, 238, 315, 298, 79, 202, 106, 50, 10, 8, 5, 3],
  [332, 360, 323, 234, 47, 295, 36, 55, 10, 8, 5, 9],
  [188, 360, 347, 233, 242, 59, 192, 96, 10, 8, 7, 0],
  [329, 361, 347, 256, 80, 288, 203, 192, 96, 10, 7, 2, 1, 0],
  [281, 360, 346, 93, 336, 298, 80, 107, 31, 3],
  [333, 277, 238, 336, 251, 62, 199, 192, 11, 10, 9, 0],
  [333, 360, 319, 264, 243, 200, 193, 11, 10, 7, 4, 0],
  [189, 323, 237, 130, 123, 104, 192, 10, 2, 3],
  [367, 360, 275, 298, 116, 203, 21, 10, 8, 7, 2, 1],
  [331, 324, 340, 47, 64, 20, 10, 5, 6, 0],
  [283, 311, 336, 251, 67, 29, 24, 7],
  [362, 233, 226, 126, 202, 98, 10, 9, 3, 0],
  [360, 324, 314, 250, 203, 52, 7, 2, 1, 0],
  [179, 265, 77, 216, 101, 51, 10, 7, 3, 0],
  [284, 360, 348, 232, 132, 216, 195, 10, 8, 1],
  [284, 346, 336, 46, 288, 202, 34, 51, 10, 8, 2, 3],
  [365, 360, 239, 271, 296, 73, 200, 31, 11, 8, 2, 0],
  [281, 360, 320, 336, 47, 151, 202, 106, 100, 8, 3, 0],
  [333, 360, 348, 266, 298, 153, 202, 56, 27, 10, 9, 2],
  [189, 360, 344, 336, 251, 127, 60, 27, 10, 8, 5, 9, 4, 1],
  [367, 186, 140, 252, 241, 202, 192, 96, 10, 7, 1, 0],
  [367, 347, 338, 47, 247, 29, 10, 8],
  [187, 360, 346, 155, 127, 203, 50, 10, 8, 7, 2, 0],
  [328, 347, 169, 80, 106, 30, 10, 2, 1, 0],
  [280, 142, 155, 126, 32, 192, 10, 8, 5, 7, 1, 0],
  [361, 179, 172, 264, 76, 202, 58, 192, 10, 2, 1, 0]]

private def chk117 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 1)] 35331826005 70427605248 547 569 wit117).isSome = true) := ⟨by decide +kernel⟩

private lemma main117 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 1)] 547 569 2 :=
  run_sound chk117.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit118 : List (List ℕ) :=
  [[365, 360, 346, 94, 231, 298, 250, 288, 36, 26, 11, 8, 4, 3],
  [329, 360, 346, 237, 229, 221, 288, 35, 103, 4],
  [333, 360, 275, 314, 82, 291, 52, 8, 7, 0],
  [189, 346, 176, 336, 222, 202, 104, 48, 9, 2],
  [367, 360, 323, 271, 336, 298, 248, 288, 36, 33, 12, 0],
  [367, 235, 298, 46, 294, 202, 54, 10, 8, 5, 7, 6, 1, 0],
  [187, 346, 317, 85, 41, 106, 193, 10],
  [184, 346, 269, 85, 75, 34, 27, 10, 5, 2],
  [326, 275, 229, 242, 35, 100, 10, 8, 5, 1],
  [366, 336, 251, 64, 200, 194, 10, 8, 5, 9, 1, 0],
  [281, 349, 232, 227, 43, 202, 200, 30, 10, 5, 2, 0],
  [285, 277, 161, 298, 288, 33, 11, 8, 4, 0],
  [367, 327, 346, 176, 336, 45, 288, 202, 34, 192, 5, 2, 1, 0],
  [355, 320, 171, 124, 202, 56, 192, 10, 8, 9, 2, 1],
  [331, 323, 273, 227, 76, 200, 194, 192, 96, 10, 7, 3],
  [328, 360, 322, 265, 249, 288, 72, 103, 192, 7, 1, 0],
  [362, 180, 141, 155, 247, 35, 196, 11, 8, 2, 6, 0],
  [182, 270, 154, 288, 202, 58, 198, 8, 4, 1],
  [186, 265, 297, 106, 193, 10, 8, 2, 6, 0],
  [367, 327, 93, 336, 251, 295, 35, 52, 9, 0],
  [331, 360, 324, 234, 76, 203, 57, 192, 10, 8, 2, 1],
  [364, 275, 235, 155, 146, 22, 24, 6],
  [328, 347, 88, 84, 76, 144, 55, 11, 8, 3],
  [362, 310, 250, 40, 107, 30, 11, 7, 2, 0],
  [327, 236, 336, 298, 226, 144, 54, 8, 2, 0],
  [360, 143, 265, 128, 120, 25, 4, 3],
  [539, 280, 420, 259, 65, 33, 97, 8, 7, 2, 1, 0],
  [468, 234, 490, 413, 200, 75, 290, 10, 2, 0],
  [280, 344, 84, 295, 56, 192, 10, 7, 6, 0],
  [366, 314, 228, 39, 202, 200, 196, 48, 6, 0],
  [186, 271, 336, 298, 224, 72, 53, 49, 8, 7, 3, 0],
  [323, 163, 82, 219, 200, 11, 10, 7, 6, 0],
  [360, 348, 340, 264, 153, 34, 195, 10, 7, 3],
  [95, 336, 298, 152, 36, 199, 193, 10, 4, 0]]

private def chk118 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 1)] 35331826005 70427605248 569 0 wit118).isSome = true) := ⟨by decide +kernel⟩

private lemma main118 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 1)] 569 0 2 :=
  run_sound chk118.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit119 : List (List ℕ) :=
  [[512, 267, 118, 344, 312, 288, 24, 5, 3, 0],
  [552, 135, 92, 480, 83, 199, 35, 33, 11, 10, 9, 1]]

private def chk119 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 2)] 18407881348605 36692917252992 523 0 wit119).isSome = true) := ⟨by decide +kernel⟩

private lemma main119 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (521, 2)] 523 0 2 :=
  run_sound chk119.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit120 : List (List ℕ) :=
  []

private def chk120 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 521 521 wit120).isSome = true) := ⟨by decide +kernel⟩

private lemma main120 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 521 521 3 :=
  run_sound chk120.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit121 : List (List ℕ) :=
  []

private def chk121 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 523 523 wit121).isSome = true) := ⟨by decide +kernel⟩

private lemma main121 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 523 523 3 :=
  run_sound chk121.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit122 : List (List ℕ) :=
  [[334, 346, 344, 248, 288, 36, 51, 9, 3, 0],
  [368, 331, 360, 324, 336, 298, 43, 35, 195, 10, 8, 9, 1, 0],
  [368, 352, 271, 75, 195, 11, 4, 0],
  [368, 362, 346, 178, 157, 43, 202, 199, 27, 10, 8, 7, 6, 0],
  [368, 182, 346, 344, 336, 299, 249, 202, 106, 54, 8, 6, 1, 0],
  [368, 360, 348, 346, 344, 84, 111, 31, 3, 0],
  [332, 360, 346, 316, 299, 127, 104, 193, 24, 2],
  [188, 325, 142, 339, 70, 144, 196, 11, 1, 0],
  [365, 360, 324, 135, 298, 293, 288, 32, 192, 96, 10, 8, 5, 3],
  [365, 346, 141, 336, 40, 199, 97, 10, 2, 1],
  [329, 180, 269, 298, 130, 126, 202, 201, 192, 10, 8, 5, 3, 0],
  [369, 180, 345, 301, 66, 17, 10, 8, 5, 9, 1, 0],
  [333, 360, 324, 340, 299, 218, 106, 194, 10, 8, 6, 0],
  [333, 346, 238, 226, 75, 105, 97, 7, 4, 0],
  [367, 360, 346, 236, 138, 298, 127, 288, 36, 196, 7, 0],
  [187, 273, 250, 121, 34, 50, 8, 7, 4, 0],
  [328, 239, 232, 132, 151, 202, 103, 97, 10, 5, 2, 3],
  [184, 346, 89, 298, 130, 126, 202, 29, 192, 24, 4, 1],
  [182, 179, 314, 131, 220, 288, 202, 101, 30, 10, 8, 3],
  [325, 178, 135, 298, 293, 101, 14, 6],
  [360, 179, 336, 47, 79, 101, 11, 10, 7, 1],
  [368, 328, 360, 346, 89, 298, 223, 288, 202, 106, 17, 4],
  [368, 350, 269, 224, 58, 192, 11, 5, 4, 0],
  [368, 361, 239, 268, 298, 290, 202, 58, 193, 8],
  [368, 360, 347, 345, 47, 76, 56, 192, 24, 9, 3, 0],
  [332, 361, 324, 141, 336, 298, 82, 121, 54, 10, 9, 3],
  [188, 360, 346, 322, 229, 209, 197, 2, 6, 0],
  [365, 324, 268, 248, 288, 203, 197, 193, 6, 0],
  [329, 360, 346, 320, 81, 202, 101, 192, 96, 9, 6, 0],
  [281, 360, 143, 258, 247, 35, 100, 3],
  [357, 345, 169, 129, 288, 202, 200, 194, 192, 10, 8, 5],
  [285, 143, 336, 312, 202, 58, 96, 4],
  [189, 347, 89, 298, 296, 37, 105, 192, 5, 2],
  [367, 279, 142, 253, 78, 194, 11, 10, 6, 0],
  [187, 360, 272, 336, 202, 105, 192, 96, 8, 2, 6, 0],
  [362, 346, 273, 251, 290, 105, 192, 11, 5, 2],
  [278, 346, 233, 298, 209, 199, 193, 10, 8, 5, 7, 2],
  [363, 317, 231, 298, 224, 288, 103, 48, 4, 1],
  [324, 317, 231, 131, 218, 36, 103, 192, 11, 8, 3, 0]]

private def chk122 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 1)] 35467456815 70697442816 525 557 wit122).isSome = true) := ⟨by decide +kernel⟩

private lemma main122 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 1)] 525 557 2 :=
  run_sound chk122.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit123 : List (List ℕ) :=
  [[356, 346, 235, 47, 110, 26, 8, 7, 2, 1],
  [332, 360, 95, 304, 70, 203, 56, 10, 8, 5, 7, 0],
  [284, 361, 92, 80, 35, 199, 192, 48, 4, 0],
  [365, 351, 266, 298, 209, 35, 98, 10, 7, 6],
  [329, 360, 347, 93, 168, 146, 195, 10, 7, 1],
  [369, 360, 346, 238, 168, 144, 199, 10, 8, 5, 9, 6],
  [333, 323, 319, 251, 72, 194, 25, 8, 6, 0],
  [285, 324, 235, 155, 40, 32, 99, 5, 1, 0],
  [367, 183, 346, 140, 298, 249, 288, 202, 32, 192, 96, 8, 4, 0],
  [331, 360, 324, 343, 84, 244, 203, 55, 10, 9],
  [187, 360, 347, 337, 224, 58, 193, 4, 1, 0],
  [187, 322, 270, 145, 32, 192, 9, 6],
  [354, 175, 47, 38, 200, 28, 192, 7, 1, 0],
  [335, 285, 528, 321, 264, 123, 202, 51, 10, 5, 2, 1],
  [539, 427, 252, 133, 344, 75, 106, 288, 12, 3],
  [188, 346, 322, 336, 298, 290, 202, 20, 10, 8, 5, 6, 1, 0],
  [365, 327, 346, 93, 336, 47, 295, 37, 200, 194, 49, 10, 1, 0],
  [329, 327, 346, 236, 231, 298, 296, 36, 196, 10, 8, 2, 6, 0],
  [185, 239, 267, 298, 69, 202, 53, 25, 8, 7, 2, 1],
  [285, 360, 348, 310, 298, 226, 288, 35, 26, 10, 4, 1],
  [367, 351, 234, 46, 122, 33, 25, 2, 6, 0],
  [367, 361, 346, 260, 298, 118, 35, 196, 10, 8, 5, 9, 7, 2, 1, 0],
  [331, 360, 237, 228, 107, 31, 8, 9],
  [352, 269, 336, 168, 151, 288, 201, 192, 10, 8, 7, 0],
  [184, 323, 170, 218, 56, 25, 5, 2],
  [362, 360, 346, 269, 155, 74, 32, 193, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [360, 346, 178, 313, 297, 288, 203, 100, 10, 8, 5, 6, 1, 0]]

private def chk123 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 1)] 35467456815 70697442816 557 569 wit123).isSome = true) := ⟨by decide +kernel⟩

private lemma main123 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 1)] 557 569 2 :=
  run_sound chk123.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit124 : List (List ℕ) :=
  [[329, 327, 166, 296, 288, 203, 32, 195, 10, 8, 9, 3],
  [281, 277, 269, 265, 221, 289, 197, 96, 2, 0],
  [285, 360, 348, 137, 227, 115, 202, 195, 10, 8, 5, 9, 4, 0],
  [367, 327, 87, 250, 241, 56, 10, 8, 5, 9, 7, 1],
  [331, 360, 348, 314, 228, 45, 203, 33, 25, 8, 7, 1],
  [331, 346, 238, 135, 248, 288, 202, 34, 192, 10, 8, 5, 9, 4],
  [328, 324, 235, 298, 46, 123, 106, 193, 2, 3],
  [362, 143, 231, 127, 107, 52, 24, 9, 2, 1],
  [330, 322, 136, 264, 240, 31, 10, 8, 5, 3],
  [327, 143, 88, 224, 204, 97, 5, 4],
  [281, 276, 93, 228, 145, 54, 2, 0],
  [285, 346, 94, 215, 217, 58, 48, 7, 2, 0],
  [367, 277, 322, 87, 74, 35, 27, 10, 2, 1],
  [331, 322, 88, 224, 203, 29, 192, 10, 7, 2, 1, 0],
  [283, 238, 85, 212, 199, 30, 8, 4, 1, 0],
  [280, 346, 266, 298, 226, 39, 202, 194, 8, 7, 4, 0],
  [278, 346, 274, 227, 40, 240, 101, 9, 2, 1],
  [327, 322, 84, 127, 204, 49, 10, 7, 3, 0],
  [361, 140, 251, 127, 240, 53, 192, 96, 8, 4],
  [367, 360, 348, 346, 344, 298, 79, 35, 193, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [283, 360, 275, 172, 145, 193, 11, 8, 6, 0],
  [328, 346, 229, 82, 288, 36, 192, 96, 10, 4],
  [184, 346, 272, 298, 226, 39, 202, 104, 192, 11, 8, 1],
  [366, 233, 336, 298, 214, 288, 192, 9, 6, 0],
  [181, 94, 336, 83, 40, 72, 31, 192, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [332, 347, 436, 394, 386, 35, 55, 10, 8, 5, 9, 7, 1, 0],
  [502, 504, 248, 360, 74, 288, 7, 3],
  [362, 276, 336, 84, 288, 202, 34, 18, 9, 1],
  [327, 239, 339, 225, 202, 31, 192, 11, 8, 7, 2, 0],
  [361, 346, 237, 336, 298, 46, 246, 202, 201, 192, 8, 4, 1, 0],
  [539, 187, 270, 394, 219, 58, 192, 11, 8, 0],
  [539, 511, 528, 251, 204, 384, 299, 49, 10, 8, 7, 0]]

private def chk124 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 1)] 35467456815 70697442816 569 0 wit124).isSome = true) := ⟨by decide +kernel⟩

private lemma main124 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 1)] 569 0 2 :=
  run_sound chk124.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit125 : List (List ℕ) :=
  [[420, 231, 189, 456, 338, 155, 52, 24, 4, 0],
  [538, 382, 133, 357, 344, 73, 290, 11, 10, 7, 1, 0],
  [516, 513, 373, 370, 87, 106, 298, 10, 8, 5, 9, 7, 2, 1]]

private def chk125 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 2)] 18549479914245 36974897511552 525 0 wit125).isSome = true) := ⟨by decide +kernel⟩

private lemma main125 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (523, 2)] 525 0 2 :=
  run_sound chk125.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit126 : List (List ℕ) :=
  []

private def chk126 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 523 523 wit126).isSome = true) := ⟨by decide +kernel⟩

private lemma main126 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 523 523 3 :=
  run_sound chk126.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit127 : List (List ℕ) :=
  []

private def chk127 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 525 541 wit127).isSome = true) := ⟨by decide +kernel⟩

private lemma main127 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 525 541 3 :=
  run_sound chk127.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit128 : List (List ℕ) :=
  [[332, 363, 346, 94, 228, 295, 33, 15],
  [284, 346, 322, 337, 298, 250, 288, 36, 194, 11, 8, 7, 3, 0],
  [365, 361, 317, 337, 298, 128, 203, 29, 192, 96, 10, 8, 5, 7, 3, 0],
  [365, 360, 346, 173, 228, 40, 203, 104, 192, 11, 4, 3],
  [329, 325, 320, 313, 298, 41, 27, 9],
  [333, 325, 269, 46, 106, 30, 10, 8, 9, 0],
  [189, 346, 139, 215, 33, 193, 24, 0],
  [367, 360, 179, 319, 336, 70, 203, 8, 9, 0],
  [355, 346, 155, 43, 288, 100, 192, 10, 8, 9, 6, 0],
  [187, 346, 318, 154, 37, 32, 193, 5, 1, 0],
  [184, 346, 313, 130, 206, 53, 8, 4],
  [326, 180, 316, 298, 152, 288, 36, 33, 193, 10, 5, 2, 1, 0],
  [354, 342, 155, 43, 34, 11, 10, 7],
  [329, 363, 323, 345, 228, 44, 202, 199, 192, 10, 8, 3],
  [329, 346, 336, 227, 290, 8, 7, 6, 1, 0],
  [185, 95, 251, 288, 216, 17, 192, 2, 1, 0],
  [333, 360, 347, 315, 153, 200, 25, 8, 7, 2, 1, 0],
  [367, 360, 324, 140, 336, 228, 223, 288, 202, 56, 192, 10],
  [331, 237, 155, 42, 202, 50, 10, 7, 2, 0],
  [328, 346, 319, 313, 154, 42, 202, 101, 48, 0],
  [362, 181, 344, 133, 46, 288, 200, 28, 192, 10, 9, 0],
  [330, 347, 235, 45, 205, 196, 10, 8, 9, 1],
  [360, 348, 171, 298, 46, 38, 101, 192, 96, 3],
  [333, 361, 322, 231, 218, 203, 192, 11, 10, 7, 4, 0],
  [333, 360, 346, 310, 226, 38, 202, 106, 194, 25, 8, 6],
  [367, 351, 232, 336, 293, 37, 199, 11, 10, 3],
  [283, 322, 138, 226, 219, 202, 197, 9],
  [280, 320, 336, 227, 244, 202, 104, 192, 11, 7, 2, 1],
  [278, 320, 314, 264, 126, 58, 11, 7, 1, 0],
  [282, 238, 336, 298, 212, 200, 28, 10, 9, 0],
  [360, 320, 159, 123, 34, 192, 10, 8, 5, 9, 7, 6],
  [367, 327, 263, 336, 299, 295, 288, 120, 192, 8, 6, 0],
  [331, 325, 269, 293, 288, 202, 106, 28, 10, 2, 1, 0],
  [184, 274, 229, 226, 40, 202, 106, 27, 10, 8, 4, 3],
  [354, 273, 46, 37, 202, 101, 192, 10, 8, 9, 1, 0],
  [360, 348, 92, 264, 43, 202, 53, 192, 11, 9, 2, 1],
  [143, 314, 45, 240, 28, 8, 7, 1],
  [331, 276, 319, 229, 68, 202, 106, 29, 27, 8, 7, 6],
  [362, 360, 274, 131, 289, 200, 198, 7, 3, 0],
  [363, 274, 336, 227, 151, 202, 200, 30, 11, 8, 7, 1],
  [346, 137, 298, 224, 288, 72, 54, 2, 1, 0],
  [327, 323, 89, 298, 82, 288, 216, 199, 193, 10, 8, 5, 9, 7, 2, 1],
  [539, 429, 493, 266, 394, 116, 11, 2, 1, 0],
  [276, 490, 416, 325, 202, 384, 35, 33, 27, 10, 8, 2, 1, 0]]

private def chk128 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (541, 1)] 36688134105 73125980928 543 0 wit128).isSome = true) := ⟨by decide +kernel⟩

private lemma main128 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (541, 1)] 543 0 2 :=
  run_sound chk128.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit129 : List (List ℕ) :=
  [[516, 535, 490, 92, 107, 338, 155, 30, 10, 8, 5, 9, 7, 4]]

private def chk129 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (541, 2)] 19848280550805 39561290600832 543 0 wit129).isSome = true) := ⟨by decide +kernel⟩

private lemma main129 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1), (541, 2)] 543 0 2 :=
  run_sound chk129.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit130 : List (List ℕ) :=
  []

private def chk130 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 541 541 wit130).isSome = true) := ⟨by decide +kernel⟩

private lemma main130 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 541 541 3 :=
  run_sound chk130.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit131 : List (List ℕ) :=
  []

private def chk131 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 543 547 wit131).isSome = true) := ⟨by decide +kernel⟩

private lemma main131 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 543 547 3 :=
  run_sound chk131.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit132 : List (List ℕ) :=
  [[329, 322, 267, 37, 33, 192, 11, 10, 9, 3],
  [333, 361, 322, 313, 298, 125, 202, 199, 192, 24, 9, 0],
  [333, 360, 346, 262, 336, 64, 32, 193, 11, 10, 7, 3],
  [367, 327, 346, 310, 168, 39, 200, 195, 11, 1],
  [187, 323, 119, 37, 202, 200, 192, 96, 10, 8, 7, 3],
  [184, 346, 178, 159, 291, 202, 34, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [366, 166, 298, 295, 202, 106, 33, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [186, 322, 299, 117, 202, 32, 10, 9],
  [180, 163, 293, 288, 202, 31, 25, 10, 9, 2],
  [367, 330, 346, 232, 83, 288, 202, 8, 1, 0],
  [367, 327, 344, 230, 298, 212, 203, 197, 51, 4],
  [331, 360, 348, 346, 238, 342, 223, 200, 30, 11, 5, 1],
  [362, 277, 137, 47, 292, 36, 101, 2, 6, 0],
  [330, 323, 93, 298, 117, 202, 102, 9],
  [360, 323, 141, 84, 78, 33, 192, 24, 7, 2, 1, 0],
  [342, 298, 46, 39, 35, 103, 192, 10, 9, 3],
  [331, 360, 348, 346, 88, 298, 226, 39, 202, 34, 27, 10, 8, 5, 9, 3],
  [328, 360, 348, 232, 227, 41, 205, 196, 11, 8, 7, 6],
  [330, 322, 70, 144, 196, 10, 8, 7, 3, 0],
  [360, 236, 298, 46, 40, 203, 31, 10, 8, 5, 9, 7, 6, 0],
  [328, 346, 47, 45, 202, 200, 196, 0],
  [327, 236, 41, 217, 202, 199, 193, 11, 8, 2, 6, 0],
  [512, 506, 528, 141, 228, 68, 202, 199, 192, 10, 8, 9, 2, 1],
  [514, 529, 485, 46, 314, 59, 288, 10, 1, 0],
  [538, 381, 264, 184, 346, 298, 154, 290, 25, 1]]

private def chk132 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 547 557 wit132).isSome = true) := ⟨by decide +kernel⟩

private lemma main132 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 547 557 3 :=
  run_sound chk132.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit133 : List (List ℕ) :=
  [[331, 346, 172, 45, 37, 202, 21, 10, 5, 4],
  [364, 324, 338, 224, 202, 29, 198, 1],
  [362, 360, 323, 132, 206, 26, 192, 10, 8, 6],
  [360, 348, 338, 224, 78, 11, 7, 2],
  [362, 360, 346, 322, 336, 299, 45, 219, 52, 10, 9, 6],
  [363, 344, 312, 223, 217, 202, 32, 193, 10, 8, 5, 9, 4, 3],
  [361, 346, 320, 230, 227, 295, 35, 199, 25, 10, 7, 2]]

private def chk133 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 557 563 wit133).isSome = true) := ⟨by decide +kernel⟩

private lemma main133 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 557 563 3 :=
  run_sound chk133.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit134 : List (List ℕ) :=
  [[327, 347, 341, 229, 226, 220, 35, 29, 198, 8, 7, 2, 1, 0],
  [431, 423, 233, 480, 394, 226, 384, 216, 29, 192, 96, 3],
  [431, 427, 252, 483, 389, 385, 298, 24, 5, 2, 1, 0],
  [479, 535, 491, 329, 457, 441, 29, 291, 10, 8, 5, 7, 3, 0]]

private def chk134 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 67815405 134918784 563 0 wit134).isSome = true) := ⟨by decide +kernel⟩

private lemma main134 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 1)] 563 0 3 :=
  run_sound chk134.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit135 : List (List ℕ) :=
  [[552, 538, 533, 253, 446, 437, 318, 296, 290, 144, 10, 8],
  [536, 405, 245, 507, 179, 222, 145, 144, 10, 8, 2, 1]]

private def chk135 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 15169831390665 30243532999680 481 499 wit135).isSome = true) := ⟨by decide +kernel⟩

private lemma main135 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 481 499 2 :=
  run_sound chk135.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit136 : List (List ℕ) :=
  [[535, 133, 460, 58, 298, 81, 10, 6, 1, 0]]

private def chk136 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 15169831390665 30243532999680 499 503 wit136).isSome = true) := ⟨by decide +kernel⟩

private lemma main136 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 499 503 2 :=
  run_sound chk136.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit137 : List (List ℕ) :=
  [[552, 533, 529, 251, 509, 242, 442, 433, 79, 5, 1, 0],
  [552, 532, 514, 508, 241, 442, 437, 298, 148, 145, 10, 3]]

private def chk137 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 15169831390665 30243532999680 503 521 wit137).isSome = true) := ⟨by decide +kernel⟩

private lemma main137 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 503 521 2 :=
  run_sound chk137.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit138 : List (List ℕ) :=
  [[552, 536, 395, 510, 221, 432, 81, 145, 72, 4, 1, 0]]

private def chk138 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 15169831390665 30243532999680 521 547 wit138).isSome = true) := ⟨by decide +kernel⟩

private lemma main138 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 521 547 2 :=
  run_sound chk138.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit139 : List (List ℕ) :=
  []

private def chk139 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 15169831390665 30243532999680 547 569 wit139).isSome = true) := ⟨by decide +kernel⟩

private lemma main139 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 547 569 2 :=
  run_sound chk139.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit140 : List (List ℕ) :=
  [[275, 401, 130, 384, 58, 146, 11, 9, 6, 0],
  [552, 538, 210, 125, 504, 370, 43, 151, 288, 72, 5, 4],
  [418, 141, 131, 384, 226, 90, 290, 144, 7, 2, 1, 0],
  [420, 417, 397, 505, 52, 81, 288, 72, 9, 0],
  [538, 415, 409, 514, 248, 442, 368, 366, 83, 295, 288, 11, 9, 0]]

private def chk140 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 15169831390665 30243532999680 569 0 wit140).isSome = true) := ⟨by decide +kernel⟩

private lemma main140 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (479, 1)] 569 0 2 :=
  run_sound chk140.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit141 : List (List ℕ) :=
  []

private def chk141 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 469 479 wit141).isSome = true) := ⟨by decide +kernel⟩

private lemma main141 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 469 479 3 :=
  run_sound chk141.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit142 : List (List ℕ) :=
  []

private def chk142 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 481 487 wit142).isSome = true) := ⟨by decide +kernel⟩

private lemma main142 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 481 487 3 :=
  run_sound chk142.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit143 : List (List ℕ) :=
  [[539, 262, 454, 442, 441, 293, 144, 10, 4, 0]]

private def chk143 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 15423189743745 30747591883008 489 503 wit143).isSome = true) := ⟨by decide +kernel⟩

private lemma main143 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 489 503 2 :=
  run_sound chk143.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit144 : List (List ℕ) :=
  [[539, 533, 528, 251, 66, 221, 217, 155, 151, 144, 8, 1]]

private def chk144 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 15423189743745 30747591883008 503 523 wit144).isSome = true) := ⟨by decide +kernel⟩

private lemma main144 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 503 523 2 :=
  run_sound chk144.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit145 : List (List ℕ) :=
  [[407, 133, 244, 504, 227, 432, 298, 297, 288, 10, 4, 0],
  [539, 135, 125, 226, 432, 155, 152, 148, 288, 4]]

private def chk145 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 15423189743745 30747591883008 523 569 wit145).isSome = true) := ⟨by decide +kernel⟩

private lemma main145 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 523 569 2 :=
  run_sound chk145.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit146 : List (List ℕ) :=
  []

private def chk146 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 15423189743745 30747591883008 569 0 wit146).isSome = true) := ⟨by decide +kernel⟩

private lemma main146 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (487, 1)] 569 0 2 :=
  run_sound chk146.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit147 : List (List ℕ) :=
  []

private def chk147 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 487 487 wit147).isSome = true) := ⟨by decide +kernel⟩

private lemma main147 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 487 487 3 :=
  run_sound chk147.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit148 : List (List ℕ) :=
  []

private def chk148 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 489 491 wit148).isSome = true) := ⟨by decide +kernel⟩

private lemma main148 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 489 491 3 :=
  run_sound chk148.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit149 : List (List ℕ) :=
  []

private def chk149 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 15549868920285 30999621324672 493 509 wit149).isSome = true) := ⟨by decide +kernel⟩

private lemma main149 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 493 509 2 :=
  run_sound chk149.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit150 : List (List ℕ) :=
  []

private def chk150 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 15549868920285 30999621324672 509 541 wit150).isSome = true) := ⟨by decide +kernel⟩

private lemma main150 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 509 541 2 :=
  run_sound chk150.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit151 : List (List ℕ) :=
  []

private def chk151 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 15549868920285 30999621324672 541 571 wit151).isSome = true) := ⟨by decide +kernel⟩

private lemma main151 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 541 571 2 :=
  run_sound chk151.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit152 : List (List ℕ) :=
  [[143, 211, 514, 392, 243, 370, 306, 81, 144, 0],
  [276, 351, 390, 442, 223, 29, 288, 11, 8, 6]]

private def chk152 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 15549868920285 30999621324672 571 0 wit152).isSome = true) := ⟨by decide +kernel⟩

private lemma main152 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (491, 1)] 571 0 2 :=
  run_sound chk152.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit153 : List (List ℕ) :=
  []

private def chk153 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 491 491 wit153).isSome = true) := ⟨by decide +kernel⟩

private lemma main153 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 491 491 3 :=
  run_sound chk153.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit154 : List (List ℕ) :=
  []

private def chk154 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 493 499 wit154).isSome = true) := ⟨by decide +kernel⟩

private lemma main154 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 493 499 3 :=
  run_sound chk154.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit155 : List (List ℕ) :=
  []

private def chk155 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 15803227273365 31503680208000 501 521 wit155).isSome = true) := ⟨by decide +kernel⟩

private lemma main155 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 501 521 2 :=
  run_sound chk155.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit156 : List (List ℕ) :=
  []

private def chk156 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 15803227273365 31503680208000 521 541 wit156).isSome = true) := ⟨by decide +kernel⟩

private lemma main156 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 521 541 2 :=
  run_sound chk156.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit157 : List (List ℕ) :=
  [[276, 410, 132, 117, 58, 299, 145, 10, 8, 6]]

private def chk157 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 15803227273365 31503680208000 541 569 wit157).isSome = true) := ⟨by decide +kernel⟩

private lemma main157 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 541 569 2 :=
  run_sound chk157.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit158 : List (List ℕ) :=
  [[552, 538, 413, 529, 197, 192, 364, 432, 152, 288, 144, 5, 2, 0],
  [552, 214, 529, 514, 69, 95, 97, 34, 73, 10, 1, 0],
  [492, 415, 528, 514, 128, 385, 222, 80, 24, 6, 1, 0]]

private def chk158 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 15803227273365 31503680208000 569 0 wit158).isSome = true) := ⟨by decide +kernel⟩

private lemma main158 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (499, 1)] 569 0 2 :=
  run_sound chk158.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit159 : List (List ℕ) :=
  []

private def chk159 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 499 499 wit159).isSome = true) := ⟨by decide +kernel⟩

private lemma main159 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 499 499 3 :=
  run_sound chk159.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit160 : List (List ℕ) :=
  []

private def chk160 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 501 503 wit160).isSome = true) := ⟨by decide +kernel⟩

private lemma main160 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 501 503 3 :=
  run_sound chk160.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit161 : List (List ℕ) :=
  [[539, 358, 266, 466, 243, 217, 216, 26, 10, 6],
  [358, 529, 182, 438, 216, 11, 8, 1]]

private def chk161 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (503, 1)] 15929906449905 31755709649664 505 541 wit161).isSome = true) := ⟨by decide +kernel⟩

private lemma main161 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (503, 1)] 505 541 2 :=
  run_sound chk161.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit162 : List (List ℕ) :=
  []

private def chk162 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (503, 1)] 15929906449905 31755709649664 541 569 wit162).isSome = true) := ⟨by decide +kernel⟩

private lemma main162 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (503, 1)] 541 569 2 :=
  run_sound chk162.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit163 : List (List ℕ) :=
  [[420, 356, 349, 392, 387, 103, 155, 79, 288, 11, 8, 4, 1, 0],
  [552, 416, 481, 391, 442, 106, 97, 298, 293, 11, 5, 2, 1, 0],
  [492, 210, 388, 365, 299, 76, 6, 0]]

private def chk163 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (503, 1)] 15929906449905 31755709649664 569 0 wit163).isSome = true) := ⟨by decide +kernel⟩

private lemma main163 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (503, 1)] 569 0 2 :=
  run_sound chk163.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit164 : List (List ℕ) :=
  []

private def chk164 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 503 503 wit164).isSome = true) := ⟨by decide +kernel⟩

private lemma main164 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 503 503 3 :=
  run_sound chk164.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit165 : List (List ℕ) :=
  []

private def chk165 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 505 509 wit165).isSome = true) := ⟨by decide +kernel⟩

private lemma main165 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 505 509 3 :=
  run_sound chk165.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit166 : List (List ℕ) :=
  [[552, 533, 397, 114, 172, 296, 145, 10, 5, 4]]

private def chk166 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (509, 1)] 16119925214715 32133753812160 511 547 wit166).isSome = true) := ⟨by decide +kernel⟩

private lemma main166 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (509, 1)] 511 547 2 :=
  run_sound chk166.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit167 : List (List ℕ) :=
  [[552, 358, 399, 504, 442, 176, 432, 298, 289, 8, 2, 3]]

private def chk167 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (509, 1)] 16119925214715 32133753812160 547 571 wit167).isSome = true) := ⟨by decide +kernel⟩

private lemma main167 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (509, 1)] 547 571 2 :=
  run_sound chk167.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit168 : List (List ℕ) :=
  [[420, 535, 133, 202, 104, 303, 33, 72, 1, 0],
  [263, 529, 389, 442, 368, 366, 299, 14, 7, 6]]

private def chk168 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (509, 1)] 16119925214715 32133753812160 571 0 wit168).isSome = true) := ⟨by decide +kernel⟩

private lemma main168 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2), (509, 1)] 571 0 2 :=
  run_sound chk168.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit169 : List (List ℕ) :=
  []

private def chk169 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 509 509 wit169).isSome = true) := ⟨by decide +kernel⟩

private lemma main169 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 509 509 3 :=
  run_sound chk169.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit170 : List (List ℕ) :=
  []

private def chk170 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 511 521 wit170).isSome = true) := ⟨by decide +kernel⟩

private lemma main170 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 511 521 3 :=
  run_sound chk170.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit171 : List (List ℕ) :=
  [[538, 274, 409, 463, 504, 94, 35, 292, 10, 4, 6, 0],
  [552, 538, 487, 528, 70, 126, 432, 151, 12, 0]]

private def chk171 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 521 523 wit171).isSome = true) := ⟨by decide +kernel⟩

private lemma main171 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 521 523 3 :=
  run_sound chk171.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit172 : List (List ℕ) :=
  [[552, 356, 133, 465, 442, 222, 151, 8, 4, 3],
  [491, 261, 184, 170, 293, 288, 11, 4, 6, 0],
  [552, 526, 190, 319, 298, 34, 288, 10, 8, 5, 3, 0]]

private def chk172 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 523 541 wit172).isSome = true) := ⟨by decide +kernel⟩

private lemma main172 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 523 541 3 :=
  run_sound chk172.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit173 : List (List ℕ) :=
  [[538, 355, 467, 69, 504, 179, 175, 84, 27, 11, 5, 0],
  [351, 376, 305, 35, 28, 11, 8, 3],
  [552, 538, 531, 514, 126, 221, 298, 32, 30, 11, 8, 7, 6, 0]]

private def chk173 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 541 547 wit173).isSome = true) := ⟨by decide +kernel⟩

private lemma main173 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 541 547 3 :=
  run_sound chk173.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit174 : List (List ℕ) :=
  [[491, 417, 347, 126, 320, 51, 154, 288, 11, 8, 7, 1],
  [538, 488, 410, 190, 456, 53, 51, 298, 154, 150, 8, 3],
  [492, 533, 528, 467, 345, 322, 316, 34, 30, 288, 8, 7, 2, 0]]

private def chk174 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 31669794135 63007360416 547 0 wit174).isSome = true) := ⟨by decide +kernel⟩

private lemma main174 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (467, 2)] 547 0 3 :=
  run_sound chk174.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit175 : List (List ℕ) :=
  []

private def chk175 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 1)] 145215 288288 465 467 wit175).isSome = true) := ⟨by decide +kernel⟩

private lemma main175 : Ext [(3, 2), (5, 1), (7, 1), (461, 1)] 465 467 4 :=
  run_sound chk175.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit176 : List (List ℕ) :=
  []

private def chk176 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 1)] 145215 288288 469 473 wit176).isSome = true) := ⟨by decide +kernel⟩

private lemma main176 : Ext [(3, 2), (5, 1), (7, 1), (461, 1)] 469 473 4 :=
  run_sound chk176.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit177 : List (List ℕ) :=
  [[552, 275, 265, 263, 508, 443, 442, 432, 155, 297, 145, 5, 4, 3],
  [550, 543, 515, 197, 442, 222, 155, 295, 288, 8]]

private def chk177 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 14974929916695 29854968698880 481 499 wit177).isSome = true) := ⟨by decide +kernel⟩

private lemma main177 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 481 499 2 :=
  run_sound chk177.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit178 : List (List ℕ) :=
  [[549, 541, 514, 321, 166, 216, 81, 11, 5, 6, 1, 0]]

private def chk178 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 14974929916695 29854968698880 499 503 wit178).isSome = true) := ⟨by decide +kernel⟩

private lemma main178 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 499 503 2 :=
  run_sound chk178.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit179 : List (List ℕ) :=
  [[552, 548, 348, 230, 326, 296, 151, 1],
  [552, 357, 323, 443, 437, 111, 153, 145, 11, 7, 4, 0]]

private def chk179 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 14974929916695 29854968698880 503 521 wit179).isSome = true) := ⟨by decide +kernel⟩

private lemma main179 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 503 521 2 :=
  run_sound chk179.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit180 : List (List ℕ) :=
  [[552, 274, 460, 509, 194, 187, 148, 10, 8, 5, 7, 2, 1, 0]]

private def chk180 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 14974929916695 29854968698880 521 547 wit180).isSome = true) := ⟨by decide +kernel⟩

private lemma main180 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 521 547 2 :=
  run_sound chk180.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit181 : List (List ℕ) :=
  []

private def chk181 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 14974929916695 29854968698880 547 569 wit181).isSome = true) := ⟨by decide +kernel⟩

private lemma main181 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 547 569 2 :=
  run_sound chk181.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit182 : List (List ℕ) :=
  [[419, 483, 475, 119, 363, 293, 288, 72, 9, 1],
  [552, 550, 141, 407, 259, 442, 296, 42, 8, 1],
  [550, 268, 406, 400, 121, 364, 432, 83, 76, 73, 11, 4, 6, 0],
  [420, 272, 131, 400, 504, 92, 298, 297, 147, 10, 8, 2],
  [550, 353, 239, 442, 117, 360, 290, 11, 8, 7],
  [542, 204, 62, 114, 298, 297, 75, 10, 8, 6]]

private def chk182 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 14974929916695 29854968698880 569 0 wit182).isSome = true) := ⟨by decide +kernel⟩

private lemma main182 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (479, 1)] 569 0 2 :=
  run_sound chk182.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit183 : List (List ℕ) :=
  []

private def chk183 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 469 479 wit183).isSome = true) := ⟨by decide +kernel⟩

private lemma main183 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 469 479 3 :=
  run_sound chk183.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit184 : List (List ℕ) :=
  []

private def chk184 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 481 487 wit184).isSome = true) := ⟨by decide +kernel⟩

private lemma main184 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 481 487 3 :=
  run_sound chk184.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit185 : List (List ℕ) :=
  [[551, 548, 522, 257, 194, 437, 162, 151, 11, 10, 4, 1]]

private def chk185 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 15225033130335 30352551510528 489 503 wit185).isSome = true) := ⟨by decide +kernel⟩

private lemma main185 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 489 503 2 :=
  run_sound chk185.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit186 : List (List ℕ) :=
  [[551, 416, 265, 514, 261, 370, 218, 155, 80, 145, 10, 8, 5, 0]]

private def chk186 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 15225033130335 30352551510528 503 523 wit186).isSome = true) := ⟨by decide +kernel⟩

private lemma main186 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 503 523 2 :=
  run_sound chk186.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit187 : List (List ℕ) :=
  [[419, 460, 197, 442, 117, 432, 79, 11, 10, 0],
  [551, 484, 263, 260, 504, 442, 437, 432, 152, 151, 11, 10, 7, 2, 1, 0]]

private def chk187 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 15225033130335 30352551510528 523 569 wit187).isSome = true) := ⟨by decide +kernel⟩

private lemma main187 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 523 569 2 :=
  run_sound chk187.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit188 : List (List ℕ) :=
  [[411, 200, 191, 110, 298, 82, 78, 11, 10, 7, 1, 0]]

private def chk188 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 15225033130335 30352551510528 569 0 wit188).isSome = true) := ⟨by decide +kernel⟩

private lemma main188 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (487, 1)] 569 0 2 :=
  run_sound chk188.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit189 : List (List ℕ) :=
  []

private def chk189 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 487 487 wit189).isSome = true) := ⟨by decide +kernel⟩

private lemma main189 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 487 487 3 :=
  run_sound chk189.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit190 : List (List ℕ) :=
  []

private def chk190 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 489 491 wit190).isSome = true) := ⟨by decide +kernel⟩

private lemma main190 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 489 491 3 :=
  run_sound chk190.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit191 : List (List ℕ) :=
  []

private def chk191 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 15350084737155 30601342916352 493 509 wit191).isSome = true) := ⟨by decide +kernel⟩

private lemma main191 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 493 509 2 :=
  run_sound chk191.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit192 : List (List ℕ) :=
  []

private def chk192 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 15350084737155 30601342916352 509 541 wit192).isSome = true) := ⟨by decide +kernel⟩

private lemma main192 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 509 541 2 :=
  run_sound chk192.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit193 : List (List ℕ) :=
  []

private def chk193 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 15350084737155 30601342916352 541 571 wit193).isSome = true) := ⟨by decide +kernel⟩

private lemma main193 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 541 571 2 :=
  run_sound chk193.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit194 : List (List ℕ) :=
  [[215, 540, 407, 199, 370, 363, 296, 288, 10, 8, 5, 9, 2, 0],
  [276, 463, 406, 470, 334, 54, 154, 78, 10, 8, 7, 0]]

private def chk194 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 15350084737155 30601342916352 571 0 wit194).isSome = true) := ⟨by decide +kernel⟩

private lemma main194 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (491, 1)] 571 0 2 :=
  run_sound chk194.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit195 : List (List ℕ) :=
  []

private def chk195 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 491 491 wit195).isSome = true) := ⟨by decide +kernel⟩

private lemma main195 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 491 491 3 :=
  run_sound chk195.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit196 : List (List ℕ) :=
  []

private def chk196 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 493 499 wit196).isSome = true) := ⟨by decide +kernel⟩

private lemma main196 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 493 499 3 :=
  run_sound chk196.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit197 : List (List ℕ) :=
  []

private def chk197 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 15600187950795 31098925728000 501 521 wit197).isSome = true) := ⟨by decide +kernel⟩

private lemma main197 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 501 521 2 :=
  run_sound chk197.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit198 : List (List ℕ) :=
  []

private def chk198 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 15600187950795 31098925728000 521 541 wit198).isSome = true) := ⟨by decide +kernel⟩

private lemma main198 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 521 541 2 :=
  run_sound chk198.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit199 : List (List ℕ) :=
  [[276, 273, 472, 334, 114, 295, 288, 144, 10, 6, 1, 0]]

private def chk199 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 15600187950795 31098925728000 541 569 wit199).isSome = true) := ⟨by decide +kernel⟩

private lemma main199 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 541 569 2 :=
  run_sound chk199.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit200 : List (List ℕ) :=
  [[552, 550, 416, 541, 346, 195, 439, 20, 10, 5],
  [552, 418, 350, 127, 504, 371, 112, 432, 298, 154, 290, 288, 10, 9, 6, 0],
  [528, 138, 130, 443, 360, 11, 10, 6, 1, 0]]

private def chk200 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 15600187950795 31098925728000 569 0 wit200).isSome = true) := ⟨by decide +kernel⟩

private lemma main200 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (499, 1)] 569 0 2 :=
  run_sound chk200.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit201 : List (List ℕ) :=
  []

private def chk201 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 499 499 wit201).isSome = true) := ⟨by decide +kernel⟩

private lemma main201 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 499 499 3 :=
  run_sound chk201.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit202 : List (List ℕ) :=
  []

private def chk202 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 501 503 wit202).isSome = true) := ⟨by decide +kernel⟩

private lemma main202 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 501 503 3 :=
  run_sound chk202.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit203 : List (List ℕ) :=
  [[420, 265, 263, 65, 59, 91, 41, 288, 144, 8, 9, 0],
  [526, 262, 508, 61, 50, 76, 10, 8, 9, 6]]

private def chk203 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (503, 1)] 15725239557615 31347717133824 505 541 wit203).isSome = true) := ⟨by decide +kernel⟩

private lemma main203 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (503, 1)] 505 541 2 :=
  run_sound chk203.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit204 : List (List ℕ) :=
  []

private def chk204 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (503, 1)] 15725239557615 31347717133824 541 569 wit204).isSome = true) := ⟨by decide +kernel⟩

private lemma main204 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (503, 1)] 541 569 2 :=
  run_sound chk204.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit205 : List (List ℕ) :=
  [[492, 208, 323, 336, 189, 81, 289, 10, 5, 2, 1, 0],
  [552, 548, 138, 512, 231, 434, 298, 81, 288, 10, 8, 4, 6, 0],
  [492, 523, 512, 510, 396, 117, 49, 296, 288, 144, 10, 5]]

private def chk205 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (503, 1)] 15725239557615 31347717133824 569 0 wit205).isSome = true) := ⟨by decide +kernel⟩

private lemma main205 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (503, 1)] 569 0 2 :=
  run_sound chk205.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit206 : List (List ℕ) :=
  []

private def chk206 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 503 503 wit206).isSome = true) := ⟨by decide +kernel⟩

private lemma main206 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 503 503 3 :=
  run_sound chk206.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit207 : List (List ℕ) :=
  []

private def chk207 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 505 509 wit207).isSome = true) := ⟨by decide +kernel⟩

private lemma main207 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 505 509 3 :=
  run_sound chk207.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit208 : List (List ℕ) :=
  [[552, 548, 68, 61, 28, 148, 144, 5, 4, 0]]

private def chk208 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (509, 1)] 15912816967845 31720904242560 511 547 wit208).isSome = true) := ⟨by decide +kernel⟩

private lemma main208 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (509, 1)] 511 547 2 :=
  run_sound chk208.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit209 : List (List ℕ) :=
  [[552, 490, 205, 511, 504, 119, 186, 44, 12, 3]]

private def chk209 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (509, 1)] 15912816967845 31720904242560 547 571 wit209).isSome = true) := ⟨by decide +kernel⟩

private lemma main209 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (509, 1)] 547 571 2 :=
  run_sound chk209.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit210 : List (List ℕ) :=
  [[420, 140, 349, 197, 224, 48, 294, 10, 5, 2],
  [419, 352, 508, 59, 115, 432, 296, 294, 10, 8, 9, 6]]

private def chk210 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (509, 1)] 15912816967845 31720904242560 571 0 wit210).isSome = true) := ⟨by decide +kernel⟩

private lemma main210 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1), (509, 1)] 571 0 2 :=
  run_sound chk210.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit211 : List (List ℕ) :=
  []

private def chk211 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 509 509 wit211).isSome = true) := ⟨by decide +kernel⟩

private lemma main211 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 509 509 3 :=
  run_sound chk211.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit212 : List (List ℕ) :=
  []

private def chk212 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 511 521 wit212).isSome = true) := ⟨by decide +kernel⟩

private lemma main212 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 511 521 3 :=
  run_sound chk212.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit213 : List (List ℕ) :=
  [[215, 264, 127, 437, 298, 154, 146, 11, 10, 0],
  [552, 550, 269, 408, 317, 370, 218, 298, 154, 40, 10, 4, 6, 0]]

private def chk213 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 521 523 wit213).isSome = true) := ⟨by decide +kernel⟩

private lemma main213 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 521 523 3 :=
  run_sound chk213.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit214 : List (List ℕ) :=
  [[552, 548, 408, 470, 442, 57, 180, 40, 5, 4],
  [551, 483, 452, 184, 299, 144, 11, 7, 4, 0],
  [552, 550, 484, 514, 237, 333, 325, 298, 76, 288, 5, 3]]

private def chk214 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 523 541 wit214).isSome = true) := ⟨by decide +kernel⟩

private lemma main214 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 523 541 3 :=
  run_sound chk214.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit215 : List (List ℕ) :=
  [[550, 489, 514, 197, 442, 304, 151, 288, 12, 1],
  [487, 540, 479, 172, 332, 325, 296, 292, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [552, 550, 487, 133, 320, 335, 219, 296, 42, 10, 8, 9, 1, 0]]

private def chk215 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 541 547 wit215).isSome = true) := ⟨by decide +kernel⟩

private lemma main215 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 541 547 3 :=
  run_sound chk215.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit216 : List (List ℕ) :=
  [[491, 521, 514, 476, 504, 442, 58, 298, 46, 42, 11, 8, 6, 0],
  [550, 358, 138, 400, 118, 49, 44, 75, 8, 7, 6, 0],
  [492, 488, 352, 347, 65, 504, 329, 433, 40, 288, 11, 10, 3, 0]]

private def chk216 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 31262901705 62197851456 547 0 wit216).isSome = true) := ⟨by decide +kernel⟩

private lemma main216 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (467, 1)] 547 0 3 :=
  run_sound chk216.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit217 : List (List ℕ) :=
  []

private def chk217 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 2)] 66944115 132901392 465 467 wit217).isSome = true) := ⟨by decide +kernel⟩

private lemma main217 : Ext [(3, 2), (5, 1), (7, 1), (461, 2)] 465 467 4 :=
  run_sound chk217.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit218 : List (List ℕ) :=
  []

private def chk218 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 2)] 66944115 132901392 469 473 wit218).isSome = true) := ⟨by decide +kernel⟩

private lemma main218 : Ext [(3, 2), (5, 1), (7, 1), (461, 2)] 469 473 4 :=
  run_sound chk218.down (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma a1 : Ext [(3, 2), (5, 1), (7, 1), (461, 1)] 465 473 4 :=
  ext_peel (p := 467) (E := 2) (by norm_num) (by decide) (main175) (main176) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 2) (by norm_num) (by decide) (main33) (main34) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (main2) (main3) (fun e he0 heE => by interval_cases e; exacts [main0, main1]) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main6) (main7) (fun e he0 heE => by interval_cases e; exacts [main4, main5]) (by decide))) (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main10) (main11) (fun e he0 heE => by interval_cases e; exacts [main8, main9]) (by decide)) (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main14) (main15) (fun e he0 heE => by interval_cases e; exacts [main12, main13]) (by decide)) (main16)))) (ext_split (ext_split (main17) (ext_split (main18) (main19))) (ext_split (main20) (ext_split (main21) (main22))))) (ext_split (ext_split (main23) (ext_split (main24) (main25))) (main26)), ext_split (ext_split (ext_split (main27) (ext_split (main28) (main29))) (ext_split (main30) (main31))) (main32)]) (by decide)) (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (main54) (main55) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main37) (main38) (fun e he0 heE => by interval_cases e; exacts [main35, main36]) (by decide)) (main39)) (ext_split (main40) (ext_split (main41) (main42)))) (ext_split (ext_split (main43) (main44)) (ext_split (main45) (main46)))) (ext_split (ext_split (main47) (main48)) (main49)), ext_split (ext_split (ext_split (main50) (main51)) (main52)) (main53)]) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main72) (main73) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (main56) (main57)) (ext_split (main58) (ext_split (main59) (main60)))) (ext_split (ext_split (main61) (main62)) (ext_split (main63) (main64)))) (ext_split (ext_split (main65) (main66)) (main67)), ext_split (ext_split (ext_split (main68) (main69)) (main70)) (main71)]) (by decide)))) (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main88) (main89) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (main74) (main75)) (ext_split (main76) (main77))) (ext_split (ext_split (main78) (main79)) (main80))) (ext_split (ext_split (main81) (main82)) (main83)), ext_split (ext_split (ext_split (main84) (main85)) (main86)) (main87)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main102) (main103) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main90) (ext_split (main91) (main92))) (ext_split (ext_split (main93) (main94)) (main95))) (ext_split (ext_split (main96) (main97)) (main98)), ext_split (ext_split (main99) (main100)) (main101)]) (by decide)) (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main114) (main115) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main104) (ext_split (main105) (main106))) (ext_split (main107) (main108))) (ext_split (main109) (main110)), ext_split (ext_split (main111) (main112)) (main113)]) (by decide))))) (ext_split (ext_split (ext_peel (p := 521) (E := 2) (by norm_num) (by decide) (main120) (main121) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main116) (main117)) (main118), main119]) (by decide)) (ext_split (ext_peel (p := 523) (E := 2) (by norm_num) (by decide) (main126) (main127) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main122) (main123)) (main124), main125]) (by decide)) (ext_peel (p := 541) (E := 2) (by norm_num) (by decide) (main130) (main131) (fun e he0 heE => by interval_cases e; exacts [main128, main129]) (by decide)))) (ext_split (ext_split (main132) (main133)) (main134))), ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 1) (by norm_num) (by decide) (main141) (main142) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main135) (ext_split (main136) (main137))) (ext_split (main138) (main139))) (main140)]) (by decide)) (ext_split (ext_peel (p := 487) (E := 1) (by norm_num) (by decide) (main147) (main148) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main143) (main144)) (main145)) (main146)]) (by decide)) (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main153) (main154) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main149) (main150)) (main151)) (main152)]) (by decide)))) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main159) (main160) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main155) (main156)) (main157)) (main158)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 1) (by norm_num) (by decide) (main164) (main165) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main161) (main162)) (main163)]) (by decide)) (ext_peel (p := 509) (E := 1) (by norm_num) (by decide) (main169) (main170) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main166) (main167)) (main168)]) (by decide))))) (ext_split (ext_split (main171) (ext_split (main172) (main173))) (main174))]) (by decide)

private lemma a2 : Ext [(3, 2), (5, 1), (7, 1), (461, 2)] 465 473 4 :=
  ext_peel (p := 467) (E := 1) (by norm_num) (by decide) (main217) (main218) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 1) (by norm_num) (by decide) (main183) (main184) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main177) (ext_split (main178) (main179))) (ext_split (main180) (main181))) (main182)]) (by decide)) (ext_split (ext_peel (p := 487) (E := 1) (by norm_num) (by decide) (main189) (main190) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main185) (main186)) (main187)) (main188)]) (by decide)) (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main195) (main196) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main191) (main192)) (main193)) (main194)]) (by decide)))) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main201) (main202) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main197) (main198)) (main199)) (main200)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 1) (by norm_num) (by decide) (main206) (main207) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main203) (main204)) (main205)]) (by decide)) (ext_peel (p := 509) (E := 1) (by norm_num) (by decide) (main211) (main212) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main208) (main209)) (main210)]) (by decide))))) (ext_split (ext_split (main213) (ext_split (main214) (main215))) (main216))]) (by decide)


private lemma gapAll : ∀ e, 0 < e → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(461, e)]) 465 473 4 :=
  ext_all_e (E := 2) (by norm_num) (by decide) (fun e he0 heE => by interval_cases e; exacts [a1, a2])

private lemma leafW : WCloses [(3, 2, true), (5, 1, true), (7, 1, true), (461, 1, false)] 465 473 4 (10 ^ 21) := by
  intro xs ys hU ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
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
  exact gapAll e3 ha3 ys hU hys hlen hpr hpw hlt hW hD


end Erdos470S165L461H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := Erdos470S165L461H1.leafW
