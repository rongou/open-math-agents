import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-!
Leaf Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2: no odd weird number below 10^21 with prefix 3^2*5*7*461^a and next prime in [473, 481).
Method: a kernel-checked exhaustive search over the remaining primes (abundance and size caps), with a
pseudoperfect witness or a non-deficient proper divisor at every abundant end; exponents of 461 above 2 are too big.
The divisor-sum lemmas and the complement lemma follow the box-method files of `bdolan02` (PRs 235310 and 235023).
-/

namespace Erdos470S165L461H2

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
  [[370, 358, 364, 349, 299, 296, 295, 288, 202, 200, 103, 8, 9, 3],
  [370, 358, 362, 361, 360, 346, 343, 336, 298, 250, 293, 222, 201, 193, 10, 8, 9, 3],
  [370, 358, 186, 272, 293, 288, 240, 202, 105, 5, 3, 0],
  [370, 190, 360, 346, 322, 343, 303, 224, 203, 197, 102, 5, 4, 0],
  [370, 368, 367, 182, 346, 140, 131, 289, 202, 106, 197, 194, 5, 2],
  [370, 368, 362, 360, 347, 344, 338, 301, 153, 202, 104, 11, 4, 0],
  [370, 368, 351, 176, 157, 153, 203, 199, 14, 10, 3, 0],
  [370, 188, 186, 346, 322, 307, 154, 291, 107, 201, 192, 11, 10, 6, 1, 0],
  [370, 188, 360, 346, 343, 174, 298, 203, 200, 194, 10, 8, 5, 9, 7, 4, 2, 0],
  [370, 365, 360, 348, 346, 322, 340, 298, 295, 207, 101, 15, 5, 6, 1, 0],
  [370, 365, 275, 228, 39, 14, 8, 9, 1, 0],
  [370, 185, 183, 346, 178, 162, 290, 288, 240, 101, 13, 4, 1, 0],
  [370, 189, 183, 346, 344, 340, 298, 153, 144, 13, 7, 6],
  [370, 367, 186, 346, 344, 336, 300, 146, 202, 100, 11, 7, 1, 0],
  [370, 367, 180, 308, 336, 298, 116, 288, 202, 104, 4, 3],
  [370, 355, 345, 299, 151, 107, 192, 96, 10, 8, 5, 6, 1, 0],
  [370, 364, 167, 170, 152, 291, 106, 193, 10, 8, 5, 9, 7, 4, 2, 1],
  [370, 362, 360, 180, 173, 174, 293, 203, 105, 11, 4, 0],
  [370, 366, 180, 338, 336, 155, 44, 107, 105, 192, 10, 8, 5, 9, 7, 2, 6, 0],
  [370, 186, 360, 175, 336, 119, 210, 103, 99, 10, 5, 6],
  [358, 360, 346, 177, 171, 156, 290, 199, 97, 11, 8, 9, 1, 0],
  [190, 187, 183, 324, 337, 209, 107, 104, 193, 7, 2, 0],
  [190, 187, 361, 346, 238, 168, 45, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [190, 364, 360, 142, 312, 98, 8, 7, 6, 0],
  [190, 184, 181, 342, 156, 112, 201, 193, 10, 7, 2, 1],
  [190, 362, 346, 344, 336, 215, 288, 107, 104, 100, 11, 8, 9, 3],
  [190, 366, 360, 346, 172, 336, 298, 151, 202, 106, 100, 49, 11, 6, 1, 0],
  [190, 360, 180, 340, 171, 168, 152, 148, 288, 107, 104, 100, 192, 11, 10, 4],
  [368, 366, 360, 341, 171, 168, 248, 107, 103, 102, 11, 8, 4, 1],
  [368, 183, 348, 168, 154, 220, 201, 102, 11, 2, 6, 0],
  [356, 360, 180, 236, 83, 288, 108, 99, 96, 7, 2, 1],
  [365, 184, 360, 179, 341, 172, 169, 293, 115, 200, 11, 10, 7, 2, 1, 0],
  [365, 354, 172, 337, 293, 148, 145, 144, 105, 99, 7, 0],
  [365, 360, 345, 215, 294, 196, 54, 7],
  [188, 360, 347, 163, 154, 148, 107, 197, 99, 96, 10, 9, 2, 1],
  [369, 183, 346, 169, 155, 40, 99, 10, 8, 5, 9, 7, 2, 1],
  [369, 178, 258, 148, 121, 196, 96, 10, 8, 1],
  [285, 178, 340, 171, 299, 298, 114, 101, 97, 10, 8, 5, 7, 6, 1, 0],
  [185, 360, 346, 307, 147, 196, 10, 8, 5, 9, 6, 0],
  [189, 186, 346, 172, 313, 147, 202, 101, 99, 96, 8, 9, 3, 0],
  [189, 181, 347, 142, 154, 125, 202, 21, 10, 8, 5, 9, 7, 2, 6, 0],
  [283, 308, 299, 293, 75, 99, 96, 10, 8, 5, 7, 6, 1, 0],
  [364, 349, 157, 148, 288, 203, 100, 97, 10, 8, 5, 9, 2, 1],
  [362, 181, 179, 173, 155, 62, 195, 4, 1, 0],
  [282, 314, 293, 146, 204, 196, 96, 10, 8, 6],
  [360, 344, 173, 169, 299, 293, 144, 102, 96, 10, 2, 0],
  [346, 305, 294, 202, 201, 10, 8, 5, 9, 4]]

private def chk0 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 489 499 wit0).isSome = true) := ⟨by decide +kernel⟩

private lemma main0 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 489 499 2 :=
  run_sound chk0.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit1 : List (List ℕ) :=
  [[370, 358, 361, 347, 344, 265, 153, 202, 199, 193, 10, 8, 5, 9, 7, 2, 6, 0],
  [370, 286, 360, 343, 336, 264, 202, 106, 197, 198, 192, 4, 1, 0],
  [370, 368, 367, 276, 336, 226, 20, 192, 10, 8, 5, 9, 7, 2, 1, 0],
  [370, 368, 283, 346, 344, 343, 252, 150, 200, 199, 193, 192, 5, 6, 1, 0],
  [370, 368, 360, 346, 308, 298, 293, 289, 202, 105, 192, 11, 5, 6],
  [370, 284, 346, 307, 225, 103, 192, 10, 8, 5, 2, 0],
  [370, 365, 361, 276, 338, 296, 208, 202, 106, 101, 15, 8, 3, 0],
  [370, 353, 173, 336, 312, 211, 200, 100, 8, 7, 2, 1],
  [370, 185, 360, 346, 322, 237, 214, 289, 202, 33, 5, 2],
  [370, 369, 360, 142, 298, 212, 288, 144, 199, 195, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [370, 189, 349, 259, 298, 250, 295, 147, 16, 10, 8, 9, 2, 1],
  [370, 367, 360, 346, 176, 168, 295, 288, 21, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [370, 187, 360, 336, 298, 250, 295, 123, 98, 10, 8, 5, 9, 7, 3, 0],
  [370, 184, 180, 176, 303, 39, 103, 27, 4, 1],
  [370, 362, 360, 180, 343, 337, 296, 146, 202, 58, 10, 7, 3, 0],
  [370, 186, 347, 321, 298, 250, 247, 35, 192, 96, 5, 6, 1, 0],
  [370, 360, 346, 344, 314, 296, 107, 18, 10, 2, 6, 0],
  [358, 181, 265, 290, 144, 104, 194, 192, 10, 8, 5, 9, 7, 4, 2, 0],
  [358, 347, 273, 298, 154, 147, 107, 197, 192, 11, 10, 6, 1, 0],
  [190, 187, 180, 257, 290, 107, 196, 10, 8, 2, 6, 0],
  [190, 362, 360, 178, 338, 336, 154, 294, 288, 21, 11, 10, 7, 6],
  [190, 362, 174, 156, 290, 204, 54, 5, 2, 3],
  [190, 330, 177, 171, 298, 154, 145, 202, 198, 96, 10, 7, 6, 0],
  [190, 361, 346, 175, 169, 155, 294, 240, 14, 5, 4, 3],
  [368, 362, 360, 346, 236, 155, 151, 288, 23, 11, 7, 1],
  [368, 362, 171, 226, 120, 10, 8, 5, 9, 6],
  [368, 360, 178, 172, 169, 298, 296, 107, 53, 10, 8, 0],
  [356, 360, 157, 153, 123, 198, 96, 10, 7, 3],
  [365, 184, 181, 180, 141, 296, 144, 200, 102, 11, 8, 2, 1, 0],
  [365, 366, 324, 255, 147, 202, 106, 100, 192, 24],
  [365, 360, 348, 169, 132, 147, 107, 101, 11, 8, 2, 0],
  [281, 347, 261, 71, 197, 100, 192, 10, 8, 2, 1, 0],
  [369, 360, 263, 168, 77, 120, 18, 8, 7, 1],
  [185, 183, 179, 268, 298, 296, 144, 200, 97, 11, 10, 4],
  [185, 239, 169, 298, 221, 107, 196, 97, 9, 6],
  [189, 183, 347, 92, 168, 298, 211, 106, 29, 5],
  [189, 181, 214, 144, 57, 10, 8, 9, 6, 0],
  [283, 266, 154, 147, 105, 99, 96, 10, 7, 3],
  [364, 360, 346, 166, 169, 155, 154, 288, 144, 197, 192, 96, 4, 1],
  [328, 178, 171, 148, 144, 202, 97, 96, 8, 7, 2, 1],
  [362, 360, 95, 292, 42, 97, 11, 8, 2, 1],
  [278, 341, 266, 148, 109, 26, 5, 4],
  [360, 347, 317, 299, 79, 103, 192, 10, 8, 9, 1, 0]]

private def chk1 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 499 503 wit1).isSome = true) := ⟨by decide +kernel⟩

private lemma main1 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 499 503 2 :=
  run_sound chk1.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit2 : List (List ℕ) :=
  [[370, 368, 367, 362, 346, 274, 299, 68, 288, 203, 197, 194, 13, 3],
  [370, 368, 364, 360, 348, 346, 176, 299, 296, 145, 194, 25, 6, 0],
  [370, 368, 364, 344, 319, 298, 151, 194, 10, 8, 5, 7, 2, 1],
  [370, 332, 233, 215, 62, 202, 192, 10, 8, 2, 6, 0],
  [370, 188, 347, 257, 336, 298, 77, 288, 200, 18, 8, 2],
  [370, 353, 360, 162, 296, 241, 101, 193, 11, 8, 3, 0],
  [370, 185, 360, 276, 337, 299, 152, 73, 33, 9, 6, 0],
  [370, 333, 262, 337, 296, 290, 288, 203, 8, 2],
  [370, 189, 361, 346, 161, 298, 214, 288, 120, 102, 11, 7, 3, 0],
  [370, 367, 363, 346, 343, 87, 124, 200, 196, 10, 9, 2],
  [370, 187, 360, 274, 265, 295, 288, 196, 192, 10, 5, 0],
  [370, 184, 360, 343, 336, 298, 289, 100, 192, 10, 8, 5, 7, 2, 1, 0],
  [370, 366, 180, 175, 336, 155, 206, 106, 194, 96, 7, 3],
  [370, 186, 180, 177, 168, 81, 192, 10, 8, 4],
  [370, 360, 346, 262, 229, 295, 202, 98, 10, 5, 4, 3],
  [358, 347, 175, 336, 154, 150, 98, 96, 8, 7, 2, 1],
  [286, 181, 262, 265, 148, 144, 32, 8, 7, 2, 1, 0],
  [286, 276, 174, 168, 124, 106, 192, 96, 8, 7],
  [190, 184, 179, 345, 171, 295, 288, 103, 192, 11, 8, 7, 3, 0],
  [190, 186, 179, 175, 265, 79, 103, 192, 24, 1],
  [190, 183, 180, 92, 154, 151, 120, 49, 9, 1],
  [190, 360, 348, 176, 171, 47, 288, 203, 198, 11, 10, 1],
  [368, 362, 180, 177, 336, 264, 292, 194, 4, 1],
  [368, 363, 180, 338, 155, 153, 75, 199, 25, 0],
  [368, 183, 180, 262, 336, 41, 202, 200, 11, 10, 9, 3],
  [284, 360, 180, 344, 159, 151, 288, 202, 22, 97, 10, 8, 7, 3],
  [365, 184, 360, 180, 260, 155, 297, 150, 102, 96],
  [365, 278, 169, 69, 107, 100, 96, 10, 5, 2],
  [365, 183, 298, 292, 288, 202, 193, 10, 7, 1],
  [188, 276, 298, 154, 292, 147, 58, 192, 10, 8, 5, 0],
  [369, 181, 347, 273, 168, 76, 106, 100, 97, 11, 8, 2, 6, 0],
  [185, 361, 94, 336, 298, 154, 148, 145, 107, 197, 196, 11, 4, 3],
  [189, 363, 346, 142, 297, 145, 72, 97, 10, 8, 5, 9, 7, 4, 2, 6],
  [189, 181, 346, 178, 172, 336, 41, 202, 98, 8],
  [367, 273, 168, 154, 129, 202, 201, 15, 8, 2, 6, 0],
  [364, 183, 347, 238, 298, 154, 145, 144, 197, 100, 11, 10, 9, 0],
  [352, 346, 178, 169, 154, 218, 58, 192, 10, 8, 5, 9, 4, 1],
  [184, 181, 347, 236, 298, 292, 147, 36, 192, 1],
  [184, 275, 158, 122, 99, 10, 8, 3],
  [182, 346, 178, 171, 299, 248, 106, 198, 192, 11, 10, 4, 6, 0],
  [361, 347, 178, 306, 292, 73, 105, 96, 7, 2, 1, 0]]

private def chk2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 503 509 wit2).isSome = true) := ⟨by decide +kernel⟩

private lemma main2 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 503 509 2 :=
  run_sound chk2.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit3 : List (List ℕ) :=
  [[370, 368, 362, 360, 346, 322, 321, 250, 288, 202, 200, 49, 5, 6, 1, 0],
  [370, 368, 278, 346, 337, 299, 292, 203, 194, 192, 48, 6],
  [370, 365, 182, 346, 163, 68, 288, 203, 22, 8, 4, 0],
  [370, 365, 360, 348, 173, 46, 98, 10, 8, 7, 2, 0],
  [370, 185, 346, 165, 227, 289, 202, 198, 8, 7, 6, 0],
  [370, 285, 346, 93, 298, 213, 288, 21, 192, 5],
  [370, 367, 363, 167, 303, 212, 288, 203, 199, 54, 5, 6, 1, 0],
  [370, 367, 361, 347, 341, 253, 293, 217, 100, 192, 8, 3],
  [370, 283, 346, 322, 338, 300, 147, 200, 19, 11, 9, 3],
  [370, 362, 360, 276, 253, 149, 288, 240, 202, 52, 8, 2, 6, 0],
  [370, 186, 346, 322, 163, 215, 289, 202, 106, 199, 195, 10, 5, 2],
  [370, 360, 174, 298, 154, 150, 101, 192, 8, 9],
  [358, 361, 346, 308, 336, 119, 145, 202, 105, 11],
  [334, 346, 254, 297, 35, 96],
  [190, 187, 238, 251, 147, 56, 96, 8],
  [190, 184, 360, 348, 346, 343, 298, 214, 288, 108, 194, 11, 10, 9, 1, 0],
  [190, 184, 348, 175, 298, 70, 288, 107, 101, 102, 11, 8, 7, 2, 1, 0],
  [190, 327, 174, 225, 202, 104, 10, 8, 5, 9, 4, 0],
  [368, 184, 179, 169, 298, 154, 202, 106, 57, 10, 8, 5, 2, 0],
  [368, 362, 180, 166, 336, 155, 290, 107, 199, 51, 9, 0],
  [368, 366, 269, 218, 98, 192, 10, 8, 5, 9, 2, 1],
  [368, 349, 345, 171, 227, 147, 202, 99, 10, 5],
  [356, 360, 346, 345, 296, 288, 107, 14, 7, 6],
  [332, 324, 162, 122, 99, 10, 8, 5, 6, 0],
  [365, 366, 180, 233, 298, 112, 202, 103, 193, 10, 8, 5],
  [365, 363, 346, 336, 156, 294, 103, 10, 7, 3],
  [365, 360, 167, 342, 298, 295, 202, 106, 199, 192, 10, 8, 5, 9, 4, 3],
  [281, 180, 236, 168, 224, 204, 194, 10, 8, 5, 1, 0],
  [369, 179, 341, 339, 298, 293, 148, 288, 202, 104, 192, 96, 1, 0],
  [185, 360, 311, 336, 168, 249, 288, 202, 55, 5, 2, 0],
  [189, 277, 340, 87, 293, 148, 202, 17, 96, 8, 7, 0],
  [355, 179, 341, 314, 247, 144, 201, 54, 8, 6],
  [364, 181, 263, 171, 168, 154, 205, 28, 8, 4],
  [328, 92, 168, 154, 292, 144, 197, 196, 192, 11, 10, 2, 6, 0],
  [184, 325, 88, 153, 145, 107, 22, 97, 10, 9],
  [366, 360, 159, 245, 106, 194, 5, 3],
  [351, 344, 299, 214, 37, 192, 96, 4, 1, 0],
  [349, 343, 154, 110, 106, 105, 11, 8, 9, 2],
  [449, 402, 44, 106, 292, 11, 10, 6, 1, 0]]

private def chk3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 509 521 wit3).isSome = true) := ⟨by decide +kernel⟩

private lemma main3 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 509 521 2 :=
  run_sound chk3.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit4 : List (List ℕ) :=
  [[370, 284, 360, 348, 95, 270, 296, 217, 52, 10, 4, 3],
  [370, 185, 360, 346, 322, 338, 336, 298, 250, 113, 288, 202, 106, 194, 193, 10, 7, 2, 1, 0],
  [370, 357, 346, 302, 243, 202, 197, 193, 10, 8, 6, 0],
  [370, 367, 361, 346, 166, 84, 43, 103, 48, 7, 2, 0],
  [370, 283, 346, 343, 87, 250, 243, 199, 10, 8, 5, 9, 1, 0],
  [370, 280, 344, 230, 113, 202, 33, 10, 8, 5, 2, 3],
  [370, 362, 181, 310, 253, 292, 202, 106, 199, 8, 7, 1],
  [370, 282, 344, 256, 129, 202, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [358, 360, 347, 173, 251, 151, 202, 106, 98, 10, 8, 5, 2, 0],
  [286, 351, 309, 299, 290, 288, 200, 193, 8, 2],
  [190, 184, 179, 162, 296, 123, 21, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [190, 362, 360, 347, 173, 337, 298, 110, 199, 192, 96, 9, 2, 1],
  [190, 354, 256, 226, 202, 200, 100, 192, 10, 4, 1, 0],
  [190, 325, 268, 247, 202, 17, 10, 8],
  [190, 346, 341, 223, 104, 102, 10, 8, 7, 2, 1, 0],
  [368, 328, 343, 336, 84, 148, 203, 54, 10, 8, 5, 4, 6, 0],
  [368, 186, 346, 336, 154, 206, 199, 49, 5, 2, 6, 0],
  [356, 179, 271, 298, 152, 75, 104, 192, 3, 0],
  [332, 272, 295, 288, 202, 200, 193, 10, 8, 5, 2, 0],
  [284, 360, 346, 169, 70, 121, 100, 97, 10, 8, 1, 0],
  [365, 366, 180, 94, 168, 153, 192, 11, 10, 2, 1, 0],
  [365, 183, 346, 305, 208, 200, 198, 8, 2, 1],
  [365, 181, 346, 178, 336, 168, 70, 288, 202, 199, 97, 10, 4, 0],
  [369, 279, 346, 87, 250, 203, 28, 8, 2, 1],
  [369, 181, 89, 336, 154, 145, 202, 201, 198, 48, 7, 2],
  [333, 310, 168, 125, 59, 198, 11, 8, 7, 6],
  [189, 363, 345, 47, 61, 198, 192, 96, 8, 6],
  [367, 360, 167, 85, 44, 60, 97, 10, 8, 5, 4, 3],
  [364, 277, 341, 338, 298, 128, 104, 195, 5, 6],
  [184, 181, 179, 341, 169, 155, 65, 288, 57, 192, 11, 8, 4, 0],
  [366, 180, 169, 155, 116, 202, 104, 198, 192, 96, 9, 1],
  [183, 360, 346, 267, 248, 288, 202, 197, 54, 10, 3, 0],
  [360, 178, 338, 245, 204, 15, 8, 7, 6, 0],
  [428, 491, 356, 240, 193, 298, 50, 8, 4, 3]]

private def chk4 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 521 523 wit4).isSome = true) := ⟨by decide +kernel⟩

private lemma main4 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 521 523 2 :=
  run_sound chk4.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit5 : List (List ℕ) :=
  [[370, 369, 277, 268, 298, 245, 61, 17, 192, 8, 4, 0],
  [370, 285, 276, 141, 116, 31, 10, 5, 4, 0],
  [370, 367, 360, 346, 343, 339, 68, 202, 106, 55, 192, 8, 2, 3],
  [370, 364, 360, 347, 261, 336, 248, 35, 192, 96, 8, 2, 1, 0],
  [370, 362, 360, 348, 346, 164, 336, 168, 290, 202, 104, 10, 8, 4],
  [370, 362, 95, 338, 84, 211, 103, 11, 10, 4, 6, 0],
  [370, 183, 346, 90, 124, 200, 103, 48, 6, 0],
  [334, 360, 346, 343, 336, 312, 244, 202, 104, 193, 8, 6, 1, 0],
  [286, 361, 176, 336, 251, 217, 103, 96, 9, 6],
  [190, 362, 324, 337, 298, 103, 192, 96, 10, 7, 2, 0],
  [190, 326, 305, 336, 214, 59, 194, 192, 96, 10, 8, 4],
  [190, 279, 346, 315, 208, 106, 98, 96, 4, 3],
  [190, 347, 257, 242, 35, 15, 5, 6, 1, 0],
  [368, 280, 346, 262, 336, 298, 250, 219, 100, 10, 2, 3],
  [368, 184, 324, 298, 151, 59, 194, 192, 11, 8, 9, 3],
  [368, 361, 310, 41, 202, 106, 21, 11, 10, 6, 1, 0],
  [284, 361, 179, 306, 151, 202, 104, 96, 11, 10, 2, 0],
  [284, 360, 348, 344, 336, 252, 67, 202, 58, 54, 10, 5, 1, 0],
  [365, 362, 180, 308, 336, 168, 297, 288, 107, 104, 98, 192, 11, 9, 3, 0],
  [365, 363, 180, 342, 251, 147, 59, 192, 11, 7, 3, 0],
  [365, 360, 347, 88, 152, 294, 59, 98, 10, 8, 9, 6],
  [365, 346, 308, 336, 298, 58, 96, 8, 1, 0],
  [369, 181, 167, 254, 250, 246, 106, 19, 10, 8, 5, 9, 7, 2, 6, 0],
  [357, 360, 346, 321, 130, 23, 198, 96, 2, 0],
  [285, 346, 94, 159, 145, 202, 104, 102, 11, 10, 2, 1],
  [189, 349, 89, 132, 63, 105, 10, 8, 9, 6],
  [355, 341, 85, 64, 202, 200, 102, 8, 6, 0],
  [364, 311, 266, 154, 292, 145, 202, 103, 99, 7, 2, 0],
  [184, 346, 341, 136, 149, 106, 102, 11, 9, 2],
  [363, 179, 92, 264, 294, 202, 18, 8, 4, 1],
  [181, 346, 166, 336, 292, 288, 202, 106, 55, 48, 2, 1],
  [509, 95, 208, 394, 388, 75, 294, 96, 10, 8, 3, 0]]

private def chk5 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 523 541 wit5).isSome = true) := ⟨by decide +kernel⟩

private lemma main5 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 523 541 2 :=
  run_sound chk5.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit6 : List (List ℕ) :=
  [[370, 280, 263, 83, 244, 202, 200, 196, 48, 2, 6, 0],
  [370, 361, 347, 94, 337, 220, 199, 192, 8, 2, 1, 0],
  [358, 360, 348, 346, 271, 298, 250, 111, 104, 192, 10, 8, 7, 0],
  [286, 278, 347, 319, 298, 213, 101, 192, 11, 9, 2, 1],
  [286, 282, 275, 259, 298, 116, 288, 60, 50, 10, 8, 5, 4, 3],
  [286, 360, 346, 269, 215, 290, 288, 202, 106, 11, 5, 2],
  [368, 283, 360, 346, 341, 337, 289, 200, 196, 192, 7, 1],
  [368, 328, 230, 249, 202, 200, 52, 96, 9, 3],
  [368, 362, 346, 341, 336, 71, 74, 202, 49, 8, 7, 0],
  [368, 278, 175, 298, 250, 244, 202, 106, 50, 8],
  [368, 349, 343, 336, 264, 202, 22, 49, 10, 4],
  [356, 311, 336, 251, 295, 240, 52, 10, 8, 5, 9, 7, 6, 0],
  [284, 279, 346, 256, 298, 250, 200, 50, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [284, 349, 164, 336, 251, 213, 202, 17, 11, 10, 4, 0],
  [188, 360, 180, 169, 81, 288, 202, 19, 8, 7, 2, 0],
  [281, 181, 92, 169, 250, 150, 202, 200, 98, 192, 8, 1],
  [281, 180, 272, 265, 68, 288, 202, 101, 97, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [369, 360, 346, 178, 342, 80, 202, 25, 2, 0],
  [185, 179, 232, 152, 240, 103, 193, 10, 8, 5, 9, 3],
  [189, 183, 346, 175, 155, 148, 202, 104, 192, 11, 8, 7, 3, 0],
  [189, 181, 346, 178, 160, 297, 145, 202, 22, 192, 1, 0],
  [283, 360, 238, 298, 152, 114, 99, 48, 7, 6, 1, 0],
  [364, 360, 179, 173, 155, 209, 56, 192, 3, 0],
  [184, 277, 164, 288, 144, 196, 192, 11, 1, 0],
  [278, 238, 298, 248, 145, 202, 200, 97, 10, 8, 5, 9, 7, 4, 2, 6],
  [360, 276, 306, 154, 39, 48, 4, 3]]

private def chk6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 541 547 wit6).isSome = true) := ⟨by decide +kernel⟩

private lemma main6 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 541 547 2 :=
  run_sound chk6.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit7 : List (List ℕ) :=
  [[358, 360, 276, 343, 336, 132, 203, 198, 8, 0],
  [286, 350, 346, 88, 298, 77, 201, 10, 8, 5, 9, 7, 4, 1],
  [286, 361, 95, 265, 209, 202, 55, 11, 7, 2],
  [286, 360, 347, 268, 264, 295, 288, 59, 194, 8, 9, 3],
  [190, 360, 337, 245, 73, 200, 194, 10, 5, 0],
  [368, 280, 347, 163, 83, 288, 240, 56, 195, 10, 8, 5, 9, 4, 6, 0],
  [368, 278, 347, 317, 298, 82, 241, 202, 194, 192, 10, 6],
  [368, 361, 346, 322, 336, 149, 202, 200, 194, 10, 8, 5, 7, 2, 1, 0],
  [368, 360, 180, 177, 298, 65, 202, 58, 193, 10, 7, 6, 1, 0],
  [332, 346, 274, 171, 211, 202, 53, 10, 8, 9, 2, 1],
  [284, 181, 268, 83, 145, 200, 50, 10, 8, 1],
  [188, 186, 162, 220, 53, 15, 7, 6, 1, 0],
  [188, 183, 94, 159, 206, 202, 18, 8, 4, 0],
  [281, 183, 346, 92, 336, 82, 78, 103, 97, 8, 9, 3],
  [357, 360, 91, 251, 288, 202, 58, 198, 7, 6, 1, 0],
  [333, 178, 174, 298, 248, 147, 202, 58, 198, 7, 6, 0],
  [285, 360, 88, 155, 220, 104, 10, 7, 4, 0],
  [189, 360, 347, 175, 250, 148, 202, 200, 97, 8, 4, 1],
  [367, 360, 346, 94, 336, 247, 17, 10, 8, 4],
  [367, 172, 299, 220, 202, 16, 10, 8, 9, 0],
  [280, 263, 169, 298, 149, 72, 57, 192, 11, 8, 7, 6],
  [184, 143, 248, 109, 101, 99, 11, 6],
  [354, 178, 155, 114, 9, 6],
  [360, 348, 170, 296, 104, 192, 10, 9, 6, 0],
  [286, 348, 258, 249, 203, 50, 8, 3],
  [368, 283, 360, 348, 341, 267, 247, 288, 203, 200, 193, 10, 5, 6, 1, 0],
  [368, 283, 346, 261, 298, 81, 200, 196, 11, 7, 2, 0],
  [368, 184, 346, 166, 298, 82, 78, 200, 52, 11, 10, 7, 4, 0],
  [368, 361, 180, 340, 298, 245, 288, 202, 32, 7],
  [356, 360, 262, 85, 130, 120, 50, 7],
  [284, 327, 343, 251, 242, 203, 19, 10, 9, 3],
  [284, 361, 142, 156, 240, 57, 193, 11, 8, 9, 3, 0],
  [188, 277, 310, 264, 295, 288, 59, 97, 8, 6, 1, 0],
  [365, 276, 175, 71, 289, 53, 49, 10, 8, 4, 6, 0],
  [329, 274, 90, 130, 203, 100, 8, 6, 1, 0],
  [281, 183, 346, 305, 155, 294, 192, 10, 8, 2, 6, 0],
  [285, 361, 346, 238, 336, 241, 58, 98, 10, 8, 5, 9, 3, 0],
  [189, 232, 250, 111, 104, 11, 10, 9, 1, 0],
  [367, 277, 346, 92, 87, 298, 297, 288, 59, 103, 11, 10, 7, 6],
  [367, 264, 113, 288, 105, 192, 11, 7, 2, 0],
  [364, 360, 276, 177, 336, 249, 202, 104, 2, 0],
  [280, 95, 304, 63, 14, 8, 9, 1],
  [184, 360, 343, 336, 215, 145, 106, 52, 10, 8, 5, 9, 7, 4, 2, 0],
  [183, 346, 271, 85, 242, 58, 51, 10, 8, 5],
  [360, 344, 171, 298, 224, 144, 199, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0]]

private def chk7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 547 563 wit7).isSome = true) := ⟨by decide +kernel⟩

private lemma main7 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 547 563 2 :=
  run_sound chk7.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit8 : List (List ℕ) :=
  [[368, 280, 360, 275, 93, 169, 109, 30, 9, 6],
  [368, 184, 312, 74, 202, 197, 8, 9, 3, 0],
  [368, 354, 341, 46, 288, 197, 10, 7],
  [356, 311, 306, 293, 73, 202, 54, 48, 7, 6, 1, 0],
  [284, 279, 275, 304, 83, 295, 288, 23, 194, 8, 2, 0],
  [188, 325, 343, 336, 250, 106, 193, 10, 8, 9, 3, 0],
  [188, 360, 95, 87, 250, 242, 202, 28, 8, 1],
  [353, 360, 347, 160, 47, 241, 58, 96, 2, 1],
  [281, 361, 95, 93, 248, 218, 20, 192, 11, 7, 3, 0],
  [281, 346, 262, 336, 290, 200, 194, 24, 3, 0],
  [369, 347, 161, 264, 295, 288, 50, 48, 2, 3],
  [189, 360, 346, 304, 298, 69, 203, 194, 10, 8, 5, 9, 1, 0],
  [283, 181, 346, 257, 155, 38, 100, 192, 10, 9, 6, 0],
  [283, 360, 93, 336, 83, 126, 17, 10, 8, 2],
  [364, 95, 177, 264, 117, 144, 57, 7, 2, 1],
  [184, 180, 271, 336, 84, 112, 202, 199, 49, 8, 9, 2],
  [366, 346, 345, 298, 213, 56, 99, 11, 5, 2, 6, 0],
  [282, 346, 315, 81, 103, 13, 6, 0],
  [368, 330, 93, 229, 244, 202, 199, 11, 8, 9, 3, 0],
  [368, 360, 346, 262, 336, 83, 294, 193, 10, 8, 7, 6],
  [284, 327, 89, 298, 297, 202, 58, 11, 5, 2, 6, 0],
  [188, 360, 276, 93, 229, 240, 200, 194, 12, 3],
  [365, 276, 320, 84, 151, 203, 52, 192, 11, 10, 4, 0],
  [353, 360, 88, 298, 248, 242, 203, 194, 192, 10, 8, 5, 9, 7, 4, 3],
  [281, 361, 164, 264, 43, 202, 13, 0],
  [185, 360, 307, 83, 45, 55, 24, 0],
  [285, 361, 95, 93, 83, 81, 72, 197, 10, 8, 5, 9, 7, 0],
  [285, 360, 276, 344, 46, 240, 100, 10, 8, 2, 1, 0],
  [367, 346, 178, 336, 252, 241, 34, 10, 8, 5, 9, 2],
  [328, 88, 168, 76, 288, 192, 10, 4, 6, 0],
  [280, 347, 300, 223, 202, 57, 192, 11, 6, 0],
  [362, 360, 172, 227, 145, 104, 192, 96, 4, 1],
  [282, 346, 254, 248, 107, 55, 192, 96, 8, 7, 2, 1],
  [360, 276, 165, 299, 242, 59, 100, 192, 11, 4, 1, 0],
  [239, 135, 62, 106, 194, 192, 10, 8, 5, 4, 1, 0]]

private def chk8 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 563 571 wit8).isSome = true) := ⟨by decide +kernel⟩

private lemma main8 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 563 571 2 :=
  run_sound chk8.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit9 : List (List ℕ) :=
  [[356, 360, 348, 338, 83, 115, 200, 16, 10, 3],
  [284, 361, 274, 265, 250, 216, 6, 0],
  [188, 173, 336, 290, 72, 50, 48, 5, 2, 0],
  [353, 276, 271, 336, 298, 154, 288, 240, 201, 8, 4, 1],
  [281, 282, 275, 339, 154, 288, 240, 199, 49, 10, 8, 5, 4, 0],
  [281, 360, 95, 256, 212, 288, 240, 196, 10, 8, 5, 9, 7, 1],
  [285, 351, 304, 44, 56, 193, 11, 8, 7, 2],
  [285, 360, 180, 91, 250, 241, 106, 51, 11, 7, 2, 0],
  [285, 346, 271, 298, 222, 55, 10, 8, 5, 6, 1, 0],
  [283, 277, 346, 267, 45, 201, 49, 8, 7, 2, 1, 0],
  [280, 346, 236, 119, 126, 100, 192, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [184, 346, 165, 264, 80, 78, 202, 56, 51, 10, 8, 9, 2, 1],
  [278, 348, 174, 149, 72, 103, 192, 10, 5, 3],
  [279, 269, 265, 298, 73, 104, 96, 5, 2, 0],
  [92, 71, 289, 105, 11, 8, 4, 0],
  [365, 361, 347, 272, 265, 45, 199, 192, 10, 7, 6, 0],
  [353, 95, 271, 336, 264, 151, 57, 10, 5, 0],
  [281, 349, 235, 298, 288, 51, 10, 5, 6, 0],
  [281, 360, 346, 305, 336, 83, 288, 216, 192, 96, 10, 8, 7, 6],
  [285, 279, 263, 162, 242, 72, 20, 11, 2, 0],
  [189, 360, 167, 336, 83, 219, 57, 96, 4, 1],
  [367, 183, 266, 298, 224, 72, 101, 8, 9, 2],
  [367, 360, 348, 346, 93, 87, 70, 203, 199, 192, 5, 1],
  [328, 308, 298, 248, 206, 201, 193, 10, 8, 9, 6, 0],
  [366, 344, 160, 83, 205, 20, 192, 10, 8, 5, 9, 7, 2, 0],
  [282, 142, 298, 114, 54, 48, 5, 6],
  [349, 321, 298, 75, 52, 12, 2, 0]]

private def chk9 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 571 587 wit9).isSome = true) := ⟨by decide +kernel⟩

private lemma main9 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 571 587 2 :=
  run_sound chk9.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit10 : List (List ℕ) :=
  [[369, 310, 229, 288, 202, 106, 199, 192, 96, 10, 5, 4],
  [285, 277, 95, 261, 298, 45, 58, 194, 25, 0],
  [285, 360, 322, 250, 241, 58, 100, 10, 8, 4],
  [367, 349, 93, 299, 79, 202, 58, 19, 2, 0],
  [283, 277, 95, 301, 293, 55, 97, 8],
  [187, 167, 90, 298, 80, 37, 31, 4, 6, 0],
  [352, 346, 266, 264, 248, 146, 58, 52, 192, 7],
  [282, 346, 343, 336, 299, 107, 52, 192, 11, 10, 4, 3],
  [367, 279, 95, 88, 298, 82, 242, 288, 107, 49, 7, 2, 1, 0],
  [367, 277, 346, 94, 302, 81, 73, 202, 200, 194, 192, 96, 10, 9],
  [283, 277, 346, 273, 43, 199, 51, 10, 8, 7, 3, 0],
  [328, 273, 264, 248, 242, 288, 202, 49, 10, 8, 5, 0],
  [362, 360, 348, 346, 270, 246, 203, 103, 12, 2],
  [362, 347, 266, 336, 69, 108, 194, 48, 7, 6],
  [180, 271, 248, 291, 54, 10, 8, 9],
  [283, 277, 346, 272, 270, 82, 74, 72, 56, 50, 10, 8, 5, 9, 7, 4],
  [280, 277, 274, 90, 47, 288, 58, 194, 192, 11, 10, 4, 6, 0],
  [362, 346, 94, 86, 75, 59, 56, 49, 10, 8, 9, 2],
  [282, 276, 344, 337, 83, 113, 72, 55, 49, 10, 8, 5, 2, 1],
  [327, 343, 154, 288, 202, 28, 8, 9, 1, 0],
  [280, 276, 94, 88, 336, 298, 77, 288, 59, 57, 195, 10, 8, 3],
  [366, 347, 317, 299, 81, 63, 53, 54, 5, 2, 1, 0],
  [279, 276, 92, 85, 298, 242, 203, 10, 7, 2],
  [361, 238, 215, 202, 20, 192, 10, 8, 2, 3],
  [349, 341, 299, 205, 199, 192, 11, 7, 6, 0],
  [539, 530, 276, 434, 480, 394, 78, 34, 8, 0],
  [539, 535, 491, 209, 395, 78, 298, 296, 54, 7, 2, 1]]

private def chk10 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 33874738695 67528581120 587 0 wit10).isSome = true) := ⟨by decide +kernel⟩

private lemma main10 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 1)] 587 0 2 :=
  run_sound chk10.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit11 : List (List ℕ) :=
  []

private def chk11 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 16496997744465 32886557383680 489 503 wit11).isSome = true) := ⟨by decide +kernel⟩

private lemma main11 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 489 503 2 :=
  run_sound chk11.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit12 : List (List ℕ) :=
  [[274, 273, 529, 187, 437, 196, 37, 148, 10, 8, 7, 0]]

private def chk12 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 16496997744465 32886557383680 503 521 wit12).isSome = true) := ⟨by decide +kernel⟩

private lemma main12 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 503 521 2 :=
  run_sound chk12.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit13 : List (List ℕ) :=
  [[538, 273, 229, 388, 197, 432, 298, 154, 16, 7, 2, 1],
  [538, 532, 265, 227, 216, 193, 292, 147, 11, 7, 6, 0]]

private def chk13 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 16496997744465 32886557383680 521 563 wit13).isSome = true) := ⟨by decide +kernel⟩

private lemma main13 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 521 563 2 :=
  run_sound chk13.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit14 : List (List ℕ) :=
  [[417, 528, 490, 392, 123, 346, 337, 298, 55, 288, 11, 8, 9, 2],
  [552, 536, 529, 488, 480, 348, 78, 295, 288, 10, 8, 5, 9, 6, 1, 0]]

private def chk14 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 16496997744465 32886557383680 563 0 wit14).isSome = true) := ⟨by decide +kernel⟩

private lemma main14 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (487, 2)] 563 0 2 :=
  run_sound chk14.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit15 : List (List ℕ) :=
  []

private def chk15 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 481 487 wit15).isSome = true) := ⟨by decide +kernel⟩

private lemma main15 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 481 487 3 :=
  run_sound chk15.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit16 : List (List ℕ) :=
  []

private def chk16 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 489 491 wit16).isSome = true) := ⟨by decide +kernel⟩

private lemma main16 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 489 491 3 :=
  run_sound chk16.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit17 : List (List ℕ) :=
  [[370, 334, 360, 346, 94, 298, 250, 293, 60, 192, 11, 10, 7, 6],
  [370, 368, 367, 362, 166, 299, 152, 202, 106, 192, 96, 1],
  [370, 368, 364, 360, 348, 92, 298, 293, 288, 202, 200, 199, 192, 11, 8, 2, 1, 0],
  [370, 368, 352, 346, 322, 345, 336, 215, 202, 197, 192, 10, 8, 5, 9, 7, 2, 1],
  [370, 332, 346, 260, 299, 296, 211, 59, 193, 192, 5, 2, 6, 0],
  [370, 188, 346, 322, 173, 132, 288, 202, 193, 10, 8, 5, 9, 7, 6, 0],
  [370, 353, 347, 308, 228, 289, 194, 192, 96, 10, 9, 3],
  [370, 185, 360, 347, 175, 292, 120, 193, 5, 6, 1, 0],
  [370, 333, 346, 232, 298, 249, 202, 200, 55, 7, 3, 0],
  [370, 189, 361, 237, 298, 224, 202, 31, 8, 7, 2, 1],
  [370, 367, 363, 307, 298, 79, 200, 52, 8, 6],
  [370, 187, 348, 338, 336, 312, 69, 202, 104, 18, 2, 0],
  [370, 184, 180, 235, 153, 107, 196, 11, 9, 6],
  [370, 366, 179, 343, 171, 298, 242, 105, 99, 8, 7, 0],
  [370, 186, 239, 169, 290, 203, 199, 195, 8, 3],
  [370, 360, 178, 136, 296, 148, 202, 106, 194, 192, 8, 0],
  [358, 346, 322, 91, 296, 206, 106, 194, 11, 7],
  [286, 360, 346, 322, 342, 204, 98, 8, 7, 3],
  [190, 187, 361, 92, 296, 23, 99, 96, 4, 1],
  [190, 184, 346, 344, 152, 110, 104, 11, 10, 1],
  [190, 186, 346, 345, 171, 298, 154, 150, 202, 106, 30, 9, 2, 1],
  [190, 183, 179, 257, 155, 65, 105, 96, 5, 6, 1, 0],
  [190, 360, 180, 272, 154, 147, 17, 96, 8, 7],
  [368, 362, 179, 165, 214, 145, 200, 96, 7, 1],
  [368, 363, 179, 174, 168, 121, 103, 27, 6, 0],
  [368, 183, 347, 170, 202, 106, 105, 99, 10, 9, 6, 0],
  [332, 178, 172, 169, 298, 151, 288, 144, 103, 11, 8, 7],
  [365, 184, 360, 179, 341, 270, 151, 202, 16, 5, 6, 0],
  [365, 366, 360, 172, 168, 296, 288, 144, 104, 198, 192, 11, 7, 6, 1, 0],
  [365, 361, 341, 158, 298, 40, 106, 105, 192, 11, 7, 2],
  [281, 179, 341, 336, 154, 147, 29, 10, 8, 5, 7, 6],
  [369, 181, 179, 177, 229, 292, 288, 107, 106, 98, 10, 8, 5, 9, 2, 3],
  [185, 349, 160, 153, 145, 120, 11, 10, 7, 1],
  [189, 363, 272, 298, 153, 288, 144, 197, 25, 2, 6, 0],
  [189, 181, 178, 170, 154, 219, 99, 11, 8, 3],
  [355, 180, 171, 298, 80, 202, 197, 102, 10, 2, 1, 0],
  [364, 183, 180, 87, 294, 72, 97, 96, 10, 5, 2, 0],
  [352, 344, 336, 298, 147, 203, 27, 5, 2, 3],
  [184, 181, 179, 142, 155, 293, 290, 104, 97, 11, 9, 0],
  [184, 167, 303, 293, 42, 97, 8, 7, 3, 0],
  [182, 344, 336, 155, 149, 145, 120, 5, 2, 3],
  [361, 179, 178, 340, 336, 299, 150, 106, 103, 96, 10, 4, 6, 0]]

private def chk17 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 493 503 wit17).isSome = true) := ⟨by decide +kernel⟩

private lemma main17 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 493 503 2 :=
  run_sound chk17.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit18 : List (List ℕ) :=
  [[370, 368, 367, 183, 343, 85, 151, 200, 19, 9, 6, 0],
  [370, 368, 362, 361, 346, 322, 338, 298, 46, 202, 106, 199, 193, 10, 8, 7],
  [370, 368, 362, 360, 346, 341, 339, 295, 291, 34, 11, 8, 9, 3],
  [370, 188, 360, 166, 298, 209, 288, 202, 106, 200, 192, 96, 10, 8, 5, 9, 7, 1],
  [370, 365, 361, 348, 232, 194, 193, 9, 6, 0],
  [370, 185, 360, 348, 346, 343, 298, 70, 202, 199, 102, 9, 3, 0],
  [370, 357, 346, 230, 219, 201, 7, 0],
  [370, 189, 320, 336, 298, 250, 81, 202, 106, 197, 195, 10, 2, 3],
  [370, 367, 186, 343, 337, 71, 219, 104, 10, 9, 6, 0],
  [370, 367, 346, 262, 296, 148, 202, 200, 100, 11, 8, 2],
  [370, 184, 360, 161, 336, 298, 81, 202, 105, 192, 96, 10, 4, 3],
  [370, 366, 180, 173, 336, 156, 148, 202, 106, 194, 13, 9, 1, 0],
  [370, 349, 273, 298, 296, 146, 200, 18, 8, 9, 1, 0],
  [370, 360, 346, 272, 168, 220, 192, 11, 8, 7, 1, 0],
  [358, 179, 336, 70, 288, 107, 101, 51, 6, 0],
  [286, 347, 171, 153, 288, 240, 104, 7, 6, 0],
  [190, 364, 346, 94, 336, 84, 289, 202, 106, 199, 192, 96, 10, 8, 5, 6],
  [190, 328, 268, 288, 203, 199, 193, 8, 1, 0],
  [190, 182, 176, 270, 149, 289, 202, 105, 10, 5, 1, 0],
  [190, 347, 177, 336, 298, 203, 199, 193, 5, 1],
  [368, 184, 360, 161, 298, 294, 202, 101, 98, 192, 96, 3],
  [368, 362, 175, 298, 154, 222, 197, 192, 10, 7, 3, 0],
  [368, 351, 176, 169, 298, 250, 63, 100, 192, 96, 1, 0],
  [368, 180, 178, 174, 154, 43, 201, 99, 11, 10, 4, 0],
  [356, 360, 180, 310, 336, 212, 203, 31, 10, 8, 9, 2],
  [365, 362, 180, 256, 293, 107, 22, 192, 96, 4, 6, 0],
  [365, 366, 178, 86, 297, 145, 202, 106, 15, 2, 6, 0],
  [365, 183, 139, 37, 100, 192, 10, 8, 4, 3],
  [353, 178, 172, 169, 208, 200, 10, 5, 3, 0],
  [369, 181, 179, 345, 336, 168, 293, 107, 104, 198, 11, 7, 2, 1],
  [285, 347, 341, 155, 293, 291, 202, 106, 21, 4],
  [189, 327, 169, 298, 154, 148, 202, 196, 15, 4, 1, 0],
  [189, 179, 345, 119, 35, 97, 11, 8, 9, 1],
  [283, 178, 141, 298, 130, 288, 197, 11, 10, 9, 1, 0],
  [364, 360, 346, 336, 84, 122, 34, 10, 5, 2, 1, 0],
  [328, 91, 125, 107, 105, 99, 5, 0],
  [184, 347, 233, 299, 154, 294, 60, 97, 96, 10, 8, 2, 1, 0],
  [354, 178, 270, 293, 62, 20, 96, 8, 7, 2, 1, 0],
  [351, 173, 169, 298, 80, 202, 196, 102, 8, 4, 6, 0],
  [347, 346, 340, 336, 250, 11, 8, 3],
  [533, 531, 209, 394, 202, 195, 108, 99, 10, 7, 3, 0]]

private def chk18 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 503 509 wit18).isSome = true) := ⟨by decide +kernel⟩

private lemma main18 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 503 509 2 :=
  run_sound chk18.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit19 : List (List ℕ) :=
  [[370, 368, 363, 323, 270, 130, 288, 203, 200, 196, 192, 96, 10, 5, 2, 1],
  [370, 368, 361, 346, 322, 317, 336, 288, 203, 197, 11, 1],
  [370, 365, 361, 345, 156, 243, 57, 11, 4, 1],
  [370, 281, 360, 346, 322, 336, 312, 298, 79, 202, 199, 14, 10, 5, 6, 0],
  [370, 285, 348, 162, 214, 202, 22, 13, 4, 0],
  [370, 367, 186, 346, 94, 85, 292, 203, 49, 3],
  [370, 367, 347, 139, 290, 288, 203, 103, 11, 10, 7, 3],
  [370, 331, 178, 265, 149, 288, 203, 200, 193, 96, 9, 1],
  [370, 352, 178, 337, 221, 202, 104, 10, 8, 5, 9, 7, 2, 0],
  [370, 186, 179, 172, 84, 75, 53, 10, 8, 5, 4, 0],
  [370, 360, 177, 336, 298, 153, 204, 15, 7, 0],
  [358, 176, 336, 298, 82, 288, 105, 15, 8, 6],
  [334, 348, 336, 252, 290, 202, 106, 21, 96, 6, 1, 0],
  [190, 364, 175, 251, 121, 194, 10, 1],
  [190, 362, 360, 348, 178, 253, 147, 202, 199, 192, 8, 3],
  [190, 326, 344, 336, 153, 288, 202, 32, 11, 5, 2, 0],
  [190, 366, 346, 164, 227, 66, 104, 10, 8, 5, 4, 1],
  [368, 280, 338, 168, 212, 288, 72, 10, 8, 5, 4, 0],
  [368, 282, 164, 298, 149, 101, 102, 96, 8, 6],
  [368, 186, 171, 155, 297, 147, 202, 106, 100, 5, 1, 0],
  [368, 181, 176, 336, 168, 296, 150, 202, 106, 55, 11, 0],
  [356, 179, 169, 152, 288, 202, 106, 98, 7, 3],
  [284, 230, 41, 200, 198, 11, 10, 9, 6, 0],
  [365, 184, 346, 89, 168, 297, 107, 104, 52, 7, 3, 0],
  [365, 349, 340, 251, 216, 194, 192, 5, 2, 1],
  [365, 346, 166, 169, 298, 125, 202, 103, 11, 8],
  [281, 180, 178, 172, 336, 298, 224, 201, 48, 4],
  [369, 360, 180, 172, 169, 295, 144, 104, 192, 11, 7, 1],
  [185, 360, 341, 266, 154, 148, 198, 8, 4, 1],
  [189, 183, 139, 298, 74, 105, 192, 96, 10, 5, 2, 0],
  [355, 94, 85, 69, 107, 197, 19, 0],
  [364, 276, 336, 153, 37, 196, 25, 7, 1, 0],
  [184, 183, 173, 336, 293, 76, 202, 56, 192, 10, 8, 5, 9, 7, 4, 1],
  [184, 321, 155, 242, 101, 192, 7, 2],
  [366, 346, 341, 336, 84, 241, 15, 8, 3, 0],
  [183, 269, 154, 153, 202, 197, 192, 5, 1, 0],
  [341, 336, 131, 147, 23, 14, 5, 1]]

private def chk19 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 509 521 wit19).isSome = true) := ⟨by decide +kernel⟩

private lemma main19 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 509 521 2 :=
  run_sound chk19.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit20 : List (List ℕ) :=
  [[370, 365, 278, 346, 322, 301, 245, 200, 55, 8, 7, 2],
  [370, 357, 360, 346, 343, 336, 84, 123, 197, 10, 9, 3],
  [370, 367, 278, 92, 253, 64, 202, 58, 195, 11, 8, 4, 1, 0],
  [370, 283, 348, 337, 299, 295, 66, 194, 49, 5, 1, 0],
  [370, 280, 347, 321, 298, 250, 295, 291, 58, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [370, 326, 260, 336, 84, 67, 197, 10, 4, 3],
  [370, 354, 343, 336, 264, 205, 57, 10, 8, 5, 9, 7, 4, 3],
  [370, 360, 95, 338, 119, 66, 100, 10, 8, 5, 9, 4, 1, 0],
  [286, 363, 91, 212, 203, 100, 24, 6, 1, 0],
  [286, 91, 251, 42, 57, 192, 11, 5, 4, 3],
  [190, 366, 346, 174, 298, 82, 288, 202, 200, 31, 10, 5, 4, 3],
  [190, 186, 167, 170, 298, 220, 100, 192, 96, 7, 6, 0],
  [190, 360, 276, 304, 71, 63, 101, 97, 10, 7],
  [368, 280, 347, 93, 336, 248, 144, 101, 96, 5, 2, 0],
  [368, 362, 360, 276, 316, 296, 206, 202, 101, 193, 10, 2, 1, 0],
  [368, 362, 346, 178, 159, 296, 288, 104, 102, 10, 7, 0],
  [368, 167, 265, 39, 31, 8, 7, 2, 1, 0],
  [284, 239, 336, 155, 150, 23, 11, 10, 7, 2],
  [188, 362, 180, 160, 298, 130, 288, 202, 200, 193, 10, 4],
  [365, 366, 260, 336, 155, 150, 104, 194, 11, 4, 6, 0],
  [365, 361, 298, 149, 203, 96, 10, 2, 1, 0],
  [353, 323, 313, 148, 35, 11, 9, 6],
  [329, 346, 166, 336, 154, 289, 57, 7, 2, 0],
  [357, 360, 260, 209, 106, 192, 12, 4],
  [285, 360, 346, 173, 151, 144, 53, 96, 7, 1],
  [189, 351, 177, 169, 211, 60, 100, 11, 7, 1],
  [189, 346, 265, 148, 202, 58, 51, 1],
  [364, 181, 275, 174, 249, 60, 11, 4, 1, 0],
  [184, 361, 178, 302, 224, 288, 202, 106, 199, 192, 9, 0],
  [366, 346, 339, 110, 53, 192, 96, 9, 1, 0],
  [277, 142, 298, 293, 147, 203, 192, 96, 8, 7, 1, 0],
  [453, 346, 232, 154, 43, 34, 11, 0],
  [455, 182, 250, 410, 392, 192, 100, 97, 8, 3]]

private def chk20 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 521 523 wit20).isSome = true) := ⟨by decide +kernel⟩

private lemma main20 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 521 523 2 :=
  run_sound chk20.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit21 : List (List ℕ) :=
  [[370, 285, 360, 348, 267, 242, 202, 197, 18, 5, 2, 3],
  [370, 367, 186, 319, 245, 288, 203, 16, 9, 6],
  [370, 187, 307, 299, 290, 202, 106, 201, 11, 4, 6, 0],
  [370, 362, 325, 93, 336, 296, 244, 204, 193, 11],
  [370, 282, 346, 343, 159, 218, 200, 194, 192, 11, 8, 6],
  [370, 279, 346, 304, 298, 210, 32, 11, 8, 1],
  [358, 361, 346, 92, 85, 68, 101, 192, 96, 5, 4, 0],
  [286, 361, 346, 259, 47, 288, 202, 106, 18, 10, 6, 0],
  [190, 362, 178, 87, 82, 288, 59, 100, 11, 8, 7, 1],
  [190, 363, 164, 336, 211, 202, 58, 99, 11, 3],
  [190, 361, 347, 164, 336, 250, 144, 52, 10, 8, 5, 9, 3, 0],
  [368, 187, 263, 336, 47, 288, 202, 100, 192, 2, 6, 0],
  [368, 184, 239, 171, 298, 77, 36, 97, 7, 1],
  [368, 350, 308, 336, 213, 104, 192, 96, 3, 0],
  [368, 366, 346, 343, 253, 225, 202, 26, 2, 0],
  [356, 347, 137, 83, 121, 98, 192, 10, 8, 5, 2, 3],
  [188, 350, 322, 336, 298, 214, 107, 105, 192, 10, 5, 2, 1, 0],
  [188, 366, 275, 303, 76, 104, 194, 192, 11, 1],
  [365, 186, 336, 168, 152, 288, 202, 199, 97, 10, 8, 5, 9, 4, 1, 0],
  [365, 180, 178, 265, 295, 202, 58, 97, 10, 8, 5, 0],
  [281, 181, 261, 296, 123, 101, 97, 4, 1, 0],
  [281, 180, 344, 336, 298, 293, 202, 106, 100, 96, 11, 10, 7, 6],
  [285, 360, 180, 94, 294, 202, 106, 192, 3, 0],
  [189, 282, 308, 214, 217, 103, 192, 10, 5, 2, 6, 0],
  [189, 277, 341, 168, 152, 145, 59, 100, 96, 10, 3, 0],
  [367, 167, 171, 156, 148, 288, 202, 106, 196, 10, 8, 5, 9, 7, 4, 1],
  [364, 179, 339, 244, 53, 192, 48, 1],
  [184, 360, 235, 298, 129, 107, 200, 27, 5, 2],
  [363, 341, 171, 155, 297, 73, 103, 192, 11, 7],
  [347, 229, 129, 19, 10, 3]]

private def chk21 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 523 541 wit21).isSome = true) := ⟨by decide +kernel⟩

private lemma main21 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 523 541 2 :=
  run_sound chk21.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit22 : List (List ℕ) :=
  [[370, 326, 319, 69, 240, 195, 12, 6],
  [358, 349, 91, 298, 80, 145, 195, 10, 8, 9, 2, 1],
  [286, 350, 346, 309, 336, 298, 81, 202, 106, 197, 54, 5, 6, 0],
  [286, 361, 143, 298, 245, 197, 97, 2],
  [286, 360, 347, 161, 132, 218, 197, 15, 3, 0],
  [190, 360, 348, 137, 214, 72, 54, 10, 8, 7, 2, 0],
  [368, 328, 346, 237, 298, 154, 288, 202, 194, 11, 8, 7, 2, 1],
  [368, 362, 346, 344, 342, 109, 197, 10, 6, 0],
  [368, 279, 310, 249, 202, 101, 193, 11, 10, 9],
  [368, 325, 259, 251, 81, 288, 35, 193, 10, 8, 5, 7, 2, 1],
  [356, 95, 339, 70, 120, 192, 11, 4, 6, 0],
  [284, 277, 166, 336, 252, 42, 194, 192, 96, 10, 4, 1],
  [188, 282, 346, 269, 336, 251, 291, 200, 99, 11, 1, 0],
  [188, 351, 317, 152, 288, 204, 19, 0],
  [329, 347, 169, 46, 202, 105, 49, 7, 1, 0],
  [369, 180, 172, 226, 34, 7],
  [357, 323, 90, 65, 35, 51, 8, 4, 1, 0],
  [285, 360, 180, 315, 297, 217, 100, 11, 10, 2],
  [189, 277, 178, 336, 154, 145, 58, 49, 9, 3],
  [367, 181, 346, 161, 132, 242, 101, 51, 5, 6],
  [367, 360, 177, 298, 115, 53, 192, 8, 7, 6, 1, 0],
  [328, 142, 82, 111, 55, 96, 7, 6],
  [184, 360, 179, 169, 82, 241, 202, 103, 49, 10, 2, 0],
  [278, 346, 340, 84, 211, 53, 192, 96, 10, 7, 2, 0],
  [361, 169, 298, 293, 146, 202, 22, 48, 5, 0]]

private def chk22 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 541 547 wit22).isSome = true) := ⟨by decide +kernel⟩

private lemma main22 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 541 547 2 :=
  run_sound chk22.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit23 : List (List ℕ) :=
  [[286, 362, 275, 256, 298, 79, 203, 200, 196, 8, 4, 1],
  [286, 361, 360, 93, 84, 81, 240, 53, 193, 11, 10, 9, 6, 0],
  [190, 360, 348, 257, 336, 64, 202, 106, 194, 49, 10, 9, 6, 0],
  [190, 263, 336, 221, 36, 50, 10, 5],
  [368, 187, 346, 343, 313, 295, 289, 196, 8, 1],
  [368, 326, 163, 298, 76, 72, 192, 10, 8, 5, 9, 6],
  [368, 361, 95, 271, 249, 202, 56, 192, 10, 8, 4, 3],
  [356, 324, 254, 212, 202, 56, 18, 9, 3, 0],
  [332, 180, 177, 154, 288, 105, 49, 10, 6, 0],
  [284, 360, 348, 94, 336, 251, 64, 202, 53, 49, 10, 7, 6, 0],
  [188, 361, 94, 87, 298, 292, 202, 192, 48, 3],
  [188, 346, 178, 336, 154, 202, 105, 10, 8, 5, 7, 1],
  [365, 324, 265, 247, 288, 72, 196, 2],
  [369, 360, 348, 173, 71, 288, 72, 99, 10, 8, 5, 9, 7, 3],
  [285, 346, 94, 303, 248, 114, 29, 11, 4, 1],
  [189, 361, 346, 94, 87, 298, 80, 241, 104, 98, 10, 8, 5, 9, 7, 4, 2, 3],
  [189, 180, 302, 298, 297, 109, 201, 192, 10, 4, 6, 0],
  [367, 239, 267, 298, 249, 202, 57, 97, 10, 5, 4, 3],
  [364, 181, 95, 253, 117, 59, 16, 5, 2, 3],
  [364, 360, 178, 266, 246, 194],
  [278, 180, 269, 148, 288, 202, 106, 194, 8, 1],
  [363, 180, 308, 264, 66, 197, 192, 8, 9, 3],
  [181, 302, 298, 297, 61, 103, 15, 8, 1, 0],
  [368, 331, 346, 317, 148, 196, 192, 11, 10, 0],
  [368, 352, 94, 337, 298, 250, 247, 288, 240, 196, 192, 11, 10, 3],
  [368, 280, 346, 238, 221, 203, 57, 97, 4, 3],
  [368, 278, 269, 248, 37, 192, 11, 8, 7, 6, 1, 0],
  [356, 360, 346, 272, 336, 298, 82, 219, 199, 54, 8, 2, 6, 0],
  [284, 351, 342, 298, 295, 288, 108, 194, 25, 2],
  [188, 361, 275, 338, 298, 288, 200, 196, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [188, 360, 348, 166, 85, 82, 288, 23, 193, 10, 7, 1],
  [365, 347, 340, 71, 206, 58, 99, 8, 2, 3],
  [281, 183, 267, 296, 123, 31, 4, 1],
  [281, 347, 343, 119, 246, 22, 25, 9],
  [369, 360, 95, 87, 245, 107, 98, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [189, 360, 324, 267, 211, 60, 100, 8, 7, 1],
  [355, 94, 336, 297, 107, 54, 10, 8, 5, 9, 4, 0],
  [283, 360, 263, 266, 250, 122, 52, 12, 6, 0],
  [364, 360, 142, 298, 154, 205, 98, 11, 4, 3],
  [184, 360, 95, 93, 168, 40, 103, 13, 9, 1],
  [278, 239, 86, 248, 145, 101, 54, 10, 8, 7, 4, 0],
  [330, 269, 337, 298, 151, 22, 11, 8, 7, 6]]

private def chk23 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 547 563 wit23).isSome = true) := ⟨by decide +kernel⟩

private lemma main23 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 547 563 2 :=
  run_sound chk23.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit24 : List (List ℕ) :=
  [[368, 362, 343, 336, 264, 209, 240, 49, 10, 7, 4, 0],
  [368, 366, 346, 319, 298, 70, 288, 58, 10, 5, 4, 3],
  [368, 360, 348, 338, 250, 78, 202, 106, 55, 5, 2, 0],
  [284, 351, 88, 298, 76, 72, 199, 195, 10, 8, 5, 9, 2, 1],
  [188, 181, 272, 298, 221, 202, 22, 192, 48, 5, 6, 0],
  [365, 360, 167, 266, 298, 77, 288, 72, 50, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [353, 360, 275, 319, 154, 57, 27, 9, 3, 0],
  [281, 361, 346, 233, 298, 297, 103, 10, 8, 5, 9, 7, 4, 2, 6, 3],
  [369, 95, 343, 251, 221, 202, 22, 192, 12, 2, 6, 0],
  [285, 183, 85, 248, 110, 199, 192, 96, 7, 6],
  [285, 360, 348, 346, 271, 336, 298, 61, 53, 99, 10, 8, 5, 6, 1, 0],
  [367, 348, 255, 247, 288, 203, 103, 192, 11, 10, 7, 6, 1, 0],
  [352, 346, 94, 234, 112, 202, 58, 98, 8, 7, 4, 0],
  [280, 360, 260, 85, 46, 288, 202, 200, 194, 8, 4, 3],
  [362, 360, 275, 93, 336, 223, 29, 12],
  [182, 94, 336, 249, 288, 106, 11, 10, 7, 2, 1, 0],
  [181, 346, 308, 336, 83, 76, 107, 50, 8, 4, 1, 0],
  [360, 272, 119, 73, 200, 192, 11, 5],
  [368, 360, 276, 338, 336, 82, 75, 202, 51, 10, 8, 5, 1, 0],
  [332, 346, 262, 336, 298, 82, 75, 202, 199, 18, 10, 6],
  [188, 360, 143, 87, 298, 250, 246, 50, 2, 1],
  [365, 348, 268, 299, 288, 240, 54, 11, 4, 0],
  [281, 279, 275, 91, 225, 58, 194, 192, 10, 7],
  [281, 361, 88, 264, 247, 58, 192, 96, 10, 8, 2, 3],
  [185, 263, 336, 209, 288, 202, 106, 52, 192, 10, 8, 5, 9, 7, 4, 1],
  [285, 360, 347, 88, 131, 202, 56, 193, 10, 8, 5, 7, 3, 0],
  [189, 276, 87, 83, 291, 56, 102, 0],
  [367, 279, 346, 262, 312, 242, 59, 54, 11, 10, 2, 3],
  [187, 360, 274, 158, 124, 57, 192, 10, 7, 3],
  [362, 346, 94, 88, 152, 202, 99, 10, 8, 5, 7, 3],
  [278, 347, 318, 118, 144, 192, 96, 10, 9, 3],
  [363, 238, 336, 250, 241, 202, 56, 193, 10, 9, 2, 1],
  [360, 89, 228, 123, 103, 11, 10, 0]]

private def chk24 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 563 571 wit24).isSome = true) := ⟨by decide +kernel⟩

private lemma main24 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 563 571 2 :=
  run_sound chk24.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit25 : List (List ℕ) :=
  [[284, 354, 94, 302, 250, 76, 240, 54, 48, 5, 2, 3],
  [365, 279, 94, 88, 264, 74, 203, 57, 193, 10, 2, 0],
  [353, 276, 305, 298, 68, 240, 104, 192, 11, 9, 3, 0],
  [281, 349, 305, 250, 289, 199, 97, 2],
  [281, 360, 346, 94, 85, 298, 69, 202, 102, 9, 2, 1],
  [333, 273, 336, 299, 293, 73, 58, 30, 5, 2, 1, 0],
  [189, 360, 276, 272, 162, 118, 109, 100, 24, 6, 1, 0],
  [367, 279, 94, 90, 224, 288, 53, 193, 11, 10, 2, 1],
  [367, 277, 346, 160, 250, 110, 193, 11, 7, 2],
  [352, 346, 176, 298, 78, 23, 14, 9, 3, 0],
  [278, 346, 176, 336, 298, 77, 202, 58, 97, 10, 6, 0],
  [282, 239, 90, 119, 75, 202, 58, 51, 6, 0],
  [361, 346, 178, 267, 298, 130, 240, 34, 96, 11, 8, 4],
  [274, 443, 439, 480, 317, 298, 296, 54, 10, 8, 4, 3],
  [353, 275, 89, 337, 298, 288, 203, 52, 192, 10, 8, 5, 9, 2],
  [281, 349, 269, 301, 68, 240, 200, 52, 192, 12, 2, 0],
  [357, 346, 272, 270, 83, 117, 55, 192, 11, 5],
  [285, 279, 95, 271, 264, 75, 202, 58, 15, 7, 3, 0],
  [189, 360, 273, 336, 252, 74, 59, 101, 192, 11, 8, 7, 4, 0],
  [367, 360, 348, 87, 155, 74, 203, 195, 8, 6],
  [331, 274, 85, 298, 124, 202, 50, 11, 10, 7, 2, 1],
  [283, 360, 275, 261, 336, 80, 36, 97, 9, 6],
  [362, 143, 87, 298, 248, 78, 202, 56, 192, 10, 8, 5],
  [181, 344, 266, 252, 63, 55, 13, 7, 6, 0],
  [276, 176, 336, 248, 36, 192, 48, 7, 2, 0]]

private def chk25 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 571 587 wit25).isSome = true) := ⟨by decide +kernel⟩

private lemma main25 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 571 587 2 :=
  run_sound chk25.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit26 : List (List ℕ) :=
  [[285, 325, 177, 250, 291, 21, 48, 6],
  [367, 279, 275, 264, 293, 240, 200, 195, 9, 0],
  [367, 325, 271, 264, 77, 73, 31, 10, 8, 5, 7, 3],
  [283, 277, 346, 266, 336, 77, 288, 203, 193, 5, 2, 1],
  [328, 346, 260, 336, 251, 213, 101, 192, 11, 10, 2, 1],
  [184, 94, 132, 63, 33, 192, 10, 3],
  [362, 276, 271, 336, 83, 247, 288, 202, 200, 52, 10, 8, 5, 9, 7, 4, 2, 3],
  [276, 320, 264, 67, 58, 194, 48, 8, 1, 0],
  [355, 346, 271, 264, 247, 288, 203, 197, 49, 10, 8, 2],
  [283, 277, 274, 88, 336, 247, 241, 200, 52, 192, 12, 2, 6, 0],
  [328, 336, 252, 37, 55, 48, 8, 9],
  [362, 95, 270, 116, 202, 200, 100, 7, 6, 0],
  [282, 276, 308, 336, 43, 55, 192, 10, 5, 4],
  [351, 318, 242, 203, 52, 192, 96, 10, 5, 0],
  [280, 277, 272, 80, 202, 50, 10, 8, 9, 6],
  [362, 274, 230, 74, 240, 199, 49, 10, 7, 0],
  [279, 347, 255, 64, 192, 8, 2, 3],
  [360, 95, 141, 119, 75, 21, 48, 8, 2, 3],
  [539, 283, 456, 441, 83, 249, 72, 56, 10, 8, 5, 9, 7, 2],
  [539, 188, 371, 410, 388, 298, 56, 8],
  [366, 275, 141, 82, 73, 202, 200, 51, 12, 4],
  [349, 266, 298, 248, 74, 72, 19, 10, 8, 5, 9, 4],
  [467, 537, 179, 90, 83, 242, 384, 107, 51, 5, 2, 0],
  [503, 376, 528, 442, 367, 432, 344, 73, 298, 58, 50, 11, 8, 2, 1, 0]]

private def chk26 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 34152970635 68082094080 587 0 wit26).isSome = true) := ⟨by decide +kernel⟩

private lemma main26 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 1)] 587 0 2 :=
  run_sound chk26.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit27 : List (List ℕ) :=
  [[274, 139, 250, 249, 385, 79, 298, 146, 10, 8, 5, 9, 4, 1]]

private def chk27 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 16769108581785 33428446571520 493 509 wit27).isSome = true) := ⟨by decide +kernel⟩

private lemma main27 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 493 509 2 :=
  run_sound chk27.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit28 : List (List ℕ) :=
  [[539, 501, 359, 222, 155, 292, 147, 11, 8, 7, 6, 0]]

private def chk28 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 16769108581785 33428446571520 509 523 wit28).isSome = true) := ⟨by decide +kernel⟩

private lemma main28 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 509 523 2 :=
  run_sound chk28.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit29 : List (List ℕ) :=
  [[415, 264, 389, 348, 97, 53, 288, 11, 10, 7]]

private def chk29 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 16769108581785 33428446571520 523 563 wit29).isSome = true) := ⟨by decide +kernel⟩

private lemma main29 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 523 563 2 :=
  run_sound chk29.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit30 : List (List ℕ) :=
  [[263, 270, 391, 200, 432, 298, 58, 290, 288, 10, 8, 5, 9, 7, 1, 0],
  [552, 142, 490, 327, 100, 432, 298, 152, 288, 144, 2, 0],
  [552, 415, 528, 372, 390, 106, 102, 293, 10, 5, 6, 0]]

private def chk30 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 16769108581785 33428446571520 563 0 wit30).isSome = true) := ⟨by decide +kernel⟩

private lemma main30 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (491, 2)] 563 0 2 :=
  run_sound chk30.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit31 : List (List ℕ) :=
  []

private def chk31 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 491 491 wit31).isSome = true) := ⟨by decide +kernel⟩

private lemma main31 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 491 491 3 :=
  run_sound chk31.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit32 : List (List ℕ) :=
  []

private def chk32 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 493 499 wit32).isSome = true) := ⟨by decide +kernel⟩

private lemma main32 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 493 499 3 :=
  run_sound chk32.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit33 : List (List ℕ) :=
  [[370, 368, 364, 360, 341, 174, 288, 202, 197, 14, 10, 3],
  [370, 368, 349, 341, 84, 289, 202, 32, 192, 96, 7, 2, 1, 0],
  [370, 368, 347, 166, 336, 71, 288, 202, 196, 13, 4, 3],
  [370, 365, 346, 142, 336, 132, 289, 144, 195, 11, 8, 6],
  [370, 185, 360, 239, 266, 295, 123, 102, 10, 4, 1, 0],
  [370, 189, 360, 340, 336, 298, 214, 202, 196, 192, 4, 1],
  [370, 367, 361, 346, 322, 338, 336, 300, 291, 100, 10, 8, 7, 0],
  [370, 187, 360, 348, 319, 299, 153, 203, 103, 11, 10, 0],
  [370, 187, 346, 165, 228, 43, 203, 195, 10, 8, 5, 7, 2, 0],
  [370, 362, 349, 237, 298, 250, 223, 106, 194, 8, 9, 3],
  [370, 361, 346, 142, 336, 312, 298, 206, 32, 11, 7, 1],
  [358, 181, 336, 47, 147, 200, 16, 7, 2, 0],
  [334, 360, 143, 226, 289, 202, 106, 196, 96, 8, 7, 3],
  [286, 323, 170, 67, 15, 5, 2, 3],
  [190, 184, 348, 231, 44, 202, 200, 196, 11, 7, 2, 1],
  [190, 326, 344, 338, 336, 214, 107, 196, 11, 8, 2, 0],
  [190, 186, 347, 160, 298, 296, 146, 203, 105, 97, 5, 2],
  [190, 327, 172, 336, 47, 150, 104, 98, 96, 8, 7, 3],
  [368, 362, 360, 324, 138, 297, 202, 195, 2, 0],
  [368, 183, 178, 336, 132, 145, 202, 199, 193, 10, 7, 6, 1, 0],
  [368, 181, 310, 336, 214, 288, 202, 106, 16, 7, 6, 0],
  [356, 360, 324, 339, 296, 202, 199, 10, 8, 7, 1, 0],
  [332, 346, 172, 336, 299, 151, 144, 200, 198, 10, 8, 4, 1, 0],
  [365, 362, 346, 178, 172, 336, 298, 44, 202, 200, 194, 11, 10, 7, 6, 0],
  [365, 366, 360, 321, 336, 151, 288, 144, 99, 24, 6, 0],
  [365, 346, 304, 297, 75, 99, 10, 8, 5, 9, 7, 4, 2, 6],
  [329, 360, 320, 336, 298, 37, 100, 10, 8, 7, 2, 1],
  [369, 183, 179, 341, 171, 155, 292, 202, 26, 7, 6, 0],
  [357, 346, 236, 336, 148, 288, 35, 198, 96, 10, 4, 1],
  [189, 363, 230, 154, 112, 106, 98, 10, 8, 5, 7, 2, 1, 0],
  [189, 311, 226, 144, 100, 97, 10, 8, 3, 0],
  [364, 181, 347, 341, 298, 297, 39, 32, 192, 10, 8, 5, 9, 6],
  [184, 183, 179, 260, 298, 223, 202, 106, 196, 97, 10, 5, 2, 3],
  [184, 179, 341, 234, 298, 223, 144, 34, 192, 96, 9, 0],
  [354, 172, 155, 223, 107, 106, 26, 8, 2, 3],
  [327, 91, 125, 144, 32, 192, 24, 2, 1, 0],
  [179, 261, 298, 146, 202, 103, 24, 4]]

private def chk33 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 501 509 wit33).isSome = true) := ⟨by decide +kernel⟩

private lemma main33 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 501 509 2 :=
  run_sound chk33.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit34 : List (List ℕ) :=
  [[370, 332, 348, 338, 336, 298, 295, 291, 203, 11, 8, 4, 1, 0],
  [370, 188, 360, 346, 322, 341, 336, 293, 288, 36, 198, 8, 6, 0],
  [370, 185, 346, 307, 298, 296, 288, 35, 193, 8, 1, 0],
  [370, 333, 346, 344, 259, 82, 202, 106, 104, 193, 192, 7, 2, 0],
  [370, 367, 360, 348, 346, 88, 291, 202, 106, 196, 192, 10, 8, 6],
  [370, 187, 346, 322, 340, 82, 288, 201, 192, 10, 8, 5, 9, 7, 2, 1],
  [370, 184, 321, 299, 126, 200, 26, 10, 2, 0],
  [370, 362, 360, 346, 322, 231, 296, 39, 31, 8, 4, 0],
  [370, 363, 344, 160, 298, 220, 199, 192, 96, 5, 4, 0],
  [358, 179, 336, 298, 46, 59, 195, 9, 6, 0],
  [286, 360, 143, 169, 154, 39, 199, 99, 10, 8, 5, 9, 4, 3],
  [190, 362, 360, 180, 236, 132, 64, 202, 194, 10, 9, 0],
  [190, 362, 179, 338, 152, 217, 104, 30, 9, 3],
  [190, 186, 346, 163, 44, 72, 102, 10, 8, 5, 2, 1],
  [190, 360, 347, 170, 130, 289, 202, 200, 100, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [368, 352, 344, 132, 218, 202, 56, 10, 9, 3],
  [368, 184, 360, 180, 344, 336, 47, 222, 105, 192],
  [368, 183, 167, 337, 77, 104, 97, 8, 9, 1],
  [332, 360, 180, 343, 336, 132, 146, 288, 104, 194, 8, 4, 1, 0],
  [332, 346, 344, 171, 298, 224, 288, 203, 9, 2],
  [365, 184, 257, 124, 202, 106, 199, 192, 11, 5, 4, 0],
  [365, 330, 178, 172, 336, 155, 297, 147, 203, 103, 97, 5, 2, 0],
  [365, 181, 179, 175, 156, 64, 201, 102, 11, 3],
  [365, 360, 346, 177, 313, 297, 63, 193, 10, 8, 5, 6],
  [369, 183, 268, 151, 205, 197, 192, 10, 8, 5, 2, 3],
  [369, 276, 336, 226, 288, 202, 106, 21, 11, 10, 4, 1],
  [285, 167, 132, 218, 106, 55, 2, 1],
  [189, 183, 179, 257, 132, 76, 199, 192, 10, 7, 4, 0],
  [367, 346, 172, 217, 103, 5],
  [364, 360, 239, 154, 148, 144, 104, 100, 96, 8, 1, 0],
  [184, 360, 346, 141, 47, 210, 106, 199, 10, 8, 5, 9, 7, 1],
  [282, 341, 303, 129, 202, 106, 198, 192, 11, 10, 4, 3],
  [183, 340, 312, 145, 196, 30, 10, 6, 1, 0],
  [371, 513, 486, 168, 113, 105, 5, 1],
  [552, 260, 528, 480, 202, 43, 97, 11, 10, 4, 6, 0]]

private def chk34 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 509 521 wit34).isSome = true) := ⟨by decide +kernel⟩

private lemma main34 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 509 521 2 :=
  run_sound chk34.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit35 : List (List ℕ) :=
  [[370, 353, 311, 254, 298, 295, 205, 29, 192, 10, 5, 2, 6, 0],
  [370, 367, 279, 93, 132, 290, 37, 197, 192, 10, 8, 5, 4, 3],
  [370, 331, 274, 298, 247, 200, 199, 193, 10, 8, 5, 9, 7, 0],
  [370, 362, 360, 257, 298, 296, 63, 201, 2, 3],
  [370, 279, 164, 336, 298, 46, 289, 202, 103, 192, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1],
  [358, 361, 343, 336, 312, 298, 122, 57, 192, 10, 8, 2, 6, 0],
  [358, 360, 346, 343, 218, 202, 104, 192, 10, 8, 5, 7, 4, 0],
  [334, 340, 70, 203, 199, 30, 2, 0],
  [190, 186, 143, 302, 298, 295, 288, 202, 106, 101, 193, 24, 4, 0],
  [190, 360, 180, 309, 299, 69, 58, 193, 8, 9, 1, 0],
  [368, 364, 239, 230, 149, 61, 101, 15, 5, 2, 6, 0],
  [368, 328, 176, 298, 250, 290, 105, 8, 7, 6, 1, 0],
  [368, 362, 238, 337, 47, 42, 101, 10, 8, 5, 7, 3],
  [368, 279, 92, 156, 146, 202, 97, 10],
  [368, 360, 346, 322, 338, 131, 218, 202, 199, 97, 8, 7, 1, 0],
  [356, 181, 237, 228, 292, 202, 106, 52, 11, 1],
  [188, 278, 91, 250, 288, 34, 4, 0],
  [188, 360, 179, 93, 227, 112, 202, 106, 194, 24, 4, 1],
  [188, 346, 177, 119, 109, 105, 96, 2, 1, 0],
  [329, 360, 233, 155, 64, 193, 8, 4, 1, 0],
  [369, 183, 229, 40, 200, 99, 96, 8, 4, 0],
  [357, 180, 176, 174, 83, 203, 99, 96, 8, 9],
  [333, 180, 320, 156, 246, 32, 96, 8, 2, 3],
  [189, 360, 346, 94, 157, 211, 36, 192, 11, 5, 4, 3],
  [367, 360, 180, 341, 342, 298, 212, 53, 192, 10, 8, 4, 6, 0],
  [283, 167, 132, 147, 106, 199],
  [187, 341, 87, 116, 104, 28, 7, 6],
  [278, 178, 303, 118, 107, 201, 8, 2, 1, 0],
  [183, 310, 156, 288, 144, 100, 192, 96, 5, 1]]

private def chk35 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 521 523 wit35).isSome = true) := ⟨by decide +kernel⟩

private lemma main35 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 521 523 2 :=
  run_sound chk35.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit36 : List (List ℕ) :=
  [[370, 367, 360, 348, 346, 94, 168, 246, 202, 197, 195, 11, 8, 7, 2, 1],
  [370, 364, 360, 348, 95, 336, 312, 293, 199, 102, 8, 0],
  [370, 278, 338, 336, 299, 247, 106, 25, 5, 6],
  [370, 360, 348, 346, 322, 86, 125, 203, 197, 192, 8, 9],
  [358, 276, 235, 299, 213, 58, 193, 8, 4, 3],
  [334, 361, 178, 119, 288, 240, 104, 193, 11, 8, 7, 2, 1, 0],
  [286, 360, 348, 346, 142, 133, 221, 107, 31, 10, 8, 5, 7, 6, 1, 0],
  [190, 361, 276, 299, 146, 202, 199, 193, 10, 8, 5, 0],
  [368, 187, 360, 348, 165, 298, 296, 288, 197, 192, 48, 6],
  [368, 280, 346, 229, 149, 288, 240, 105, 192, 10, 8, 5, 4, 0],
  [368, 184, 346, 176, 229, 151, 202, 200, 194, 12, 2, 0],
  [368, 366, 261, 298, 154, 145, 103, 192, 11, 10, 2, 3],
  [368, 181, 344, 47, 206, 106, 100, 10, 8, 5, 3, 0],
  [356, 360, 347, 316, 155, 40, 202, 100, 192, 4],
  [356, 178, 226, 217, 53, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [188, 186, 180, 338, 252, 40, 202, 22, 192, 12, 6, 0],
  [353, 360, 346, 262, 298, 148, 144, 100, 192, 96, 10, 0],
  [353, 253, 211, 107, 57, 192, 10, 8],
  [281, 180, 94, 169, 298, 288, 107, 54, 2, 3],
  [369, 360, 346, 238, 336, 298, 247, 202, 106, 103, 97, 7, 2, 0],
  [333, 268, 128, 288, 107, 105, 49, 7, 1, 0],
  [285, 178, 160, 214, 288, 204, 194, 192, 8, 1],
  [367, 181, 166, 336, 84, 288, 107, 196, 192, 4, 6, 0],
  [355, 167, 336, 168, 249, 202, 200, 99, 8, 9],
  [364, 360, 276, 302, 152, 150, 23, 97, 8, 3],
  [184, 360, 348, 170, 152, 206, 57, 11, 5, 1],
  [182, 345, 85, 207, 10, 8, 5, 9, 7, 4, 2, 6],
  [360, 346, 341, 318, 247, 202, 100, 192, 11, 8, 7, 2, 1, 0]]

private def chk36 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 523 541 wit36).isSome = true) := ⟨by decide +kernel⟩

private lemma main36 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 523 541 2 :=
  run_sound chk36.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit37 : List (List ℕ) :=
  [[358, 349, 269, 298, 296, 244, 200, 196, 5, 2],
  [286, 363, 91, 168, 114, 200, 196, 192, 96, 10, 8, 9, 1, 0],
  [190, 349, 341, 46, 204, 100, 10, 8, 6, 0],
  [368, 355, 346, 92, 336, 248, 219, 197, 192, 96, 10, 8, 5, 9, 2, 1],
  [368, 283, 180, 271, 298, 46, 202, 50, 10, 8, 5, 3],
  [368, 280, 347, 338, 300, 63, 194, 192, 5, 3],
  [368, 351, 269, 336, 298, 249, 56, 192, 10, 2, 6, 0],
  [356, 360, 348, 346, 269, 252, 242, 202, 106, 33, 192, 5, 3, 0],
  [284, 279, 141, 312, 290, 240, 98, 11, 8, 7, 2, 1],
  [284, 277, 94, 296, 204, 54, 10, 8, 5, 9, 7, 2, 1, 0],
  [188, 361, 180, 270, 298, 295, 202, 106, 196, 11, 10, 2],
  [365, 360, 324, 338, 298, 70, 109, 105, 96, 8],
  [353, 263, 87, 69, 202, 106, 195, 5, 4, 3],
  [329, 180, 271, 119, 63, 199, 193, 11, 1, 0],
  [185, 263, 174, 129, 108, 28, 10, 6],
  [189, 360, 176, 171, 118, 37, 33, 96, 4, 1],
  [367, 183, 346, 273, 336, 290, 101, 193, 10, 8, 5, 9, 3, 0],
  [367, 360, 257, 336, 46, 145, 56, 25, 2, 1],
  [283, 173, 226, 202, 106, 52, 48, 4, 6, 0],
  [328, 261, 298, 218, 56, 192, 11, 10, 4, 3],
  [184, 181, 175, 336, 299, 148, 288, 202, 101, 97, 10, 8, 5, 7, 1, 0],
  [327, 142, 336, 298, 65, 202, 25, 5, 3, 0],
  [181, 178, 160, 298, 130, 288, 107, 103, 192, 11, 7, 6, 1, 0]]

private def chk37 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 541 547 wit37).isSome = true) := ⟨by decide +kernel⟩

private lemma main37 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 541 547 2 :=
  run_sound chk37.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit38 : List (List ℕ) :=
  [[286, 344, 336, 312, 209, 35, 50, 10, 8, 5, 3, 0],
  [368, 331, 347, 338, 156, 290, 202, 106, 105, 10, 8, 9, 2, 1],
  [368, 352, 322, 298, 68, 288, 203, 199, 192, 11, 8, 9],
  [368, 280, 346, 299, 78, 58, 26, 10, 5, 0],
  [368, 182, 346, 142, 336, 47, 218, 200, 50, 3],
  [356, 360, 346, 142, 264, 242, 36, 16, 8, 7, 3, 0],
  [284, 183, 259, 251, 288, 202, 106, 30, 5, 4],
  [188, 361, 323, 133, 219, 199, 10, 8, 5, 9, 2, 3],
  [188, 360, 348, 346, 85, 70, 217, 197, 192, 11, 7, 6],
  [365, 347, 269, 215, 144, 10, 8, 5, 9, 7, 4, 1],
  [281, 361, 344, 171, 206, 16, 8, 9],
  [281, 161, 336, 298, 150, 101, 13, 4],
  [369, 360, 143, 255, 224, 61, 57, 192, 96, 8, 7, 6],
  [189, 360, 348, 235, 227, 76, 101, 192, 96, 2, 1, 0],
  [355, 262, 85, 248, 147, 202, 200, 10, 8, 0],
  [283, 360, 346, 345, 300, 64, 34, 192, 96, 10, 8, 6],
  [364, 360, 310, 252, 222, 200, 97, 10, 7, 2],
  [184, 360, 179, 170, 125, 106, 98, 192, 10, 8, 5, 9, 7, 0],
  [278, 143, 254, 148, 100, 10, 8, 7, 3, 0],
  [330, 346, 172, 336, 211, 203, 194, 192, 10, 8, 9, 6],
  [368, 362, 360, 179, 264, 288, 36, 196, 7, 2, 1, 0],
  [368, 363, 320, 336, 84, 81, 288, 202, 34, 192, 4, 3],
  [368, 361, 346, 308, 336, 312, 288, 202, 50, 11, 8, 7, 1, 0],
  [356, 346, 322, 84, 249, 60, 193, 11, 8, 2, 1, 0],
  [284, 346, 344, 267, 226, 289, 32, 11, 10, 6],
  [365, 277, 338, 168, 63, 200, 50, 24, 2, 3],
  [329, 360, 340, 298, 44, 59, 52, 192, 10, 8, 9, 1],
  [281, 361, 347, 317, 312, 220, 59, 57, 11, 7],
  [369, 360, 346, 253, 68, 21, 12, 2],
  [285, 277, 140, 336, 298, 226, 103, 10, 7, 3],
  [189, 181, 305, 336, 298, 211, 53, 97, 8, 7, 4, 0],
  [189, 276, 309, 168, 242, 240, 51, 10, 8, 0],
  [283, 347, 230, 298, 68, 288, 29, 5, 1, 0],
  [184, 164, 252, 148, 202, 104, 192, 11, 8, 7, 3, 0],
  [362, 167, 265, 80, 59, 98, 10, 5, 3, 0],
  [330, 346, 336, 298, 221, 288, 59, 199, 192, 11, 1, 0],
  [277, 305, 47, 206, 202, 101, 10, 8, 5, 7]]

private def chk38 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 547 563 wit38).isSome = true) := ⟨by decide +kernel⟩

private lemma main38 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 547 563 2 :=
  run_sound chk38.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit39 : List (List ℕ) :=
  [[356, 360, 324, 232, 298, 248, 73, 197, 51, 10, 2, 0],
  [356, 94, 306, 288, 202, 106, 14, 8, 4, 1],
  [284, 361, 324, 265, 226, 288, 200, 8, 7, 3],
  [365, 360, 324, 316, 213, 202, 58, 51, 10, 8, 5, 2, 6, 0],
  [329, 346, 94, 314, 248, 78, 53, 193, 10, 8, 5, 9, 7, 4, 2, 6, 1, 0],
  [281, 310, 87, 298, 82, 66, 199, 195, 10, 8, 9, 3],
  [369, 95, 266, 251, 291, 202, 200, 31, 10, 8, 3, 0],
  [285, 360, 348, 165, 45, 34, 2, 0],
  [367, 363, 83, 115, 202, 200, 196, 10, 8, 5, 9, 6, 1, 0],
  [367, 360, 324, 315, 82, 22, 12, 1],
  [367, 346, 274, 303, 296, 75, 199, 51, 10, 8, 9, 3],
  [280, 346, 169, 209, 202, 104, 48, 4, 6, 0],
  [186, 346, 92, 336, 131, 147, 20, 11, 8, 4, 6, 0],
  [183, 346, 308, 157, 120, 28, 9, 3],
  [360, 94, 267, 76, 72, 194, 8, 7, 3, 0],
  [284, 279, 346, 93, 336, 299, 211, 56, 193, 11, 10, 4],
  [365, 363, 269, 265, 296, 291, 53, 49, 10, 1],
  [281, 363, 89, 336, 248, 240, 26, 8, 7, 6, 1, 0],
  [281, 273, 85, 298, 247, 202, 2, 0],
  [285, 361, 346, 93, 336, 251, 45, 60, 52, 192, 10, 8, 7, 6, 1, 0],
  [285, 360, 347, 251, 41, 11, 10, 7],
  [367, 279, 274, 138, 248, 59, 100, 10, 8, 5, 9, 7, 2, 1],
  [355, 346, 94, 168, 240, 20, 10, 9, 6, 0],
  [283, 143, 302, 298, 128, 288, 55, 192, 10, 8, 9, 0],
  [187, 346, 320, 73, 200, 51, 10, 5, 1, 0],
  [366, 257, 44, 72, 102, 8, 7, 6],
  [503, 445, 161, 394, 392, 23, 18, 8, 2, 0],
  [276, 188, 528, 252, 208, 200, 198, 58, 48, 5, 4, 3],
  [365, 361, 346, 269, 228, 291, 53, 10, 8, 1],
  [281, 361, 346, 274, 336, 312, 241, 202, 21, 5, 2, 3],
  [357, 360, 141, 298, 293, 288, 36, 194, 192, 96, 8, 0],
  [285, 360, 275, 139, 46, 53, 192, 10, 8, 5, 9, 7, 4, 2],
  [189, 360, 346, 142, 336, 251, 74, 55, 192, 7],
  [367, 277, 271, 336, 298, 68, 288, 59, 28, 2, 1, 0],
  [283, 360, 276, 160, 70, 288, 204, 193, 10, 8, 5, 9, 7, 6],
  [187, 91, 119, 242, 200, 102, 9, 1],
  [328, 346, 308, 300, 211, 202, 33, 96, 9, 2],
  [186, 262, 298, 242, 200, 50, 11, 8, 4, 3],
  [357, 347, 272, 313, 244, 202, 31, 10, 7, 0],
  [285, 360, 143, 169, 290, 23, 10, 8, 5, 9, 7, 3],
  [367, 361, 275, 170, 298, 240, 57, 193, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [367, 360, 324, 268, 298, 149, 240, 56, 51, 8, 7, 1],
  [283, 360, 346, 274, 300, 205, 199, 192, 10, 8, 5, 7, 4, 0],
  [280, 360, 179, 87, 298, 248, 242, 54, 10, 8, 5, 4, 1, 0],
  [362, 360, 95, 316, 47, 242, 57, 192, 96, 8, 3, 0],
  [350, 346, 271, 336, 47, 218, 53, 192, 96, 5, 3, 0],
  [86, 224, 72, 199, 193, 11, 8, 7, 2, 0]]

private def chk39 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 563 587 wit39).isSome = true) := ⟨by decide +kernel⟩

private lemma main39 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 563 587 2 :=
  run_sound chk39.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit40 : List (List ℕ) :=
  [[355, 347, 316, 73, 202, 50, 10, 8, 5, 9, 1, 0],
  [364, 360, 298, 293, 73, 200, 54, 11, 8, 7],
  [328, 179, 231, 291, 200, 14, 5, 1],
  [362, 311, 270, 251, 77, 202, 53, 18, 6, 0],
  [351, 344, 299, 81, 288, 196, 11, 7, 4, 0],
  [360, 276, 317, 336, 71, 217, 199, 195, 8, 2],
  [346, 94, 135, 297, 197, 25, 5, 2, 1, 0],
  [362, 360, 348, 271, 253, 292, 240, 29, 11, 10, 7, 1],
  [362, 346, 262, 336, 80, 241, 20, 11, 10, 2, 1, 0],
  [327, 336, 252, 37, 55, 192, 11, 5],
  [539, 465, 528, 178, 264, 44, 384, 202, 106, 10, 8, 5],
  [276, 376, 485, 395, 338, 59, 289, 10, 2, 3],
  [279, 323, 342, 248, 72, 53, 193, 8, 7, 1],
  [455, 505, 489, 84, 202, 58, 193, 0],
  [467, 375, 443, 366, 82, 74, 108, 288, 10, 8, 4, 1]]

private def chk40 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 34709434515 69189120000 587 0 wit40).isSome = true) := ⟨by decide +kernel⟩

private lemma main40 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 1)] 587 0 2 :=
  run_sound chk40.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit41 : List (List ℕ) :=
  [[552, 142, 490, 392, 203, 201, 432, 56, 144, 5, 2, 1]]

private def chk41 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 2)] 17320007822985 34525509258240 501 523 wit41).isSome = true) := ⟨by decide +kernel⟩

private lemma main41 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 2)] 501 523 2 :=
  run_sound chk41.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit42 : List (List ℕ) :=
  [[273, 118, 480, 203, 439, 298, 152, 290, 5, 6]]

private def chk42 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 2)] 17320007822985 34525509258240 523 563 wit42).isSome = true) := ⟨by decide +kernel⟩

private lemma main42 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 2)] 523 563 2 :=
  run_sound chk42.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit43 : List (List ℕ) :=
  [[552, 269, 95, 246, 319, 299, 295, 288, 10, 5],
  [552, 416, 409, 125, 442, 178, 432, 299, 149, 288, 8, 2, 6, 0],
  [420, 476, 528, 359, 111, 45, 56, 50, 10, 5]]

private def chk43 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 2)] 17320007822985 34525509258240 563 0 wit43).isSome = true) := ⟨by decide +kernel⟩

private lemma main43 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (499, 2)] 563 0 2 :=
  run_sound chk43.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit44 : List (List ℕ) :=
  []

private def chk44 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 499 499 wit44).isSome = true) := ⟨by decide +kernel⟩

private lemma main44 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 499 499 3 :=
  run_sound chk44.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit45 : List (List ℕ) :=
  []

private def chk45 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 501 503 wit45).isSome = true) := ⟨by decide +kernel⟩

private lemma main45 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 501 503 3 :=
  run_sound chk45.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit46 : List (List ℕ) :=
  [[370, 365, 362, 143, 315, 226, 288, 200, 194, 6],
  [370, 365, 366, 346, 322, 337, 299, 225, 202, 106, 55, 10, 3, 0],
  [370, 357, 346, 161, 298, 209, 106, 15, 2, 0],
  [370, 367, 366, 341, 315, 152, 288, 103, 192, 10, 7, 6, 1, 0],
  [370, 187, 360, 310, 336, 227, 288, 202, 106, 194, 10, 8, 9, 1],
  [370, 184, 347, 341, 299, 296, 294, 197, 27, 5, 2, 0],
  [370, 182, 346, 317, 336, 298, 226, 73, 102, 10, 8, 5, 6, 0],
  [370, 186, 344, 139, 227, 122, 57, 8, 9, 3],
  [370, 167, 339, 296, 289, 200, 52, 7, 2, 0],
  [334, 347, 233, 168, 150, 21, 192, 7],
  [190, 362, 360, 346, 320, 300, 146, 202, 29, 192, 11, 9, 6, 0],
  [190, 186, 180, 176, 336, 298, 296, 290, 216, 194, 25, 2, 1, 0],
  [190, 351, 176, 229, 128, 288, 106, 194, 192, 2, 6, 0],
  [190, 324, 139, 296, 241, 16, 8, 6],
  [368, 184, 360, 347, 173, 133, 152, 288, 202, 106, 29, 96, 7, 1],
  [368, 362, 324, 340, 155, 45, 106, 16, 10, 5, 3, 0],
  [368, 326, 178, 174, 298, 296, 290, 202, 34, 25, 5, 2, 1, 0],
  [356, 360, 180, 142, 336, 228, 105, 99, 10, 8, 5, 7, 6, 0],
  [188, 362, 360, 259, 296, 147, 35, 97, 10, 8, 9, 0],
  [188, 350, 176, 270, 42, 202, 97, 11, 4, 0],
  [365, 363, 360, 142, 336, 312, 220, 202, 104, 28, 10, 9, 3, 0],
  [365, 360, 348, 321, 264, 288, 202, 22, 11, 5, 2, 1],
  [329, 360, 180, 343, 85, 38, 106, 103, 193, 11, 1, 0],
  [329, 346, 238, 171, 148, 144, 103, 193, 11, 0],
  [357, 142, 135, 209, 216, 103, 10, 8, 7, 3],
  [185, 323, 338, 119, 288, 202, 106, 28, 7, 3],
  [189, 183, 179, 161, 228, 124, 107, 100, 96, 8, 4, 0],
  [367, 360, 311, 313, 147, 108, 198, 192, 11, 7, 6, 0],
  [364, 360, 275, 336, 44, 204, 192, 11, 10, 7],
  [184, 181, 346, 175, 146, 104, 31, 10, 8, 5, 9, 7, 2, 0],
  [182, 179, 177, 301, 249, 23, 195, 10, 4, 3],
  [360, 347, 178, 172, 168, 212, 37, 196, 195, 8, 7, 2]]

private def chk46 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 505 521 wit46).isSome = true) := ⟨by decide +kernel⟩

private lemma main46 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 505 521 2 :=
  run_sound chk46.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit47 : List (List ℕ) :=
  [[370, 369, 361, 360, 346, 317, 336, 299, 223, 203, 197, 10, 8, 2, 6, 0],
  [370, 355, 323, 88, 296, 40, 202, 106, 57, 96, 4, 1],
  [370, 352, 143, 266, 296, 43, 202, 200, 30, 10, 2, 0],
  [370, 363, 346, 322, 139, 46, 145, 30, 2, 3],
  [358, 361, 180, 271, 250, 288, 240, 32, 192, 6],
  [334, 361, 346, 316, 152, 193, 10, 8, 5, 7, 3, 0],
  [334, 360, 346, 322, 163, 298, 245, 202, 29, 192, 8, 7],
  [190, 326, 346, 141, 298, 214, 288, 240, 32, 25, 5, 0],
  [190, 360, 346, 142, 337, 131, 76, 29, 11, 5, 6, 0],
  [368, 364, 180, 345, 336, 298, 209, 200, 196, 12, 3, 0],
  [368, 362, 360, 324, 235, 298, 214, 205, 31, 10, 5, 2, 1, 0],
  [368, 362, 346, 272, 336, 298, 214, 289, 30, 5, 3, 0],
  [368, 279, 344, 266, 295, 37, 101, 192, 11, 2, 1, 0],
  [356, 181, 135, 70, 288, 60, 28, 10, 8, 4, 6, 0],
  [332, 360, 348, 320, 312, 67, 202, 106, 102, 10, 8, 5, 9, 0],
  [332, 239, 254, 224, 105, 192, 8, 4, 1, 0],
  [188, 361, 346, 142, 168, 223, 202, 101, 14, 9, 6, 0],
  [329, 348, 172, 168, 124, 101, 97, 8, 7, 1],
  [281, 360, 169, 154, 120, 14, 8, 7, 3, 0],
  [369, 361, 175, 168, 297, 61, 103, 11, 7, 1],
  [357, 346, 174, 298, 130, 144, 199, 193, 10, 8, 5, 9, 6, 0],
  [189, 363, 346, 178, 231, 130, 111, 51, 2, 0],
  [189, 183, 323, 254, 297, 144, 103, 192, 96, 10, 8, 2],
  [355, 179, 235, 131, 147, 203, 102, 11, 8, 7, 6, 0],
  [364, 361, 178, 342, 131, 123, 106, 192, 96, 9, 6, 0],
  [187, 346, 270, 298, 218, 34, 192, 96, 10, 9, 1, 0],
  [362, 179, 340, 133, 153, 288, 33, 11, 10, 4, 1, 0],
  [183, 322, 159, 245, 288, 23, 10, 5, 2, 3]]

private def chk47 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 521 523 wit47).isSome = true) := ⟨by decide +kernel⟩

private lemma main47 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 521 523 2 :=
  run_sound chk47.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit48 : List (List ℕ) :=
  [[370, 283, 346, 336, 299, 248, 288, 203, 201, 192, 48, 2, 1, 0],
  [370, 184, 322, 336, 298, 212, 288, 107, 198, 9, 3, 0],
  [370, 361, 346, 176, 312, 295, 288, 240, 21, 96, 9, 0],
  [358, 360, 347, 137, 296, 289, 202, 33, 192, 10, 8, 6],
  [334, 360, 308, 70, 36, 102, 10, 3],
  [286, 361, 158, 298, 114, 194, 192, 11, 5, 4],
  [190, 282, 346, 337, 221, 216, 195, 10, 8, 5, 2, 1],
  [368, 283, 322, 85, 209, 23, 98, 10, 8, 5, 7, 1],
  [368, 280, 143, 230, 298, 295, 120, 98, 96, 7, 3, 0],
  [368, 350, 142, 336, 132, 219, 103, 11, 8, 3],
  [368, 366, 322, 313, 149, 288, 202, 106, 53, 5, 4, 0],
  [368, 181, 166, 290, 202, 199, 13, 7, 3, 0],
  [356, 344, 336, 312, 128, 288, 59, 98, 11, 10, 7, 6],
  [284, 360, 348, 310, 337, 67, 107, 19, 10, 8, 7, 6, 1, 0],
  [284, 323, 172, 298, 207, 101, 193, 11, 8, 9, 3, 0],
  [188, 360, 346, 172, 336, 70, 202, 57, 96, 8, 4, 0],
  [281, 95, 336, 84, 202, 101, 26, 8, 7, 2],
  [369, 183, 176, 174, 155, 211, 57, 192, 7, 1],
  [369, 276, 172, 168, 148, 23, 193, 10, 7, 1],
  [185, 338, 107, 104, 52, 10, 4, 1],
  [189, 361, 346, 307, 226, 111, 200, 98, 192, 10, 9, 1],
  [189, 360, 348, 259, 227, 290, 59, 98, 4, 1],
  [283, 345, 229, 297, 111, 104, 193, 10, 8, 2, 6, 0],
  [364, 360, 319, 155, 297, 288, 202, 197, 192, 11, 5, 6, 1, 0],
  [184, 181, 320, 169, 298, 221, 288, 201, 102, 9, 3, 0],
  [366, 346, 142, 169, 298, 118, 145, 106, 21, 10, 8, 7, 1, 0],
  [360, 346, 178, 171, 44, 216, 103, 102, 7, 1]]

private def chk48 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 523 541 wit48).isSome = true) := ⟨by decide +kernel⟩

private lemma main48 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 523 541 2 :=
  run_sound chk48.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit49 : List (List ℕ) :=
  [[334, 361, 94, 231, 243, 202, 197, 30, 8, 6],
  [286, 346, 178, 265, 75, 56, 51, 10, 8, 7],
  [368, 367, 346, 272, 336, 81, 59, 196, 192, 8, 7, 6],
  [368, 364, 276, 93, 228, 110, 202, 197, 193, 6, 1, 0],
  [368, 328, 346, 344, 88, 298, 218, 202, 106, 50, 10, 7, 3, 0],
  [368, 350, 238, 245, 61, 201, 10, 8, 7, 0],
  [368, 346, 165, 215, 194, 11, 8, 7, 4, 0],
  [332, 239, 301, 247, 288, 197, 192, 11, 10, 9],
  [188, 351, 257, 336, 250, 78, 54, 10, 8, 4, 1, 0],
  [188, 361, 346, 322, 266, 82, 203, 53, 25, 7, 2, 1],
  [365, 360, 348, 235, 228, 124, 202, 200, 98, 11, 7, 1],
  [329, 360, 257, 47, 121, 197, 96, 7, 2, 0],
  [281, 276, 177, 312, 202, 55, 192, 8, 7, 2],
  [369, 277, 238, 336, 132, 76, 202, 103, 192, 11, 8, 7, 3, 0],
  [189, 361, 346, 259, 227, 74, 200, 18, 10, 1],
  [367, 347, 298, 214, 288, 202, 103, 11, 8, 2, 1, 0],
  [355, 307, 116, 202, 106, 199, 15, 9, 2, 1],
  [364, 181, 346, 176, 231, 82, 288, 200, 198, 10, 5, 0],
  [280, 263, 336, 149, 21, 11, 5, 0],
  [362, 346, 92, 226, 205, 194, 10, 8, 3, 0],
  [278, 346, 92, 123, 56, 192, 96, 5],
  [142, 336, 228, 121, 11, 5, 2, 1]]

private def chk49 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 541 547 wit49).isSome = true) := ⟨by decide +kernel⟩

private lemma main49 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 541 547 2 :=
  run_sound chk49.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit50 : List (List ℕ) :=
  [[368, 367, 337, 298, 296, 289, 203, 102, 2, 3],
  [368, 364, 346, 322, 316, 298, 296, 202, 102, 8, 2, 3],
  [368, 362, 360, 256, 298, 209, 203, 192, 11, 8, 4, 3],
  [368, 278, 323, 316, 298, 82, 289, 202, 194, 192, 96, 7, 4, 0],
  [368, 349, 345, 226, 288, 202, 106, 52, 10, 7, 2, 0],
  [284, 279, 317, 70, 288, 203, 192, 96, 10, 8, 7, 6, 1, 0],
  [188, 361, 346, 310, 336, 132, 294, 200, 97, 7, 6, 0],
  [365, 181, 274, 47, 290, 202, 199, 51, 10, 2, 6, 0],
  [365, 276, 343, 336, 300, 126, 200, 194, 192, 11, 7, 2],
  [281, 361, 274, 336, 312, 146, 99, 8, 9, 0],
  [369, 360, 95, 234, 77, 202, 106, 21, 96, 7, 3, 0],
  [333, 360, 346, 257, 336, 111, 102, 10, 3, 0],
  [285, 181, 320, 336, 298, 297, 197, 2, 1, 0],
  [367, 360, 324, 175, 212, 288, 58, 10, 8, 5, 9, 7, 4, 0],
  [187, 347, 88, 288, 202, 106, 192, 11, 9, 1],
  [328, 311, 160, 298, 126, 57, 25, 5, 2, 1],
  [184, 276, 177, 152, 73, 201, 192, 11, 10, 4],
  [366, 167, 336, 293, 204, 194, 192, 10, 8, 7, 3, 0],
  [361, 95, 88, 227, 126, 200, 193, 10, 5, 6],
  [360, 348, 320, 85, 224, 23, 51, 8, 7, 2],
  [368, 282, 344, 254, 118, 202, 106, 57, 193, 2, 1, 0],
  [368, 143, 336, 68, 288, 202, 106, 193, 10, 8, 9, 0],
  [356, 360, 92, 298, 296, 73, 196, 7, 1, 0],
  [284, 279, 94, 86, 242, 106, 48, 7, 2, 1],
  [365, 325, 344, 47, 243, 200, 52, 8, 7, 0],
  [329, 360, 323, 342, 117, 56, 49, 4, 1, 0],
  [281, 347, 269, 336, 298, 77, 202, 56, 193, 12, 2, 3],
  [369, 360, 346, 94, 315, 298, 74, 202, 106, 194, 192, 11, 8, 4],
  [285, 277, 94, 138, 298, 74, 200, 28, 10, 8],
  [189, 311, 157, 126, 202, 195, 10, 7, 2, 0],
  [367, 325, 260, 336, 132, 292, 192, 11, 5, 2],
  [367, 360, 346, 308, 336, 156, 244, 56, 51, 10, 8, 5, 9, 6],
  [280, 360, 338, 298, 226, 58, 192, 12, 2, 0],
  [282, 143, 88, 168, 205, 56, 51, 10, 8, 9, 2, 1],
  [351, 93, 298, 113, 202, 102, 10, 6, 1, 0],
  [360, 348, 236, 336, 299, 247, 288, 72, 52, 96, 2, 0]]

private def chk50 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 547 563 wit50).isSome = true) := ⟨by decide +kernel⟩

private lemma main50 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 547 563 2 :=
  run_sound chk50.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit51 : List (List ℕ) :=
  [[332, 346, 336, 298, 248, 222, 202, 11, 10, 7, 3, 0],
  [284, 327, 87, 298, 248, 222, 57, 192, 48, 9, 6, 0],
  [188, 275, 228, 146, 200, 50, 24, 7],
  [329, 360, 317, 336, 78, 200, 196, 192, 10, 8, 5, 4],
  [281, 143, 168, 78, 202, 199, 192, 10, 8, 0],
  [333, 346, 344, 267, 298, 294, 200, 194, 10, 8, 5, 9, 7, 4, 3, 0],
  [285, 360, 348, 310, 85, 248, 202, 29, 192, 10, 5, 2],
  [367, 363, 237, 130, 288, 216, 192, 10, 7, 0],
  [367, 346, 142, 253, 247, 203, 16, 10, 8, 1],
  [283, 360, 272, 87, 298, 46, 121, 20, 192, 10, 8, 5, 9, 7, 2, 1],
  [187, 360, 142, 83, 39, 56, 192, 24, 6, 0],
  [278, 239, 229, 148, 106, 10, 8, 7, 3, 0],
  [347, 261, 250, 288, 200, 195, 7, 1],
  [450, 305, 432, 77, 216, 199, 192, 96, 5, 2, 1, 0],
  [538, 505, 404, 118, 384, 298, 56, 30, 8, 9],
  [365, 282, 345, 83, 220, 202, 106, 196, 192, 11, 2, 0],
  [365, 95, 88, 299, 288, 202, 22, 13, 7, 2, 1, 0],
  [281, 95, 90, 44, 202, 200, 31, 10, 8, 5, 9, 7, 4, 3],
  [285, 361, 263, 254, 46, 288, 72, 52, 10, 5, 6, 0],
  [189, 321, 298, 250, 291, 202, 101, 11, 2, 0],
  [367, 279, 346, 320, 298, 221, 288, 107, 194, 192, 5, 3],
  [355, 346, 274, 86, 128, 288, 202, 200, 50, 5, 1, 0],
  [187, 142, 251, 42, 199, 192, 10, 8, 2, 0],
  [280, 347, 345, 298, 248, 210, 52, 8, 9, 3],
  [184, 274, 315, 151, 202, 101, 11, 8, 2, 0],
  [277, 268, 79, 202, 101, 193, 10, 8, 3, 0],
  [353, 346, 94, 85, 250, 242, 288, 17, 192, 5, 4, 0],
  [369, 272, 231, 40, 29, 192, 11, 8, 6, 0],
  [285, 360, 276, 141, 299, 288, 56, 49, 9, 6],
  [367, 279, 274, 84, 153, 288, 53, 8, 6, 0],
  [367, 277, 274, 253, 44, 288, 202, 56, 27, 0],
  [283, 360, 276, 269, 84, 220, 202, 200, 98, 0],
  [328, 95, 336, 252, 76, 200, 192, 96, 7, 2, 1, 0],
  [362, 360, 348, 344, 265, 82, 114, 103, 10, 8, 5, 1],
  [362, 275, 304, 298, 248, 121, 30, 8, 7, 2, 1, 0],
  [347, 342, 211, 23, 10, 8, 5, 7, 1, 0]]

private def chk51 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 563 577 wit51).isSome = true) := ⟨by decide +kernel⟩

private lemma main51 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 563 577 2 :=
  run_sound chk51.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit52 : List (List ℕ) :=
  [[285, 360, 276, 257, 46, 241, 58, 195, 8, 7, 3, 0],
  [367, 361, 276, 307, 298, 248, 145, 28, 10, 9],
  [331, 347, 271, 251, 245, 202, 56, 192, 10, 8, 5, 4, 1, 0],
  [283, 360, 275, 87, 68, 59, 26, 4, 1, 0],
  [280, 360, 275, 340, 80, 288, 202, 106, 192, 96, 6, 0],
  [350, 346, 253, 81, 199, 51, 10, 8, 5, 4],
  [282, 346, 135, 225, 202, 57, 192, 10, 8, 7, 4, 0],
  [279, 346, 305, 83, 242, 202, 56, 4, 6, 0],
  [364, 360, 346, 273, 224, 72, 48, 7, 4, 0],
  [362, 277, 172, 249, 72, 197, 25, 1],
  [362, 180, 336, 251, 247, 202, 197, 25, 1, 0],
  [363, 299, 295, 202, 55, 192, 10, 8, 5, 9, 6, 0],
  [346, 260, 336, 251, 81, 240, 22, 192, 96, 10, 5, 0],
  [282, 324, 172, 292, 240, 200, 196, 192, 5, 2, 1, 0],
  [327, 274, 270, 251, 69, 202, 29, 10, 5, 6, 1, 0],
  [336, 252, 37, 55, 192, 48, 5, 0],
  [539, 280, 263, 432, 220, 52, 7, 0],
  [539, 460, 442, 87, 346, 42, 32, 288, 11, 2]]

private def chk52 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 34987666455 69742632960 577 0 wit52).isSome = true) := ⟨by decide +kernel⟩

private lemma main52 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 1)] 577 0 2 :=
  run_sound chk52.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit53 : List (List ℕ) :=
  []

private def chk53 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 2)] 17598796226865 35080682757120 505 541 wit53).isSome = true) := ⟨by decide +kernel⟩

private lemma main53 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 2)] 505 541 2 :=
  run_sound chk53.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit54 : List (List ℕ) :=
  [[239, 231, 464, 83, 76, 298, 58, 146, 288, 11, 8, 2]]

private def chk54 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 2)] 17598796226865 35080682757120 541 569 wit54).isSome = true) := ⟨by decide +kernel⟩

private lemma main54 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 2)] 541 569 2 :=
  run_sound chk54.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit55 : List (List ℕ) :=
  [[552, 136, 491, 388, 101, 432, 34, 8, 7, 1]]

private def chk55 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 2)] 17598796226865 35080682757120 569 0 wit55).isSome = true) := ⟨by decide +kernel⟩

private lemma main55 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (503, 2)] 569 0 2 :=
  run_sound chk55.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit56 : List (List ℕ) :=
  []

private def chk56 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 503 503 wit56).isSome = true) := ⟨by decide +kernel⟩

private lemma main56 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 503 503 3 :=
  run_sound chk56.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit57 : List (List ℕ) :=
  []

private def chk57 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 505 509 wit57).isSome = true) := ⟨by decide +kernel⟩

private lemma main57 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 505 509 3 :=
  run_sound chk57.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit58 : List (List ℕ) :=
  [[370, 333, 347, 344, 232, 299, 45, 203, 200, 199, 193, 10, 8, 5, 9, 7, 1, 0],
  [370, 328, 346, 322, 343, 90, 66, 28, 9, 0],
  [370, 326, 139, 213, 203, 194, 193, 11, 4, 3],
  [358, 181, 320, 337, 296, 219, 194, 25, 8, 7, 1, 0],
  [334, 361, 338, 132, 62, 98, 10, 8, 5, 9, 7, 3],
  [190, 182, 346, 140, 169, 288, 240, 200, 99, 8, 9, 0],
  [190, 186, 346, 322, 343, 135, 298, 290, 288, 197, 10, 8, 5, 9, 7, 4],
  [190, 360, 347, 137, 47, 290, 288, 202, 106, 101, 25, 8, 6, 0],
  [368, 328, 346, 322, 343, 336, 298, 44, 202, 106, 194, 192, 96, 10, 8, 7, 3, 0],
  [368, 362, 165, 228, 290, 288, 203, 101, 193, 10, 8, 9],
  [368, 183, 346, 317, 336, 312, 115, 104, 15, 9, 2, 1],
  [368, 181, 346, 256, 298, 129, 202, 200, 102, 10, 8, 6, 1, 0],
  [356, 344, 342, 292, 104, 102, 10, 8, 5, 1],
  [284, 346, 344, 337, 298, 65, 202, 28, 10, 8, 5, 9, 7, 4, 2, 0],
  [188, 186, 347, 345, 336, 47, 146, 35, 102, 9, 1, 0],
  [188, 327, 273, 156, 217, 51],
  [329, 360, 180, 308, 130, 147, 31, 11, 10, 0],
  [369, 95, 132, 147, 53, 10, 8, 1],
  [357, 346, 320, 227, 208, 202, 22, 97, 10, 6, 1, 0],
  [285, 346, 141, 336, 131, 202, 106, 192, 10, 8, 5, 9, 2, 1],
  [189, 181, 346, 345, 336, 298, 221, 288, 202, 194, 11, 10],
  [367, 360, 348, 236, 337, 69, 107, 105, 192, 10, 8, 5, 9, 7, 2, 1],
  [367, 180, 141, 84, 243, 100, 12, 6, 1, 0],
  [328, 346, 260, 336, 298, 243, 100, 97, 10, 8, 5, 7, 2, 0],
  [184, 360, 178, 171, 47, 38, 58, 11, 10, 6],
  [366, 275, 267, 151, 121, 56, 10, 8, 5, 2, 1, 0],
  [277, 319, 336, 298, 122, 106, 19, 10, 5, 2, 6, 0]]

private def chk58 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 35405014365 70572902400 511 523 wit58).isSome = true) := ⟨by decide +kernel⟩

private lemma main58 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 511 523 2 :=
  run_sound chk58.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit59 : List (List ℕ) :=
  [[370, 362, 349, 343, 337, 130, 106, 193, 10, 5, 3, 0],
  [370, 186, 344, 160, 46, 203, 32, 192, 96, 3],
  [358, 346, 322, 141, 336, 118, 36, 196, 11, 10, 7, 6, 1, 0],
  [334, 276, 339, 221, 203, 192, 11, 10, 1, 0],
  [190, 363, 95, 68, 144, 99, 10, 5, 4, 0],
  [190, 361, 360, 298, 250, 43, 202, 200, 193, 10, 8, 5, 9, 7, 4, 2],
  [368, 355, 346, 177, 83, 78, 200, 192, 96, 10, 8, 5, 9, 2, 6, 0],
  [368, 184, 344, 266, 46, 289, 26, 8, 7, 2],
  [368, 354, 262, 224, 204, 194, 192, 10, 8, 5, 9, 7, 6, 0],
  [368, 360, 348, 321, 298, 292, 106, 194, 192, 96, 9, 0],
  [368, 346, 274, 298, 295, 289, 20, 192, 10, 5, 4, 3],
  [332, 360, 263, 174, 298, 129, 32, 13, 3, 0],
  [188, 330, 346, 235, 46, 288, 144, 103, 10, 5, 6, 0],
  [188, 183, 164, 168, 45, 202, 28, 11, 10, 2, 6, 0],
  [188, 181, 346, 230, 209, 288, 202, 105, 3, 0],
  [281, 180, 233, 133, 296, 288, 144, 194, 192, 10, 8, 5, 9, 4, 1, 0],
  [185, 324, 259, 298, 247, 27, 5, 4],
  [333, 274, 71, 145, 202, 16, 8, 7, 2, 0],
  [189, 183, 275, 267, 218, 202, 55, 8, 3, 0],
  [189, 346, 261, 132, 40, 202, 34, 96, 4, 3],
  [355, 180, 307, 214, 202, 104, 99, 96, 2, 0],
  [331, 311, 336, 168, 295, 202, 103, 192, 10, 8, 6, 0],
  [184, 360, 179, 177, 119, 144, 200, 192, 24, 2, 1, 0],
  [362, 346, 163, 298, 46, 288, 35, 100, 192, 10, 8, 5, 9, 1],
  [363, 179, 172, 336, 299, 206, 34, 49, 9, 3],
  [239, 172, 336, 132, 124, 107, 103, 27, 10, 4, 6, 0]]

private def chk59 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 35405014365 70572902400 523 541 wit59).isSome = true) := ⟨by decide +kernel⟩

private lemma main59 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 523 541 2 :=
  run_sound chk59.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit60 : List (List ℕ) :=
  [[286, 361, 344, 85, 80, 35, 54, 10, 5, 0],
  [368, 331, 360, 89, 336, 83, 291, 56, 192, 10, 8, 2],
  [368, 352, 236, 299, 115, 202, 106, 54, 10, 8, 5, 2, 1, 0],
  [368, 362, 176, 47, 290, 288, 23, 193, 11, 7, 4, 0],
  [368, 182, 165, 299, 247, 202, 200, 194, 192, 10, 3, 0],
  [368, 360, 348, 257, 336, 298, 250, 64, 202, 106, 27, 0],
  [284, 325, 257, 336, 118, 288, 15, 3],
  [188, 181, 238, 298, 129, 203, 50, 10, 9, 1],
  [365, 360, 275, 336, 312, 116, 58, 18, 10, 2],
  [353, 360, 347, 231, 298, 242, 105, 10, 5, 2, 1, 0],
  [281, 360, 276, 159, 116, 288, 59, 194, 192, 11, 5, 6, 1, 0],
  [369, 239, 336, 82, 288, 36, 100, 192, 8, 3],
  [333, 180, 254, 296, 288, 200, 96, 5, 2, 1],
  [285, 360, 308, 298, 70, 288, 193, 10, 8, 5, 9, 7, 1, 0],
  [367, 360, 175, 168, 107, 11, 10, 7, 2, 0],
  [352, 95, 138, 212, 288, 108, 54, 10, 8, 9, 3, 0],
  [280, 347, 314, 47, 63, 52, 5, 6],
  [362, 360, 347, 86, 70, 205, 197, 192, 10, 4, 6, 0],
  [182, 274, 336, 156, 148, 36, 103, 4],
  [181, 95, 336, 247, 202, 105, 192, 10, 4, 0],
  [360, 238, 71, 150, 55, 5, 2, 1]]

private def chk60 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 35405014365 70572902400 541 547 wit60).isSome = true) := ⟨by decide +kernel⟩

private lemma main60 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 541 547 2 :=
  run_sound chk60.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit61 : List (List ℕ) :=
  [[368, 328, 323, 87, 226, 39, 54, 7, 1, 0],
  [368, 350, 336, 126, 11, 10, 9, 0],
  [368, 361, 346, 86, 241, 195, 10, 3],
  [368, 360, 346, 322, 338, 336, 215, 202, 106, 57, 5, 2, 6, 0],
  [332, 360, 348, 344, 306, 70, 288, 60, 194, 192, 10, 8, 5, 9, 7, 2],
  [188, 360, 320, 336, 252, 76, 202, 58, 192, 8, 6, 0],
  [365, 311, 339, 221, 203, 33, 192, 8, 7, 2, 1, 0],
  [281, 325, 273, 168, 295, 36, 26, 2],
  [281, 360, 166, 336, 132, 220, 36, 199, 192, 11, 3, 0],
  [185, 94, 253, 211, 36, 198, 5, 0],
  [285, 94, 90, 129, 288, 101, 48, 4, 6, 0],
  [189, 95, 336, 84, 244, 200, 54, 96, 7, 6, 1, 0],
  [367, 183, 346, 308, 336, 252, 222, 201, 11, 8, 9, 3],
  [187, 180, 269, 156, 124, 54, 8, 6],
  [350, 346, 236, 300, 288, 107, 199, 192, 96, 8],
  [366, 275, 85, 296, 288, 204, 16, 10, 8, 5, 9, 4],
  [327, 346, 343, 154, 34, 193, 10, 8, 5, 3],
  [347, 254, 80, 36, 55, 96, 8, 0],
  [356, 360, 239, 264, 67, 200, 199, 192, 10, 8, 5, 6],
  [284, 327, 343, 251, 45, 288, 202, 34, 11, 10, 7, 6],
  [284, 325, 137, 117, 199, 51, 10, 5, 2, 1],
  [365, 327, 308, 312, 240, 33, 192, 7, 3, 0],
  [329, 346, 260, 336, 132, 200, 19, 10, 8, 2, 6, 0],
  [369, 360, 317, 299, 247, 202, 200, 1],
  [285, 360, 348, 346, 319, 131, 289, 33, 192, 3],
  [285, 311, 302, 82, 288, 120, 193, 10, 8, 5, 7, 3],
  [367, 183, 318, 248, 288, 35, 99, 10, 9, 0],
  [331, 360, 272, 336, 298, 68, 288, 101, 193, 11, 10, 7, 1, 0],
  [187, 360, 346, 142, 229, 208, 202, 106, 57, 5, 2, 0],
  [364, 263, 313, 126, 103, 12],
  [182, 137, 84, 69, 59, 199, 97, 8, 7, 3],
  [430, 279, 490, 173, 209, 36, 51, 10, 7, 3],
  [538, 454, 493, 405, 128, 108, 99, 10, 8, 5, 9, 4, 1, 0]]

private def chk61 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 35405014365 70572902400 547 563 wit61).isSome = true) := ⟨by decide +kernel⟩

private lemma main61 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 547 563 2 :=
  run_sound chk61.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit62 : List (List ℕ) :=
  [[188, 320, 84, 223, 202, 106, 199, 27, 10, 7],
  [365, 279, 346, 321, 130, 202, 106, 194, 25, 2],
  [353, 347, 344, 336, 84, 45, 288, 202, 106, 194, 49, 9, 2, 1],
  [185, 310, 155, 150, 202, 193, 10, 3],
  [285, 360, 276, 273, 336, 77, 288, 36, 199, 11, 8, 7, 2, 1],
  [367, 327, 272, 336, 228, 290, 202, 200, 194, 5, 3, 0],
  [367, 361, 139, 132, 241, 99, 8, 9, 1, 0],
  [331, 346, 172, 250, 218, 35, 194, 48, 7, 0],
  [352, 94, 174, 245, 72, 99, 8, 3],
  [184, 346, 341, 71, 202, 53, 27, 3],
  [362, 360, 336, 83, 61, 195, 9, 3],
  [360, 341, 82, 241, 56, 49, 8, 2, 1, 0],
  [353, 323, 88, 336, 70, 288, 240, 200, 24, 7, 6, 0],
  [281, 360, 348, 346, 91, 131, 193, 10, 9, 1],
  [285, 360, 347, 341, 84, 34, 192, 10, 8, 9, 3, 0],
  [367, 279, 261, 84, 211, 202, 200, 193, 5, 0],
  [355, 336, 298, 248, 243, 99, 1, 0],
  [283, 360, 275, 175, 295, 288, 35, 51, 7, 6],
  [328, 346, 304, 298, 125, 202, 22, 10, 8, 5, 2, 1],
  [362, 142, 336, 298, 224, 288, 108, 54, 10, 8, 9, 0],
  [282, 95, 313, 226, 288, 202, 58, 18, 5, 3],
  [327, 343, 298, 242, 202, 106, 52, 11, 5, 2, 6, 0],
  [281, 275, 336, 251, 79, 288, 194, 192, 11, 8, 7, 3],
  [285, 309, 251, 223, 35, 30, 8, 7],
  [367, 360, 348, 346, 94, 336, 45, 288, 194, 192, 7, 0],
  [283, 360, 95, 93, 336, 298, 295, 288, 202, 199, 18, 6],
  [187, 347, 93, 253, 148, 203, 100, 10, 8, 5, 2, 3],
  [184, 323, 271, 227, 110, 101, 192, 96, 10, 5, 4, 0],
  [278, 260, 298, 118, 202, 56, 18, 9, 6, 0],
  [279, 346, 93, 157, 127, 101, 193, 10, 8, 4],
  [325, 161, 131, 246, 202, 22, 97, 7, 4, 0],
  [367, 360, 348, 269, 336, 312, 74, 34, 192, 96, 10, 8, 4, 1],
  [283, 360, 346, 93, 312, 289, 58, 192, 11, 5, 3, 0],
  [280, 360, 142, 265, 46, 288, 33, 10, 5, 6],
  [184, 139, 46, 109, 53, 193, 10, 8],
  [354, 139, 298, 115, 52, 192, 10, 8, 5, 9, 6, 0],
  [360, 348, 320, 87, 298, 62, 106, 10, 9, 6],
  [362, 143, 229, 212, 202, 194, 192, 10, 8, 5, 9, 4, 6, 0],
  [327, 273, 81, 37, 20, 192, 10, 8, 6, 0],
  [349, 317, 264, 59, 16, 10, 5, 3],
  [538, 466, 528, 262, 394, 82, 384, 35, 13, 5, 1, 0],
  [383, 528, 438, 346, 315, 298, 10, 8, 5, 9, 7, 6, 1, 0]]

private def chk62 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 35405014365 70572902400 563 0 wit62).isSome = true) := ⟨by decide +kernel⟩

private lemma main62 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 1)] 563 0 2 :=
  run_sound chk62.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit63 : List (List ℕ) :=
  [[419, 376, 119, 327, 79, 155, 297, 10, 8, 0]]

private def chk63 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 2)] 18021152311785 35921745699840 511 563 wit63).isSome = true) := ⟨by decide +kernel⟩

private lemma main63 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 2)] 511 563 2 :=
  run_sound chk63.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit64 : List (List ℕ) :=
  [[142, 138, 370, 483, 65, 432, 296, 288, 4, 3],
  [539, 141, 529, 124, 83, 42, 298, 293, 288, 144, 2, 3]]

private def chk64 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 2)] 18021152311785 35921745699840 563 0 wit64).isSome = true) := ⟨by decide +kernel⟩

private lemma main64 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (509, 2)] 563 0 2 :=
  run_sound chk64.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit65 : List (List ℕ) :=
  []

private def chk65 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 509 509 wit65).isSome = true) := ⟨by decide +kernel⟩

private lemma main65 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 509 509 3 :=
  run_sound chk65.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit66 : List (List ℕ) :=
  []

private def chk66 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 511 521 wit66).isSome = true) := ⟨by decide +kernel⟩

private lemma main66 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 511 521 3 :=
  run_sound chk66.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit67 : List (List ℕ) :=
  [[358, 325, 236, 298, 296, 289, 108, 11, 4, 0],
  [334, 363, 304, 298, 296, 110, 194, 192, 24, 0],
  [190, 360, 143, 342, 127, 202, 29, 192, 11, 10, 2, 0],
  [368, 331, 360, 346, 321, 132, 126, 100, 11, 7, 6, 0],
  [368, 352, 132, 45, 202, 200, 103, 96, 7, 3],
  [368, 184, 239, 267, 288, 104, 99, 7, 4, 0],
  [368, 182, 238, 336, 227, 247, 16, 8, 1, 0],
  [356, 360, 166, 133, 296, 288, 216, 14, 4, 0],
  [332, 360, 309, 299, 128, 288, 204, 99, 11, 1],
  [188, 361, 346, 322, 313, 210, 199, 7, 6, 0],
  [188, 360, 348, 318, 47, 294, 105, 192, 11, 8, 2, 0],
  [365, 179, 234, 298, 226, 294, 105, 11, 7, 6, 1, 0],
  [329, 360, 235, 336, 117, 108, 102, 7, 6, 0],
  [369, 325, 344, 336, 46, 288, 36, 98, 10, 8, 1, 0],
  [369, 360, 346, 141, 298, 77, 101, 193, 2, 0],
  [189, 360, 180, 177, 336, 156, 220, 101, 192, 11, 9, 2],
  [331, 360, 323, 133, 41, 202, 192, 10, 8, 5, 9, 7],
  [331, 322, 113, 120, 194, 192, 11, 8, 7, 1],
  [364, 348, 175, 127, 202, 54, 6, 0],
  [184, 360, 346, 321, 298, 149, 288, 36, 100, 192, 8, 4],
  [366, 180, 344, 312, 149, 288, 36, 8, 1, 0],
  [182, 346, 301, 124, 107, 200, 11, 4],
  [368, 364, 360, 346, 322, 321, 215, 222, 202, 106, 194, 192, 96, 10, 9, 0],
  [368, 354, 346, 230, 298, 44, 202, 22, 10, 8, 2, 0],
  [368, 360, 346, 322, 336, 298, 202, 34, 193, 12, 1, 0],
  [332, 361, 346, 268, 226, 202, 32, 193, 11, 4],
  [332, 360, 346, 322, 319, 155, 43, 203, 57, 10, 8, 5, 9, 4, 6, 0],
  [188, 360, 275, 267, 129, 202, 106, 30, 9, 6],
  [353, 141, 336, 298, 46, 35, 194, 192, 11, 8, 9, 3],
  [281, 338, 168, 127, 202, 106, 101, 96, 11, 5, 1, 0],
  [333, 181, 262, 336, 83, 37, 200, 11, 10, 7, 1, 0],
  [333, 324, 336, 298, 214, 120, 199, 51, 8, 6],
  [189, 167, 337, 298, 39, 106, 97, 10, 8, 1],
  [367, 360, 346, 262, 265, 128, 288, 216, 26, 10, 7, 6, 1, 0],
  [331, 180, 254, 224, 288, 202, 33, 11, 8, 0],
  [187, 360, 348, 346, 229, 245, 240, 194, 8, 3],
  [350, 346, 235, 336, 146, 202, 98, 11, 8, 7, 1, 0],
  [360, 180, 316, 249, 216, 53, 96, 8, 1, 0],
  [346, 320, 71, 73, 105, 11, 7, 0]]

private def chk67 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 1)] 36239710185 72233441280 523 547 wit67).isSome = true) := ⟨by decide +kernel⟩

private lemma main67 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 1)] 523 547 2 :=
  run_sound chk67.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit68 : List (List ℕ) :=
  [[368, 360, 317, 313, 296, 288, 56, 48, 4, 1],
  [332, 325, 344, 86, 290, 202, 197, 27, 6, 0],
  [284, 314, 298, 154, 288, 240, 13, 9, 1, 0],
  [188, 346, 322, 343, 221, 288, 203, 48, 3, 0],
  [365, 360, 343, 336, 299, 44, 36, 195, 5, 4],
  [185, 360, 348, 178, 336, 300, 206, 104, 96, 6, 1, 0],
  [333, 360, 167, 87, 117, 35, 30, 10, 8, 9],
  [189, 323, 343, 133, 116, 216, 100, 7, 2, 0],
  [367, 351, 142, 174, 118, 203, 29, 192, 96, 10, 8, 7, 1, 0],
  [367, 322, 135, 298, 212, 60, 26, 10, 8, 7, 2, 1],
  [187, 347, 305, 64, 34, 195, 10, 7, 4, 0],
  [328, 310, 226, 243, 200, 99, 8, 6, 1, 0],
  [184, 180, 340, 215, 290, 203, 100, 192, 10, 8, 5, 1],
  [361, 307, 47, 288, 101, 193, 10, 7, 6, 0],
  [365, 361, 360, 268, 298, 67, 198, 5, 2, 1],
  [353, 346, 321, 227, 218, 202, 26, 10, 8, 9, 2, 1],
  [329, 360, 348, 340, 249, 288, 200, 26, 8, 9, 3, 0],
  [185, 275, 174, 292, 202, 106, 105, 11, 5, 2],
  [189, 143, 135, 152, 288, 203, 100, 8, 7, 6, 1, 0],
  [367, 360, 348, 303, 295, 204, 196, 192, 7, 1],
  [283, 347, 175, 298, 295, 288, 240, 103, 11, 5, 1, 0],
  [187, 346, 344, 336, 300, 127, 20, 10, 8, 9, 6, 0],
  [184, 346, 269, 252, 123, 104, 193, 12, 2, 0],
  [366, 314, 47, 124, 104, 192, 96, 10, 2, 0],
  [183, 322, 158, 113, 35, 24, 9, 1],
  [181, 310, 169, 294, 202, 34, 193, 10, 8, 5, 4, 0]]

private def chk68 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 1)] 36239710185 72233441280 547 563 wit68).isSome = true) := ⟨by decide +kernel⟩

private lemma main68 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 1)] 547 563 2 :=
  run_sound chk68.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit69 : List (List ℕ) :=
  [[281, 360, 310, 87, 214, 22, 10, 8, 5, 9, 2, 3],
  [369, 360, 346, 343, 298, 226, 37, 194, 192, 96, 10, 8, 2, 1],
  [333, 134, 248, 73, 30, 10, 8, 7, 2, 1],
  [367, 360, 346, 322, 156, 288, 200, 18, 5, 4],
  [283, 346, 90, 221, 202, 106, 29, 25, 7, 6],
  [280, 346, 160, 47, 109, 197, 49, 7, 2, 1],
  [362, 360, 324, 316, 312, 153, 288, 202, 106, 29, 96, 7, 1, 0],
  [282, 346, 310, 252, 40, 202, 200, 24, 7, 0],
  [360, 143, 266, 298, 289, 104, 25, 2, 1, 0],
  [285, 277, 343, 312, 218, 58, 192, 10, 8, 5, 4, 1],
  [367, 327, 320, 87, 298, 68, 288, 201, 10, 8, 5, 9, 7, 6],
  [187, 239, 90, 69, 216, 194, 11, 10, 9, 3],
  [184, 346, 272, 336, 119, 210, 199, 51, 10, 8, 5, 3],
  [366, 341, 336, 296, 66, 57, 10, 8, 5, 2, 1, 0],
  [186, 272, 265, 151, 202, 199, 8, 9, 3, 0],
  [347, 177, 299, 242, 203, 199, 192, 10, 7, 6],
  [367, 325, 272, 336, 83, 241, 53, 192, 96, 10, 6, 0],
  [364, 322, 301, 295, 202, 106, 195, 10, 8, 7, 6, 0],
  [362, 360, 322, 231, 74, 194, 49, 2],
  [363, 346, 317, 313, 248, 63, 10, 4],
  [361, 347, 319, 336, 298, 70, 288, 36, 57, 10, 8, 5, 9, 3],
  [362, 324, 319, 300, 148, 104, 5, 2],
  [351, 308, 298, 154, 288, 72, 26, 9, 3, 0],
  [340, 118, 288, 200, 194, 192, 96, 10, 7, 6]]

private def chk69 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 1)] 36239710185 72233441280 563 0 wit69).isSome = true) := ⟨by decide +kernel⟩

private lemma main69 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 1)] 563 0 2 :=
  run_sound chk69.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit70 : List (List ℕ) :=
  []

private def chk70 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 2)] 18880889006385 37633761285120 523 0 wit70).isSome = true) := ⟨by decide +kernel⟩

private lemma main70 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (521, 2)] 523 0 2 :=
  run_sound chk70.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit71 : List (List ℕ) :=
  []

private def chk71 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 521 521 wit71).isSome = true) := ⟨by decide +kernel⟩

private lemma main71 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 521 521 3 :=
  run_sound chk71.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit72 : List (List ℕ) :=
  []

private def chk72 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 523 523 wit72).isSome = true) := ⟨by decide +kernel⟩

private lemma main72 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 523 523 3 :=
  run_sound chk72.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit73 : List (List ℕ) :=
  [[368, 328, 360, 344, 337, 155, 288, 240, 20, 192, 10, 8, 7, 0],
  [368, 351, 316, 336, 298, 122, 58, 192, 10, 8, 9, 0],
  [356, 360, 347, 229, 244, 202, 196, 192, 10, 8],
  [332, 360, 346, 260, 227, 288, 36, 33, 192, 96, 9, 3],
  [284, 360, 346, 238, 133, 295, 216, 28, 10, 5, 4, 3],
  [365, 327, 346, 238, 298, 69, 202, 106, 31, 10, 8, 5, 9, 2, 1, 0],
  [329, 360, 263, 138, 46, 288, 202, 106, 199, 192, 96, 9, 3, 0],
  [369, 360, 346, 338, 296, 246, 200, 26, 11, 7, 2, 0],
  [333, 143, 172, 298, 248, 288, 120, 199, 192, 10, 6, 0],
  [189, 325, 346, 314, 84, 240, 193, 10, 8, 5, 9, 7],
  [367, 183, 142, 90, 293, 202, 56, 11, 8, 4],
  [355, 345, 39, 34, 192, 11, 8, 7, 1, 0],
  [187, 360, 239, 318, 249, 59, 192, 10, 5, 0],
  [187, 237, 264, 115, 97, 96, 2, 0],
  [354, 141, 336, 252, 124, 55, 8, 2, 6, 0],
  [538, 428, 325, 142, 227, 202, 53, 10, 9, 0],
  [515, 423, 490, 415, 132, 307, 296, 49, 7, 2, 1, 0],
  [356, 360, 346, 260, 228, 290, 288, 202, 195, 11, 5, 4],
  [332, 324, 336, 227, 202, 198, 10, 4],
  [365, 282, 305, 336, 298, 118, 217, 104, 192, 96, 10, 8, 7, 6, 1, 0],
  [365, 183, 142, 299, 199, 192, 10, 1],
  [353, 323, 231, 43, 200, 194, 10, 6],
  [185, 314, 249, 202, 199, 54, 5, 2, 1, 0],
  [285, 276, 338, 131, 147, 196, 10, 7, 4, 0],
  [367, 327, 141, 336, 71, 288, 240, 55, 10, 8, 5, 9, 7, 2, 1, 0],
  [367, 325, 322, 301, 68, 288, 202, 192, 11, 10, 1, 0],
  [331, 263, 302, 214, 199, 193, 10, 8, 5, 7, 3, 0],
  [328, 360, 178, 86, 226, 243, 31, 8, 6, 0],
  [184, 344, 245, 288, 216, 194, 192, 6],
  [362, 180, 345, 336, 298, 130, 294, 32, 192, 96, 8, 6, 1, 0],
  [324, 139, 227, 124, 202, 106, 31, 192, 10, 8, 5, 7, 2, 0]]

private def chk73 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 1)] 36378826155 72510197760 525 557 wit73).isSome = true) := ⟨by decide +kernel⟩

private lemma main73 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 1)] 525 557 2 :=
  run_sound chk73.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit74 : List (List ℕ) :=
  [[365, 360, 324, 314, 298, 70, 288, 216, 31, 192, 10, 5, 6, 0],
  [329, 360, 347, 344, 134, 290, 200, 54, 10, 8, 5, 7, 3, 0],
  [329, 314, 71, 38, 22, 192, 96, 9, 1, 0],
  [357, 347, 261, 221, 288, 203, 57, 192, 10, 5, 1, 0],
  [367, 351, 91, 248, 289, 202, 106, 193, 8, 9, 3, 0],
  [355, 323, 91, 84, 151, 59, 52, 10, 8, 5, 2, 3],
  [364, 324, 309, 149, 288, 60, 102, 10, 9, 1],
  [328, 360, 272, 224, 200, 192, 11, 5, 1, 0],
  [362, 275, 298, 209, 288, 32, 13, 5, 1, 0],
  [351, 257, 298, 221, 288, 202, 101, 49, 8, 2, 6, 0],
  [360, 180, 345, 336, 132, 117, 202, 200, 194, 192, 11, 2, 6, 0],
  [346, 317, 245, 288, 107, 194, 192, 10, 8, 5, 9, 4, 1, 0],
  [369, 324, 307, 298, 46, 42, 34, 193, 192, 7, 2, 0],
  [357, 346, 322, 91, 227, 288, 240, 56, 27, 8, 7, 2],
  [285, 310, 336, 251, 75, 104, 192, 10, 8, 1],
  [355, 305, 47, 223, 17, 8, 9, 0],
  [364, 346, 257, 298, 295, 202, 200, 16, 2, 1],
  [362, 360, 346, 262, 153, 34, 193, 11, 8, 4],
  [350, 320, 301, 245, 288, 108, 48, 3],
  [183, 346, 336, 154, 107, 50],
  [464, 528, 347, 170, 104, 27, 2, 1],
  [538, 499, 440, 87, 340, 59, 31, 11, 10, 2, 1, 0]]

private def chk74 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 1)] 36378826155 72510197760 557 569 wit74).isSome = true) := ⟨by decide +kernel⟩

private lemma main74 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 1)] 557 569 2 :=
  run_sound chk74.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit75 : List (List ℕ) :=
  [[285, 346, 320, 267, 76, 202, 200, 18, 10, 6],
  [367, 181, 304, 298, 202, 195, 11, 7, 1, 0],
  [352, 346, 322, 231, 77, 32, 193, 11, 10, 2, 6, 0],
  [362, 276, 237, 312, 288, 203, 33, 11, 6, 0],
  [351, 142, 312, 151, 36, 52, 10, 8, 5, 2, 6, 0],
  [361, 346, 344, 87, 46, 222, 33, 10, 8, 5, 9, 7, 6, 0],
  [367, 323, 271, 119, 59, 99, 7, 0],
  [280, 348, 337, 250, 288, 200, 55, 4],
  [326, 94, 301, 290, 18, 5, 1, 0],
  [361, 274, 109, 49, 5, 2],
  [360, 275, 88, 251, 69, 53, 10, 8, 5, 4],
  [278, 323, 337, 65, 52, 192, 10, 5, 4, 0],
  [325, 142, 251, 74, 202, 199, 27, 10, 5, 2, 6, 0]]

private def chk75 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 1)] 36378826155 72510197760 569 0 wit75).isSome = true) := ⟨by decide +kernel⟩

private lemma main75 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 1)] 569 0 2 :=
  run_sound chk75.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit76 : List (List ℕ) :=
  [[539, 256, 463, 180, 434, 23, 10, 8, 5, 9, 7, 2],
  [538, 406, 229, 224, 442, 103, 298, 154, 50, 10, 5, 1]]

private def chk76 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 2)] 19026126079065 37922971806720 525 0 wit76).isSome = true) := ⟨by decide +kernel⟩

private lemma main76 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1), (523, 2)] 525 0 2 :=
  run_sound chk76.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit77 : List (List ℕ) :=
  []

private def chk77 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 523 523 wit77).isSome = true) := ⟨by decide +kernel⟩

private lemma main77 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 523 523 3 :=
  run_sound chk77.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit78 : List (List ℕ) :=
  []

private def chk78 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 525 541 wit78).isSome = true) := ⟨by decide +kernel⟩

private lemma main78 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 525 541 3 :=
  run_sound chk78.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit79 : List (List ℕ) :=
  [[353, 322, 170, 223, 288, 203, 192, 10, 8, 6, 1, 0],
  [281, 343, 336, 298, 44, 39, 200, 30, 8, 7],
  [333, 325, 142, 336, 298, 46, 290, 202, 106, 29, 193, 10, 8, 2],
  [333, 324, 257, 296, 63, 195, 8, 7, 2, 1],
  [367, 327, 322, 338, 312, 212, 203, 199, 30, 10, 8, 1],
  [187, 346, 322, 267, 288, 203, 199, 192, 10, 9, 1, 0],
  [184, 346, 175, 299, 121, 197, 192, 96, 4, 1],
  [366, 338, 214, 203, 29, 25, 8, 7, 6, 0],
  [186, 319, 151, 288, 106, 18, 5, 3],
  [323, 165, 168, 145, 34, 12, 2, 0],
  [367, 278, 337, 46, 217, 200, 30, 11, 10, 6],
  [367, 360, 348, 309, 221, 288, 35, 31, 24, 7, 4, 0],
  [367, 346, 338, 312, 293, 202, 13, 5, 6, 0],
  [364, 324, 164, 336, 298, 295, 61, 25, 10, 9],
  [182, 346, 260, 336, 131, 202, 102, 10, 8, 7],
  [181, 233, 298, 129, 202, 199, 99, 10, 5, 1],
  [283, 346, 309, 298, 296, 36, 33, 192, 96, 9, 2, 1],
  [364, 347, 235, 336, 299, 288, 240, 197, 11, 4, 1, 0],
  [362, 360, 346, 310, 337, 118, 240, 195, 10, 8, 5, 9, 2, 1],
  [360, 324, 41, 288, 202, 106, 194, 4, 6, 0],
  [362, 360, 346, 319, 85, 41, 288, 202, 199, 192, 10, 6, 1, 0],
  [351, 238, 318, 295, 196, 11, 8, 4],
  [361, 322, 336, 132, 39, 202, 58, 27, 2, 0]]

private def chk79 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 541 547 wit79).isSome = true) := ⟨by decide +kernel⟩

private lemma main79 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 541 547 3 :=
  run_sound chk79.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit80 : List (List ℕ) :=
  [[367, 360, 323, 299, 292, 288, 35, 28, 192, 10, 8, 5, 7, 0],
  [187, 344, 227, 223, 288, 35, 33, 193, 8, 6],
  [364, 346, 344, 234, 298, 293, 289, 197, 193, 11, 5, 6, 1, 0],
  [362, 360, 269, 215, 202, 10, 8, 9, 2, 1],
  [360, 167, 157, 223, 288, 202, 196, 192, 10, 7, 4, 0],
  [362, 325, 233, 336, 228, 293, 289, 202, 33, 192, 96, 8, 4, 0],
  [362, 180, 87, 68, 202, 106, 10, 7, 6, 0],
  [327, 346, 236, 87, 116, 198, 9, 1],
  [327, 238, 342, 298, 295, 36, 29, 195, 8, 1],
  [403, 394, 68, 384, 298, 106, 33, 10, 8, 4],
  [537, 490, 480, 456, 439, 60, 290, 24, 2, 0],
  [360, 348, 320, 255, 295, 202, 200, 100, 11, 8, 7, 1],
  [346, 269, 214, 216, 197, 18, 2, 3]]

private def chk80 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 69557985 138378240 547 0 wit80).isSome = true) := ⟨by decide +kernel⟩

private lemma main80 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 1)] 547 0 3 :=
  run_sound chk80.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit81 : List (List ℕ) :=
  []

private def chk81 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 16225999834905 32346331041024 489 503 wit81).isSome = true) := ⟨by decide +kernel⟩

private lemma main81 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 489 503 2 :=
  run_sound chk81.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit82 : List (List ℕ) :=
  [[538, 483, 243, 227, 436, 217, 154, 81, 10, 7, 2, 0]]

private def chk82 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 16225999834905 32346331041024 503 521 wit82).isSome = true) := ⟨by decide +kernel⟩

private lemma main82 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 503 521 2 :=
  run_sound chk82.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit83 : List (List ℕ) :=
  [[538, 521, 515, 250, 122, 436, 432, 155, 81, 288, 11, 2, 1, 0],
  [538, 140, 528, 345, 442, 320, 155, 296, 145, 10, 8, 6, 1, 0]]

private def chk83 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 16225999834905 32346331041024 521 563 wit83).isSome = true) := ⟨by decide +kernel⟩

private lemma main83 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 521 563 2 :=
  run_sound chk83.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit84 : List (List ℕ) :=
  [[411, 239, 504, 167, 99, 298, 81, 147, 1, 0],
  [356, 395, 127, 504, 105, 313, 295, 7],
  [552, 418, 481, 124, 106, 366, 96, 81, 288, 10, 8, 9]]

private def chk84 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 16225999834905 32346331041024 563 0 wit84).isSome = true) := ⟨by decide +kernel⟩

private lemma main84 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (487, 1)] 563 0 2 :=
  run_sound chk84.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit85 : List (List ℕ) :=
  []

private def chk85 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 481 487 wit85).isSome = true) := ⟨by decide +kernel⟩

private lemma main85 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 481 487 3 :=
  run_sound chk85.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit86 : List (List ℕ) :=
  []

private def chk86 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 489 491 wit86).isSome = true) := ⟨by decide +kernel⟩

private lemma main86 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 489 491 3 :=
  run_sound chk86.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit87 : List (List ℕ) :=
  [[538, 528, 514, 250, 243, 108, 217, 76, 8, 7, 6, 0]]

private def chk87 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 16359272934165 32611464902016 493 509 wit87).isSome = true) := ⟨by decide +kernel⟩

private lemma main87 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 493 509 2 :=
  run_sound chk87.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit88 : List (List ℕ) :=
  [[539, 488, 528, 250, 184, 226, 50, 293, 147, 24, 1, 0]]

private def chk88 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 16359272934165 32611464902016 509 523 wit88).isSome = true) := ⟨by decide +kernel⟩

private lemma main88 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 509 523 2 :=
  run_sound chk88.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit89 : List (List ℕ) :=
  [[533, 529, 391, 58, 298, 152, 16, 10, 8, 5, 7, 1]]

private def chk89 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 16359272934165 32611464902016 523 563 wit89).isSome = true) := ⟨by decide +kernel⟩

private lemma main89 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 523 563 2 :=
  run_sound chk89.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit90 : List (List ℕ) :=
  [[407, 349, 333, 176, 432, 296, 16, 8, 2, 1],
  [552, 418, 410, 264, 504, 371, 436, 20, 288, 12],
  [552, 356, 395, 374, 102, 295, 78, 5, 6, 0]]

private def chk90 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 16359272934165 32611464902016 563 0 wit90).isSome = true) := ⟨by decide +kernel⟩

private lemma main90 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (491, 1)] 563 0 2 :=
  run_sound chk90.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit91 : List (List ℕ) :=
  []

private def chk91 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 491 491 wit91).isSome = true) := ⟨by decide +kernel⟩

private lemma main91 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 491 491 3 :=
  run_sound chk91.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit92 : List (List ℕ) :=
  []

private def chk92 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 493 499 wit92).isSome = true) := ⟨by decide +kernel⟩

private lemma main92 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 493 499 3 :=
  run_sound chk92.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit93 : List (List ℕ) :=
  [[552, 538, 258, 461, 324, 435, 293, 292, 145, 10, 8, 7, 3, 0]]

private def chk93 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (499, 1)] 16625819132685 33141732624000 501 523 wit93).isSome = true) := ⟨by decide +kernel⟩

private lemma main93 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (499, 1)] 501 523 2 :=
  run_sound chk93.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit94 : List (List ℕ) :=
  [[262, 132, 241, 309, 360, 149, 11, 4, 6, 0]]

private def chk94 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (499, 1)] 16625819132685 33141732624000 523 563 wit94).isSome = true) := ⟨by decide +kernel⟩

private lemma main94 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (499, 1)] 523 563 2 :=
  run_sound chk94.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit95 : List (List ℕ) :=
  [[552, 274, 135, 182, 106, 169, 149, 145, 9, 3],
  [552, 490, 125, 181, 367, 432, 298, 82, 290, 288, 144, 10, 2, 3],
  [540, 412, 335, 507, 101, 97, 76, 288, 7, 6, 1, 0]]

private def chk95 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (499, 1)] 16625819132685 33141732624000 563 0 wit95).isSome = true) := ⟨by decide +kernel⟩

private lemma main95 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (499, 1)] 563 0 2 :=
  run_sound chk95.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit96 : List (List ℕ) :=
  []

private def chk96 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 499 499 wit96).isSome = true) := ⟨by decide +kernel⟩

private lemma main96 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 499 499 3 :=
  run_sound chk96.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit97 : List (List ℕ) :=
  []

private def chk97 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 501 503 wit97).isSome = true) := ⟨by decide +kernel⟩

private lemma main97 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 501 503 3 :=
  run_sound chk97.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit98 : List (List ℕ) :=
  [[533, 265, 514, 392, 311, 99, 153, 288, 10, 8, 5, 3]]

private def chk98 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (503, 1)] 16759092231945 33406866484992 505 541 wit98).isSome = true) := ⟨by decide +kernel⟩

private lemma main98 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (503, 1)] 505 541 2 :=
  run_sound chk98.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit99 : List (List ℕ) :=
  [[419, 522, 250, 504, 108, 318, 74, 11, 9, 1]]

private def chk99 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (503, 1)] 16759092231945 33406866484992 541 569 wit99).isSome = true) := ⟨by decide +kernel⟩

private lemma main99 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (503, 1)] 541 569 2 :=
  run_sound chk99.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit100 : List (List ℕ) :=
  [[552, 142, 528, 348, 124, 371, 436, 84, 14, 7, 3, 0]]

private def chk100 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (503, 1)] 16759092231945 33406866484992 569 0 wit100).isSome = true) := ⟨by decide +kernel⟩

private lemma main100 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (503, 1)] 569 0 2 :=
  run_sound chk100.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit101 : List (List ℕ) :=
  []

private def chk101 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 503 503 wit101).isSome = true) := ⟨by decide +kernel⟩

private lemma main101 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 503 503 3 :=
  run_sound chk101.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit102 : List (List ℕ) :=
  []

private def chk102 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 505 509 wit102).isSome = true) := ⟨by decide +kernel⟩

private lemma main102 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 505 509 3 :=
  run_sound chk102.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit103 : List (List ℕ) :=
  [[276, 398, 454, 504, 323, 313, 22, 288, 2, 1]]

private def chk103 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (509, 1)] 16959001880835 33804567276480 511 563 wit103).isSome = true) := ⟨by decide +kernel⟩

private lemma main103 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (509, 1)] 511 563 2 :=
  run_sound chk103.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit104 : List (List ℕ) :=
  [[538, 525, 452, 504, 322, 315, 154, 75, 10, 8, 5, 4, 1, 0],
  [420, 413, 466, 61, 105, 293, 289, 10, 2, 3]]

private def chk104 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (509, 1)] 16959001880835 33804567276480 563 0 wit104).isSome = true) := ⟨by decide +kernel⟩

private lemma main104 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2), (509, 1)] 563 0 2 :=
  run_sound chk104.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit105 : List (List ℕ) :=
  []

private def chk105 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 509 509 wit105).isSome = true) := ⟨by decide +kernel⟩

private lemma main105 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 509 509 3 :=
  run_sound chk105.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit106 : List (List ℕ) :=
  []

private def chk106 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 511 521 wit106).isSome = true) := ⟨by decide +kernel⟩

private lemma main106 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 511 521 3 :=
  run_sound chk106.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit107 : List (List ℕ) :=
  [[478, 251, 186, 101, 84, 288, 24, 7, 2, 0]]

private def chk107 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 521 523 wit107).isSome = true) := ⟨by decide +kernel⟩

private lemma main107 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 521 523 3 :=
  run_sound chk107.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit108 : List (List ℕ) :=
  [[492, 528, 511, 504, 105, 298, 34, 289, 11, 5, 4, 0],
  [491, 205, 243, 226, 38, 296, 19, 7, 4, 0]]

private def chk108 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 523 547 wit108).isSome = true) := ⟨by decide +kernel⟩

private lemma main108 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 523 547 3 :=
  run_sound chk108.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit109 : List (List ℕ) :=
  [[538, 142, 383, 457, 440, 315, 10, 8, 5, 2, 6, 0]]

private def chk109 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 33318274815 66283465248 547 0 wit109).isSome = true) := ⟨by decide +kernel⟩

private lemma main109 : Ext [(3, 2), (5, 1), (7, 1), (461, 1), (479, 2)] 547 0 3 :=
  run_sound chk109.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit110 : List (List ℕ) :=
  []

private def chk110 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 1)] 145215 288288 473 479 wit110).isSome = true) := ⟨by decide +kernel⟩

private lemma main110 : Ext [(3, 2), (5, 1), (7, 1), (461, 1)] 473 479 4 :=
  run_sound chk110.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit111 : List (List ℕ) :=
  []

private def chk111 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 1)] 145215 288288 481 481 wit111).isSome = true) := ⟨by decide +kernel⟩

private lemma main111 : Ext [(3, 2), (5, 1), (7, 1), (461, 1)] 481 481 4 :=
  run_sound chk111.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit112 : List (List ℕ) :=
  []

private def chk112 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 15616254538395 31130822062080 489 503 wit112).isSome = true) := ⟨by decide +kernel⟩

private lemma main112 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 489 503 2 :=
  run_sound chk112.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit113 : List (List ℕ) :=
  [[550, 545, 265, 514, 377, 504, 442, 221, 217, 298, 46, 144, 10, 8, 7, 3]]

private def chk113 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 15616254538395 31130822062080 503 521 wit113).isSome = true) := ⟨by decide +kernel⟩

private lemma main113 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 503 521 2 :=
  run_sound chk113.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit114 : List (List ℕ) :=
  [[251, 133, 317, 227, 221, 432, 155, 292, 145, 36, 3, 0],
  [143, 268, 263, 129, 442, 117, 297, 147, 144, 6]]

private def chk114 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 15616254538395 31130822062080 521 563 wit114).isSome = true) := ⟨by decide +kernel⟩

private lemma main114 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 521 563 2 :=
  run_sound chk114.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit115 : List (List ℕ) :=
  [[392, 133, 202, 310, 108, 297, 10, 8, 9, 2],
  [418, 268, 472, 369, 432, 154, 150, 9],
  [552, 550, 547, 517, 127, 96, 432, 298, 295, 75, 72, 4, 1, 0]]

private def chk115 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 15616254538395 31130822062080 563 0 wit115).isSome = true) := ⟨by decide +kernel⟩

private lemma main115 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (487, 1)] 563 0 2 :=
  run_sound chk115.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit116 : List (List ℕ) :=
  []

private def chk116 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 481 487 wit116).isSome = true) := ⟨by decide +kernel⟩

private lemma main116 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 481 487 3 :=
  run_sound chk116.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit117 : List (List ℕ) :=
  []

private def chk117 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 489 491 wit117).isSome = true) := ⟨by decide +kernel⟩

private lemma main117 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 489 491 3 :=
  run_sound chk117.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit118 : List (List ℕ) :=
  [[550, 521, 107, 174, 307, 298, 293, 147, 10, 8, 5, 7, 2, 1]]

private def chk118 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 15744519462735 31385992734720 493 509 wit118).isSome = true) := ⟨by decide +kernel⟩

private lemma main118 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 493 509 2 :=
  run_sound chk118.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit119 : List (List ℕ) :=
  [[420, 241, 446, 226, 220, 216, 46, 288, 10, 8, 5, 9, 4, 0]]

private def chk119 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 15744519462735 31385992734720 509 523 wit119).isSome = true) := ⟨by decide +kernel⟩

private lemma main119 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 509 523 2 :=
  run_sound chk119.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit120 : List (List ℕ) :=
  [[418, 390, 233, 442, 432, 155, 77, 72, 9, 6]]

private def chk120 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 15744519462735 31385992734720 523 563 wit120).isSome = true) := ⟨by decide +kernel⟩

private lemma main120 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 523 563 2 :=
  run_sound chk120.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit121 : List (List ℕ) :=
  [[467, 518, 260, 504, 59, 432, 155, 16, 7, 2],
  [552, 550, 417, 481, 105, 366, 24, 78, 288, 8, 3, 0],
  [552, 418, 412, 178, 119, 81, 288, 11, 4, 3]]

private def chk121 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 15744519462735 31385992734720 563 0 wit121).isSome = true) := ⟨by decide +kernel⟩

private lemma main121 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (491, 1)] 563 0 2 :=
  run_sound chk121.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit122 : List (List ℕ) :=
  []

private def chk122 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 491 491 wit122).isSome = true) := ⟨by decide +kernel⟩

private lemma main122 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 491 491 3 :=
  run_sound chk122.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit123 : List (List ℕ) :=
  []

private def chk123 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 493 499 wit123).isSome = true) := ⟨by decide +kernel⟩

private lemma main123 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 493 499 3 :=
  run_sound chk123.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit124 : List (List ℕ) :=
  [[552, 550, 545, 540, 479, 103, 442, 115, 293, 292, 288, 11, 10, 7, 6, 0]]

private def chk124 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (499, 1)] 16001049311415 31896334080000 501 523 wit124).isSome = true) := ⟨by decide +kernel⟩

private lemma main124 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (499, 1)] 501 523 2 :=
  run_sound chk124.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit125 : List (List ℕ) :=
  [[550, 268, 384, 175, 118, 111, 45, 10, 9, 0]]

private def chk125 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (499, 1)] 16001049311415 31896334080000 523 563 wit125).isSome = true) := ⟨by decide +kernel⟩

private lemma main125 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (499, 1)] 523 563 2 :=
  run_sound chk125.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit126 : List (List ℕ) :=
  [[552, 550, 487, 514, 512, 442, 57, 155, 289, 8, 3, 0],
  [552, 550, 140, 540, 407, 170, 32, 360, 292, 8, 9, 2],
  [552, 461, 516, 403, 191, 181, 79, 144, 11, 6]]

private def chk126 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (499, 1)] 16001049311415 31896334080000 563 0 wit126).isSome = true) := ⟨by decide +kernel⟩

private lemma main126 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (499, 1)] 563 0 2 :=
  run_sound chk126.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit127 : List (List ℕ) :=
  []

private def chk127 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 499 499 wit127).isSome = true) := ⟨by decide +kernel⟩

private lemma main127 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 499 499 3 :=
  run_sound chk127.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit128 : List (List ℕ) :=
  []

private def chk128 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 501 503 wit128).isSome = true) := ⟨by decide +kernel⟩

private lemma main128 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 501 503 3 :=
  run_sound chk128.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit129 : List (List ℕ) :=
  [[394, 349, 261, 437, 301, 293, 10, 8, 5, 2, 6, 0]]

private def chk129 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (503, 1)] 16129314235755 32151504752640 505 541 wit129).isSome = true) := ⟨by decide +kernel⟩

private lemma main129 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (503, 1)] 505 541 2 :=
  run_sound chk129.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit130 : List (List ℕ) :=
  [[527, 410, 514, 130, 442, 34, 360, 77, 288, 2]]

private def chk130 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (503, 1)] 16129314235755 32151504752640 541 569 wit130).isSome = true) := ⟨by decide +kernel⟩

private lemma main130 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (503, 1)] 541 569 2 :=
  run_sound chk130.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit131 : List (List ℕ) :=
  [[552, 550, 354, 129, 504, 368, 114, 20, 11, 10, 9, 0]]

private def chk131 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (503, 1)] 16129314235755 32151504752640 569 0 wit131).isSome = true) := ⟨by decide +kernel⟩

private lemma main131 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (503, 1)] 569 0 2 :=
  run_sound chk131.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit132 : List (List ℕ) :=
  []

private def chk132 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 503 503 wit132).isSome = true) := ⟨by decide +kernel⟩

private lemma main132 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 503 503 3 :=
  run_sound chk132.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit133 : List (List ℕ) :=
  []

private def chk133 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 505 509 wit133).isSome = true) := ⟨by decide +kernel⟩

private lemma main133 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 505 509 3 :=
  run_sound chk133.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit134 : List (List ℕ) :=
  [[420, 267, 104, 367, 432, 298, 20, 288, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0]]

private def chk134 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (509, 1)] 16321711622265 32534260761600 511 563 wit134).isSome = true) := ⟨by decide +kernel⟩

private lemma main134 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (509, 1)] 511 563 2 :=
  run_sound chk134.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit135 : List (List ℕ) :=
  [[550, 214, 387, 504, 442, 51, 43, 12, 2, 3],
  [492, 547, 540, 514, 512, 396, 56, 324, 74, 11, 8, 7, 2, 1]]

private def chk135 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (509, 1)] 16321711622265 32534260761600 563 0 wit135).isSome = true) := ⟨by decide +kernel⟩

private lemma main135 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1), (509, 1)] 563 0 2 :=
  run_sound chk135.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit136 : List (List ℕ) :=
  []

private def chk136 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 509 509 wit136).isSome = true) := ⟨by decide +kernel⟩

private lemma main136 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 509 509 3 :=
  run_sound chk136.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit137 : List (List ℕ) :=
  []

private def chk137 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 511 521 wit137).isSome = true) := ⟨by decide +kernel⟩

private lemma main137 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 511 521 3 :=
  run_sound chk137.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit138 : List (List ℕ) :=
  [[487, 540, 256, 468, 163, 298, 288, 144, 8, 7, 1, 0],
  [550, 489, 514, 129, 396, 304, 298, 79, 72, 5]]

private def chk138 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 521 523 wit138).isSome = true) := ⟨by decide +kernel⟩

private lemma main138 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 521 523 3 :=
  run_sound chk138.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit139 : List (List ℕ) :=
  [[528, 208, 239, 126, 49, 41, 11, 10, 3, 0],
  [551, 244, 380, 60, 52, 298, 20, 288, 5, 1]]

private def chk139 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 523 547 wit139).isSome = true) := ⟨by decide +kernel⟩

private lemma main139 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 523 547 3 :=
  run_sound chk139.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit140 : List (List ℕ) :=
  [[359, 348, 449, 504, 59, 367, 44, 288, 10, 8, 9, 3]]

private def chk140 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 32066231085 63792668160 547 0 wit140).isSome = true) := ⟨by decide +kernel⟩

private lemma main140 : Ext [(3, 2), (5, 1), (7, 1), (461, 2), (479, 1)] 547 0 3 :=
  run_sound chk140.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit141 : List (List ℕ) :=
  []

private def chk141 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 2)] 66944115 132901392 473 479 wit141).isSome = true) := ⟨by decide +kernel⟩

private lemma main141 : Ext [(3, 2), (5, 1), (7, 1), (461, 2)] 473 479 4 :=
  run_sound chk141.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit142 : List (List ℕ) :=
  []

private def chk142 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (461, 2)] 66944115 132901392 481 481 wit142).isSome = true) := ⟨by decide +kernel⟩

private lemma main142 : Ext [(3, 2), (5, 1), (7, 1), (461, 2)] 481 481 4 :=
  run_sound chk142.down (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma a1 : Ext [(3, 2), (5, 1), (7, 1), (461, 1)] 473 481 4 :=
  ext_peel (p := 479) (E := 2) (by norm_num) (by decide) (main110) (main111) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (main15) (main16) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (main0) (main1)) (ext_split (main2) (main3))) (ext_split (ext_split (main4) (main5)) (ext_split (main6) (main7)))) (ext_split (ext_split (main8) (main9)) (main10)), ext_split (ext_split (ext_split (main11) (main12)) (main13)) (main14)]) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main31) (main32) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_split (main17) (main18)) (ext_split (main19) (main20))) (ext_split (ext_split (main21) (main22)) (main23))) (ext_split (ext_split (main24) (main25)) (main26)), ext_split (ext_split (ext_split (main27) (main28)) (main29)) (main30)]) (by decide))) (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main44) (main45) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main33) (ext_split (main34) (main35))) (ext_split (ext_split (main36) (main37)) (main38))) (ext_split (main39) (main40)), ext_split (ext_split (main41) (main42)) (main43)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main56) (main57) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main46) (ext_split (main47) (main48))) (ext_split (main49) (main50))) (ext_split (main51) (main52)), ext_split (ext_split (main53) (main54)) (main55)]) (by decide)) (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main65) (main66) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main58) (main59)) (ext_split (main60) (main61))) (main62), ext_split (main63) (main64)]) (by decide))))) (ext_split (ext_split (ext_peel (p := 521) (E := 2) (by norm_num) (by decide) (main71) (main72) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main67) (main68)) (main69), main70]) (by decide)) (ext_split (ext_peel (p := 523) (E := 2) (by norm_num) (by decide) (main77) (main78) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main73) (main74)) (main75), main76]) (by decide)) (main79))) (main80)), ext_split (ext_split (ext_split (ext_peel (p := 487) (E := 1) (by norm_num) (by decide) (main85) (main86) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main81) (main82)) (main83)) (main84)]) (by decide)) (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main91) (main92) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main87) (main88)) (main89)) (main90)]) (by decide))) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main96) (main97) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main93) (main94)) (main95)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 1) (by norm_num) (by decide) (main101) (main102) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main98) (main99)) (main100)]) (by decide)) (ext_peel (p := 509) (E := 1) (by norm_num) (by decide) (main105) (main106) (fun e he0 heE => by interval_cases e; exacts [ext_split (main103) (main104)]) (by decide))))) (ext_split (ext_split (main107) (main108)) (main109))]) (by decide)

private lemma a2 : Ext [(3, 2), (5, 1), (7, 1), (461, 2)] 473 481 4 :=
  ext_peel (p := 479) (E := 1) (by norm_num) (by decide) (main141) (main142) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (ext_peel (p := 487) (E := 1) (by norm_num) (by decide) (main116) (main117) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main112) (main113)) (main114)) (main115)]) (by decide)) (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main122) (main123) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_split (main118) (main119)) (main120)) (main121)]) (by decide))) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main127) (main128) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main124) (main125)) (main126)]) (by decide)) (ext_split (ext_peel (p := 503) (E := 1) (by norm_num) (by decide) (main132) (main133) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main129) (main130)) (main131)]) (by decide)) (ext_peel (p := 509) (E := 1) (by norm_num) (by decide) (main136) (main137) (fun e he0 heE => by interval_cases e; exacts [ext_split (main134) (main135)]) (by decide))))) (ext_split (ext_split (main138) (main139)) (main140))]) (by decide)


private lemma gapAll : ∀ e, 0 < e → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(461, e)]) 473 481 4 :=
  ext_all_e (E := 2) (by norm_num) (by decide) (fun e he0 heE => by interval_cases e; exacts [a1, a2])

private lemma leafW : WCloses [(3, 2, true), (5, 1, true), (7, 1, true), (461, 1, false)] 473 481 4 (10 ^ 21) := by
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


end Erdos470S165L461H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := Erdos470S165L461H2.leafW
