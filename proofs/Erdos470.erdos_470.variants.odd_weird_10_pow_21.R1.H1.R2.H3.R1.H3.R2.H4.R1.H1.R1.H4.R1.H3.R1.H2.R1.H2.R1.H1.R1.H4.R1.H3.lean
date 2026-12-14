import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-!
Leaf Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3: no odd weird number below 10^21 with prefix 3^2*5*7 and next prime in [487, 499).
Method: a kernel-checked exhaustive search over the remaining primes (abundance and size caps), with a
pseudoperfect witness or a non-deficient proper divisor at every abundant end. The divisor-sum lemmas and
the complement lemma follow the box-method files of `bdolan02` (PRs 235310 and 235023).
-/

namespace Erdos470S165A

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
  [[370, 369, 361, 346, 344, 319, 297, 291, 288, 200, 14, 1],
  [370, 367, 361, 346, 322, 341, 229, 206, 105, 5, 6, 0],
  [370, 367, 360, 346, 343, 342, 336, 296, 289, 203, 201, 195, 10, 5],
  [370, 181, 173, 296, 289, 200, 199, 195, 10, 5, 4, 0],
  [190, 182, 345, 253, 289, 203, 202, 194, 10, 9],
  [368, 367, 366, 346, 322, 341, 168, 146, 202, 106, 195, 96, 4, 1],
  [368, 367, 360, 347, 342, 298, 38, 199, 99, 10, 8, 5, 2, 3],
  [368, 364, 360, 180, 177, 298, 250, 249, 202, 196, 192, 96, 10, 8, 5, 9, 7, 1],
  [368, 364, 340, 312, 289, 203, 104, 102, 8, 9, 1, 0],
  [368, 362, 346, 322, 232, 125, 29, 11, 9, 6],
  [368, 346, 178, 170, 298, 295, 121, 196, 96, 7, 4, 0],
  [188, 186, 323, 171, 298, 250, 225, 194, 193, 10, 7, 2, 1, 0],
  [188, 360, 347, 317, 155, 129, 202, 106, 193, 96, 7, 2],
  [188, 178, 172, 168, 151, 288, 240, 32, 11, 8, 7, 3],
  [365, 360, 322, 336, 296, 146, 60, 11, 10, 5, 6, 0],
  [185, 363, 179, 171, 154, 150, 105, 193, 11, 10, 5, 2, 6, 0],
  [185, 181, 344, 266, 153, 147, 105, 192, 96, 8, 7, 3],
  [185, 360, 172, 298, 295, 199, 192, 96, 9, 2],
  [189, 336, 168, 130, 288, 202, 199, 102, 8, 7, 2, 1],
  [187, 361, 167, 154, 107, 105, 97, 10, 8, 5, 9, 1],
  [187, 360, 348, 177, 85, 219, 100, 192, 10, 8, 6, 0],
  [364, 339, 152, 294, 288, 23, 96, 7, 2, 1],
  [362, 360, 347, 314, 293, 202, 106, 201, 198, 192, 10, 8, 5, 2, 6, 0],
  [186, 360, 346, 156, 202, 106, 199, 7, 2, 0],
  [351, 136, 154, 294, 144, 104, 102, 24, 3, 0],
  [370, 364, 360, 348, 346, 344, 337, 336, 298, 296, 292, 288, 202, 106, 200, 196, 192, 11, 4, 3],
  [370, 364, 341, 336, 298, 296, 202, 194, 97, 6],
  [286, 344, 342, 299, 295, 291, 104, 192, 8, 3],
  [190, 180, 338, 336, 71, 202, 200, 193, 96, 7, 4, 0],
  [368, 367, 346, 308, 298, 296, 289, 203, 200, 194, 10, 7, 3, 0],
  [368, 364, 346, 322, 343, 339, 155, 292, 202, 106, 201, 192, 10, 7, 1, 0],
  [368, 362, 347, 341, 337, 299, 295, 289, 102, 11, 7, 6],
  [368, 182, 94, 336, 298, 250, 151, 202, 106, 197, 195, 11, 5, 2, 6, 0],
  [368, 360, 348, 346, 321, 125, 202, 106, 53, 8, 2, 0],
  [188, 361, 276, 337, 298, 250, 292, 288, 100, 192, 11, 6, 1, 0],
  [365, 186, 238, 298, 130, 106, 193, 9, 2, 1],
  [365, 347, 344, 337, 152, 122, 193, 10, 8, 5, 2, 1],
  [329, 344, 172, 336, 155, 295, 104, 98, 8, 0],
  [185, 325, 336, 312, 77, 202, 105, 99, 10, 8, 5, 4, 1, 0],
  [285, 239, 133, 147, 202, 106, 197, 97, 10, 5, 1, 0],
  [189, 361, 346, 170, 336, 151, 288, 216, 99, 8, 7, 1],
  [189, 360, 347, 173, 299, 148, 288, 144, 21, 2],
  [187, 361, 323, 299, 147, 199, 99, 10, 8, 7, 2, 0],
  [184, 180, 176, 174, 155, 61, 192, 11, 6, 0],
  [362, 360, 180, 338, 336, 228, 294, 104, 96, 9, 2, 1],
  [366, 180, 345, 339, 208, 56, 10, 8, 2, 3],
  [361, 179, 299, 145, 202, 101, 102, 192, 5, 2, 6, 0],
  [538, 274, 530, 528, 490, 488, 134, 199, 385, 106, 295, 288, 9, 2]]

private def chk0 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 1)] 37585605645 74909952000 501 521 wit0).isSome = true) := ⟨by decide +kernel⟩

private lemma main0 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 1)] 501 521 2 :=
  run_sound chk0.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit1 : List (List ℕ) :=
  [[370, 360, 346, 338, 298, 245, 288, 203, 198, 192, 10, 2, 1, 0],
  [368, 367, 181, 343, 299, 296, 127, 200, 102, 10, 7, 0],
  [368, 364, 360, 348, 95, 336, 168, 288, 202, 200, 103, 48, 2, 1],
  [368, 366, 346, 322, 343, 174, 293, 289, 203, 200, 199, 193, 5, 2],
  [368, 360, 275, 318, 295, 107, 196, 192, 10, 4],
  [188, 351, 83, 216, 192, 96, 8, 7, 6, 0],
  [188, 361, 346, 343, 337, 298, 296, 295, 200, 199, 193, 48, 6, 0],
  [365, 186, 346, 322, 233, 245, 288, 203, 58, 7, 3, 0],
  [281, 346, 341, 336, 156, 199, 51, 6],
  [185, 344, 87, 290, 203, 15, 2, 1],
  [189, 361, 346, 322, 175, 336, 298, 250, 291, 202, 197, 193, 8, 6],
  [189, 360, 180, 343, 300, 288, 202, 106, 101, 193, 10, 8, 9, 3],
  [367, 183, 94, 85, 43, 197, 99, 10, 8, 5, 4, 1],
  [283, 275, 336, 312, 295, 289, 105, 193, 11, 3],
  [187, 346, 310, 298, 248, 145, 10, 8, 5, 9, 7, 4, 2, 6, 3, 0],
  [364, 346, 178, 90, 226, 288, 202, 199, 99, 10, 5, 0],
  [186, 179, 173, 315, 290, 202, 53, 10, 8, 7, 3, 0],
  [368, 367, 346, 322, 345, 83, 200, 196, 10, 8, 5, 7, 2, 0],
  [368, 364, 346, 345, 298, 44, 203, 199, 194, 11, 8, 4, 1, 0],
  [368, 363, 346, 266, 298, 113, 201, 193, 10, 5],
  [332, 180, 338, 336, 296, 216, 97, 8, 9, 3],
  [188, 181, 344, 170, 298, 290, 288, 57, 96, 0],
  [188, 360, 134, 220, 200, 192, 96, 5, 4, 3],
  [365, 361, 360, 344, 271, 250, 203, 200, 199, 193, 96, 7, 3, 0],
  [185, 181, 346, 269, 228, 150, 107, 100, 192, 5, 6, 0],
  [357, 344, 299, 288, 204, 193, 10, 8, 9, 3],
  [189, 360, 346, 298, 127, 202, 199, 97, 10, 5, 4, 0],
  [367, 354, 172, 118, 202, 105, 10, 8, 5, 9, 7, 0],
  [367, 360, 180, 320, 299, 152, 222, 199, 99, 10, 8, 5, 2, 0],
  [187, 360, 346, 341, 299, 116, 199, 51, 9, 2],
  [328, 176, 231, 153, 288, 107, 101, 193, 11, 8, 7, 1],
  [184, 360, 346, 344, 336, 227, 288, 203, 196, 11, 8, 9],
  [361, 347, 92, 298, 250, 151, 288, 144, 101, 97, 10, 4, 1, 0],
  [284, 360, 348, 341, 336, 312, 298, 295, 288, 202, 53, 192, 48, 7, 2, 1],
  [365, 361, 347, 92, 336, 298, 214, 199, 192, 10, 8, 9, 2, 1],
  [281, 360, 348, 346, 94, 336, 84, 288, 202, 197, 198, 7, 1, 0],
  [369, 360, 348, 344, 268, 298, 125, 202, 57, 11, 10, 5, 2, 3],
  [369, 346, 343, 337, 293, 202, 200, 102, 10, 5, 1, 0],
  [189, 344, 170, 147, 198, 8, 9, 1],
  [331, 344, 266, 83, 290, 58, 192, 10, 8, 7, 4, 0],
  [364, 346, 344, 338, 298, 248, 288, 57, 8, 7, 6, 0],
  [362, 360, 178, 174, 297, 288, 194, 97, 10, 2],
  [278, 346, 94, 174, 83, 288, 202, 106, 199, 192, 11, 9, 2, 1],
  [361, 346, 322, 88, 83, 148, 203, 56, 193, 10, 8, 5, 7, 2]]

private def chk1 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 1)] 37585605645 74909952000 521 547 wit1).isSome = true) := ⟨by decide +kernel⟩

private lemma main1 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 1)] 521 547 2 :=
  run_sound chk1.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit2 : List (List ℕ) :=
  [[281, 360, 348, 346, 322, 343, 270, 82, 74, 57, 11, 8, 3, 0],
  [369, 360, 347, 91, 298, 296, 244, 35, 193, 10, 8, 5, 9, 2, 1, 0],
  [189, 324, 337, 250, 74, 59, 192, 10, 8, 9],
  [367, 278, 271, 264, 288, 202, 200, 196, 192, 96, 11, 4, 1, 0],
  [367, 360, 348, 346, 322, 93, 85, 81, 288, 202, 200, 28, 9, 6],
  [280, 360, 173, 40, 52, 10, 8, 5, 9, 7, 4, 2, 3, 0],
  [362, 344, 88, 298, 250, 243, 202, 56, 193, 10, 8, 5, 9, 7, 2, 1],
  [361, 324, 228, 288, 104, 11, 8, 4, 6, 0],
  [360, 348, 346, 321, 128, 202, 106, 199, 10, 5, 2, 3],
  [367, 363, 275, 93, 336, 298, 154, 203, 202, 193, 192, 10, 2, 0],
  [355, 93, 336, 251, 223, 202, 56, 11, 7, 6],
  [283, 323, 87, 298, 296, 290, 200, 199, 192, 96, 10, 8, 5, 4, 6, 0],
  [280, 346, 341, 336, 295, 63, 193, 192, 7, 0],
  [279, 87, 248, 147, 55, 192, 96, 2, 1, 0],
  [461, 529, 88, 240, 386, 36, 289, 11, 10, 4],
  [364, 136, 295, 75, 202, 199, 18, 7, 1, 0],
  [280, 94, 337, 295, 73, 198, 10, 8, 2, 3],
  [366, 275, 336, 83, 242, 203, 53, 192, 10, 8, 5, 6, 1, 0],
  [366, 346, 274, 265, 248, 288, 240, 58, 194, 192, 8, 2, 1, 0],
  [360, 347, 274, 148, 57, 192, 10, 8, 5, 4, 6, 0],
  [468, 279, 490, 434, 394, 392, 386, 202, 56, 11, 7, 1],
  [468, 460, 371, 434, 84, 343, 384, 58, 54, 11, 9, 0]]

private def chk2 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 1)] 37585605645 74909952000 547 0 wit2).isSome = true) := ⟨by decide +kernel⟩

private lemma main2 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 1)] 547 0 2 :=
  run_sound chk2.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit3 : List (List ℕ) :=
  [[538, 514, 410, 129, 442, 201, 192, 296, 290, 10, 5, 3],
  [538, 416, 528, 490, 391, 442, 82, 432, 298, 292, 11, 5, 1, 0],
  [552, 142, 230, 448, 104, 96, 297, 288, 10, 8, 9, 0]]

private def chk3 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 2)] 18755217216855 37380215867904 501 0 wit3).isSome = true) := ⟨by decide +kernel⟩

private lemma main3 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (499, 2)] 501 0 2 :=
  run_sound chk3.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit4 : List (List ℕ) :=
  []

private def chk4 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 493 499 wit4).isSome = true) := ⟨by decide +kernel⟩

private lemma main4 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 493 499 3 :=
  run_sound chk4.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit5 : List (List ℕ) :=
  []

private def chk5 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 501 503 wit5).isSome = true) := ⟨by decide +kernel⟩

private lemma main5 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 501 503 3 :=
  run_sound chk5.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit6 : List (List ℕ) :=
  [[370, 362, 361, 346, 322, 91, 295, 290, 202, 197, 192, 96, 11, 9],
  [370, 362, 360, 322, 336, 312, 288, 240, 200, 199, 198, 10, 5, 1],
  [190, 360, 262, 296, 295, 121, 100, 7, 1, 0],
  [368, 367, 363, 346, 322, 317, 155, 289, 288, 202, 101, 192, 11, 5, 4, 3],
  [368, 364, 360, 346, 322, 91, 211, 197, 98, 5, 6, 0],
  [368, 362, 360, 179, 175, 298, 296, 289, 200, 100, 192, 10, 3, 0],
  [368, 327, 338, 298, 297, 202, 104, 27, 7, 6, 1, 0],
  [368, 325, 309, 298, 295, 202, 106, 197, 193, 4, 6, 0],
  [284, 176, 171, 226, 288, 35, 97, 8, 7, 2],
  [365, 186, 179, 337, 298, 38, 200, 98, 10, 8, 7, 0],
  [365, 360, 321, 298, 70, 104, 195, 10, 2, 1],
  [185, 183, 346, 340, 296, 292, 202, 106, 52, 8, 2, 3],
  [185, 181, 346, 173, 315, 151, 101, 102, 12, 0],
  [333, 346, 343, 174, 298, 296, 147, 202, 104, 102, 48, 3],
  [189, 360, 346, 178, 172, 296, 290, 288, 107, 101, 192, 10, 7, 2],
  [367, 351, 170, 336, 295, 145, 195, 10, 4, 3],
  [367, 361, 346, 344, 304, 148, 144, 200, 195, 4],
  [352, 173, 162, 148, 288, 203, 199, 11, 9, 6],
  [366, 346, 178, 171, 298, 250, 290, 288, 202, 106, 199, 96, 4, 0],
  [186, 179, 176, 339, 223, 202, 200, 100, 192, 11, 8, 2, 1, 0],
  [325, 343, 337, 131, 144, 199, 192, 11],
  [286, 361, 274, 336, 40, 200, 196, 193, 192, 7, 2, 0],
  [368, 364, 361, 347, 346, 337, 336, 296, 295, 98, 5, 6, 1, 0],
  [368, 362, 361, 347, 339, 299, 290, 288, 202, 58, 192, 96, 10, 8, 5, 9],
  [368, 360, 348, 275, 336, 298, 223, 202, 106, 52, 5, 6],
  [284, 347, 310, 298, 296, 292, 202, 106, 100, 10, 7, 2],
  [188, 173, 298, 293, 291, 202, 101, 10, 7, 0],
  [365, 366, 176, 336, 312, 298, 245, 36, 198, 10, 8, 4, 6, 0],
  [365, 360, 143, 337, 156, 144, 105, 192, 8, 7, 2, 1],
  [185, 344, 316, 245, 202, 106, 103, 192, 8, 7, 4, 0],
  [189, 361, 346, 322, 343, 336, 83, 289, 107, 103, 10, 8, 5, 9, 7, 4, 1, 0],
  [367, 186, 346, 344, 336, 312, 298, 242, 102, 10, 8, 0],
  [367, 183, 346, 89, 298, 249, 202, 101, 54, 9],
  [283, 347, 172, 312, 42, 56, 10, 2],
  [364, 346, 344, 170, 299, 293, 202, 106, 105, 49, 4, 3],
  [184, 346, 237, 152, 288, 240, 195, 10, 8, 5, 4, 0],
  [362, 360, 179, 229, 151, 202, 101, 193, 11, 0],
  [360, 176, 336, 299, 44, 53, 11, 8, 7, 2]]

private def chk6 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 1)] 37886893065 75509231616 505 523 wit6).isSome = true) := ⟨by decide +kernel⟩

private lemma main6 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 1)] 505 523 2 :=
  run_sound chk6.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit7 : List (List ℕ) :=
  [[368, 364, 360, 275, 258, 292, 73, 105, 10, 8, 5, 9, 7, 2, 6, 0],
  [368, 362, 360, 346, 166, 298, 293, 203, 196, 193, 10, 2, 6, 0],
  [368, 346, 344, 135, 38, 19, 8, 6, 1, 0],
  [188, 349, 338, 298, 220, 202, 192, 96, 10, 8, 5, 9, 7, 6],
  [365, 282, 346, 338, 336, 44, 288, 202, 194, 11, 8, 7, 1, 0],
  [365, 327, 136, 298, 129, 202, 106, 199, 98, 10, 8, 5, 9, 7, 4, 6, 1, 0],
  [329, 347, 173, 296, 62, 102, 8, 6, 1, 0],
  [369, 346, 316, 298, 293, 289, 202, 106, 104, 195, 9, 3],
  [189, 360, 346, 337, 298, 221, 203, 200, 102, 9, 6, 0],
  [367, 361, 347, 344, 338, 168, 295, 289, 202, 16, 5, 2, 6, 0],
  [367, 360, 348, 341, 85, 107, 105, 97, 10, 5, 2, 0],
  [187, 360, 274, 298, 250, 203, 199, 192, 96, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0],
  [184, 360, 178, 338, 336, 312, 295, 289, 202, 106, 51, 9, 1, 0],
  [362, 180, 173, 171, 298, 149, 288, 120, 18, 4, 1, 0],
  [182, 360, 178, 170, 228, 75, 104, 102, 11, 8, 7, 2],
  [365, 326, 274, 339, 83, 290, 288, 21, 5, 3],
  [329, 346, 269, 249, 288, 240, 202, 200, 199, 193, 10, 4, 1, 0],
  [369, 361, 133, 78, 200, 55, 11, 10, 7, 0],
  [285, 347, 272, 336, 84, 81, 240, 103, 10, 1],
  [189, 95, 91, 228, 290, 202, 199, 193, 8, 3],
  [367, 361, 347, 344, 91, 264, 110, 194, 49, 8, 9, 2],
  [364, 347, 272, 336, 298, 250, 295, 289, 202, 200, 103, 8, 9, 2],
  [362, 360, 95, 336, 83, 290, 202, 106, 197, 193, 11, 10, 4, 1],
  [363, 346, 341, 168, 81, 288, 202, 196, 96, 2, 6, 0],
  [361, 275, 88, 298, 250, 40, 58, 54, 8, 0]]

private def chk7 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 1)] 37886893065 75509231616 523 547 wit7).isSome = true) := ⟨by decide +kernel⟩

private lemma main7 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 1)] 523 547 2 :=
  run_sound chk7.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit8 : List (List ℕ) :=
  [[369, 181, 340, 336, 129, 195, 10, 8, 5, 9, 4, 1],
  [285, 323, 87, 80, 120, 10, 8, 5, 9, 4, 6, 0],
  [367, 363, 93, 336, 84, 288, 72, 199, 50, 10, 8, 7, 2, 0],
  [367, 361, 94, 267, 243, 202, 197, 30, 9, 3],
  [187, 180, 172, 130, 203, 197, 192, 96, 3, 0],
  [362, 179, 342, 298, 297, 288, 203, 105, 192, 96, 10, 8, 3, 0],
  [183, 94, 87, 298, 38, 194, 192, 10, 7, 1],
  [464, 529, 440, 480, 395, 149, 37, 28, 9, 3],
  [367, 347, 92, 336, 251, 112, 199, 50, 10, 8, 9, 3],
  [364, 360, 301, 290, 58, 11, 8, 4, 6, 0],
  [280, 360, 265, 248, 202, 106, 21, 8, 9, 2],
  [278, 347, 91, 82, 288, 59, 50, 11, 10, 5, 1, 0],
  [538, 334, 180, 486, 83, 243, 195, 4, 6, 0],
  [191, 458, 491, 93, 480, 82, 195, 298, 52, 288, 7, 6],
  [362, 360, 344, 266, 84, 295, 288, 240, 202, 56, 193, 192, 9, 6],
  [278, 346, 322, 343, 315, 153, 29, 48, 2, 1],
  [277, 269, 87, 296, 242, 203, 58, 195, 2, 3],
  [360, 348, 95, 237, 298, 295, 73, 200, 50, 8, 9, 1]]

private def chk8 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 1)] 37886893065 75509231616 547 0 wit8).isSome = true) := ⟨by decide +kernel⟩

private lemma main8 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 1)] 547 0 2 :=
  run_sound chk8.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit9 : List (List ℕ) :=
  [[381, 251, 225, 443, 196, 34, 288, 10, 9, 3],
  [538, 140, 490, 94, 480, 84, 102, 153, 288, 144, 10, 8, 5, 9, 7, 4, 6, 0],
  [539, 477, 490, 466, 388, 107, 434, 432, 96, 292, 288, 11, 10, 6]]

private def chk9 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 2)] 19057107211695 37981293322752 505 0 wit9).isSome = true) := ⟨by decide +kernel⟩

private lemma main9 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (503, 2)] 505 0 2 :=
  run_sound chk9.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit10 : List (List ℕ) :=
  []

private def chk10 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 503 503 wit10).isSome = true) := ⟨by decide +kernel⟩

private lemma main10 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 503 503 3 :=
  run_sound chk10.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit11 : List (List ℕ) :=
  []

private def chk11 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 505 509 wit11).isSome = true) := ⟨by decide +kernel⟩

private lemma main11 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 505 509 3 :=
  run_sound chk11.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit12 : List (List ℕ) :=
  [[368, 367, 362, 360, 344, 343, 336, 295, 289, 202, 20, 10, 7, 1],
  [368, 362, 360, 348, 347, 343, 315, 297, 192, 96, 11, 8, 3, 0],
  [368, 363, 346, 322, 343, 138, 296, 290, 288, 59, 192, 7, 2, 0],
  [188, 361, 346, 320, 299, 149, 203, 33, 10, 8, 5, 9, 7, 4, 2, 1],
  [365, 366, 179, 299, 123, 197, 195, 10, 8, 4, 6, 0],
  [365, 360, 347, 142, 169, 77, 197, 193, 24, 2],
  [353, 346, 317, 336, 80, 197, 198, 11, 7, 0],
  [185, 360, 346, 344, 163, 296, 150, 202, 100, 24, 2, 0],
  [189, 360, 346, 177, 336, 312, 298, 153, 202, 58, 11, 10, 2, 1],
  [367, 361, 360, 175, 45, 144, 199, 198, 10, 8, 9, 3],
  [283, 346, 314, 224, 202, 200, 19, 7],
  [187, 360, 344, 134, 296, 150, 107, 29, 192, 96],
  [184, 360, 269, 298, 153, 241, 105, 99, 10, 8, 5, 9, 2, 0],
  [182, 360, 91, 107, 105, 192, 11, 10, 5, 3],
  [327, 344, 316, 298, 250, 218, 202, 199, 99, 11, 10, 0],
  [361, 346, 320, 298, 226, 289, 199, 10, 8, 7],
  [368, 362, 346, 322, 314, 117, 197, 192, 96, 5, 4, 3],
  [368, 361, 346, 270, 292, 288, 202, 106, 200, 26, 8, 7, 2, 0],
  [188, 360, 317, 336, 298, 295, 294, 200, 31, 10, 8, 6],
  [365, 363, 346, 341, 337, 155, 288, 104, 192, 96, 11, 1],
  [329, 360, 95, 85, 153, 240, 30, 10],
  [281, 347, 344, 302, 148, 202, 106, 198, 9, 1],
  [369, 360, 348, 260, 80, 103, 192, 10, 8, 5, 7, 2],
  [367, 366, 273, 298, 296, 290, 203, 197, 3, 0],
  [367, 360, 347, 344, 314, 149, 288, 202, 197, 192, 96, 8, 7, 3],
  [187, 179, 86, 152, 203, 200, 10, 8, 5, 9, 7, 6],
  [364, 180, 140, 155, 295, 123, 195, 10, 8, 2, 6, 0],
  [362, 360, 180, 345, 293, 109, 26, 8, 9, 0],
  [186, 346, 344, 340, 298, 295, 75, 98, 11, 10, 5, 1],
  [181, 346, 176, 138, 41, 202, 106, 105, 99, 10, 8, 5, 9, 7, 4, 0],
  [360, 317, 336, 130, 144, 104, 192, 10, 8, 5, 9, 7, 2, 0],
  [365, 360, 347, 341, 135, 76, 202, 32, 192, 11, 10, 7, 3, 0],
  [369, 360, 347, 343, 336, 312, 298, 113, 200, 194, 193, 11, 10, 4, 1, 0],
  [189, 143, 314, 41, 288, 202, 53, 11, 8, 2, 6, 0],
  [367, 361, 360, 317, 336, 227, 222, 197, 54, 8, 7, 2],
  [367, 360, 348, 346, 298, 203, 34, 10, 8, 7],
  [364, 181, 341, 336, 312, 130, 289, 202, 201, 192, 96, 11, 7, 0],
  [278, 95, 126, 200, 50, 7, 4, 0],
  [361, 346, 317, 336, 298, 250, 290, 288, 203, 103, 9, 0]]

private def chk12 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (509, 1)] 38338824195 76408151040 511 547 wit12).isSome = true) := ⟨by decide +kernel⟩

private lemma main12 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (509, 1)] 511 547 2 :=
  run_sound chk12.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit13 : List (List ℕ) :=
  [[367, 362, 346, 322, 93, 336, 298, 250, 40, 202, 21, 10, 1, 0],
  [367, 361, 311, 85, 295, 37, 50, 10, 8, 5, 9, 7, 4, 2, 1, 0],
  [283, 178, 298, 250, 244, 202, 199, 195, 24, 1],
  [364, 360, 348, 336, 312, 298, 80, 202, 197, 5, 2, 3],
  [362, 360, 348, 346, 322, 337, 298, 74, 200, 194, 192, 96, 4, 0],
  [360, 348, 346, 94, 339, 296, 288, 202, 106, 105, 192, 10, 8, 7, 2, 0],
  [328, 346, 298, 82, 288, 240, 202, 200, 31, 10, 8, 4, 1, 0],
  [326, 346, 85, 296, 74, 202, 106, 32, 7, 1],
  [354, 299, 117, 58, 26, 11, 10, 5, 1, 0],
  [360, 346, 344, 88, 156, 200, 103, 11, 8, 9, 1, 0],
  [325, 92, 336, 132, 145, 195, 10, 8, 7, 3],
  [360, 269, 85, 109, 10, 8, 5, 9, 6, 0]]

private def chk13 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (509, 1)] 38338824195 76408151040 547 0 wit13).isSome = true) := ⟨by decide +kernel⟩

private lemma main13 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (509, 1)] 547 0 2 :=
  run_sound chk13.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit14 : List (List ℕ) :=
  []

private def chk14 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (509, 2)] 19514461515255 38891898699264 511 0 wit14).isSome = true) := ⟨by decide +kernel⟩

private lemma main14 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1), (509, 2)] 511 0 2 :=
  run_sound chk14.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit15 : List (List ℕ) :=
  []

private def chk15 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 509 509 wit15).isSome = true) := ⟨by decide +kernel⟩

private lemma main15 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 509 509 3 :=
  run_sound chk15.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit16 : List (List ℕ) :=
  []

private def chk16 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 511 521 wit16).isSome = true) := ⟨by decide +kernel⟩

private lemma main16 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 511 521 3 :=
  run_sound chk16.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit17 : List (List ℕ) :=
  [[188, 360, 347, 346, 339, 299, 148, 104, 192, 11, 10, 7, 2, 1],
  [365, 366, 346, 344, 136, 46, 289, 36, 196, 193, 10, 8, 9, 6],
  [329, 346, 235, 41, 202, 200, 199, 198, 11, 10, 2, 0],
  [369, 360, 346, 322, 235, 299, 221, 288, 240, 192, 8, 7, 1, 0],
  [189, 347, 260, 296, 290, 203, 105, 192, 10, 7, 2, 1],
  [367, 182, 344, 232, 298, 296, 43, 202, 28, 7, 3, 0],
  [367, 360, 348, 346, 343, 169, 206, 201, 11, 0],
  [328, 238, 299, 44, 288, 203, 105, 192, 2, 1],
  [350, 336, 228, 288, 203, 101, 195, 10, 7, 0],
  [361, 347, 236, 336, 226, 147, 202, 199, 30, 2, 6, 0],
  [360, 348, 237, 298, 295, 106, 192, 96, 10, 8, 5, 9, 7, 4, 1, 0],
  [333, 344, 271, 298, 296, 217, 197, 49, 5, 3],
  [367, 360, 347, 178, 47, 290, 145, 199, 98, 8, 7, 2, 1, 0],
  [364, 360, 324, 139, 299, 79, 197, 98, 8, 4],
  [362, 360, 348, 346, 304, 43, 199, 50, 8, 2],
  [362, 346, 344, 337, 298, 248, 203, 27, 8, 9, 3, 0],
  [361, 347, 344, 299, 290, 288, 202, 199, 198, 10, 8, 7, 4, 0],
  [364, 360, 323, 266, 226, 289, 200, 100, 5, 6],
  [362, 360, 347, 272, 336, 312, 298, 296, 124, 55, 10, 8, 5, 9, 4, 1],
  [363, 136, 296, 74, 28, 10, 8, 5, 2, 3],
  [361, 344, 90, 46, 289, 202, 201, 5, 3, 0],
  [347, 321, 298, 46, 75, 200, 199, 30, 7, 0]]

private def chk17 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 521 523 wit17).isSome = true) := ⟨by decide +kernel⟩

private lemma main17 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 521 523 3 :=
  run_sound chk17.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit18 : List (List ℕ) :=
  [[367, 362, 323, 340, 336, 298, 250, 113, 199, 195, 10, 8, 5, 4],
  [331, 360, 316, 295, 289, 216, 194, 11, 8, 7, 1, 0],
  [328, 347, 176, 336, 221, 202, 29, 48, 2, 1],
  [350, 141, 336, 298, 44, 288, 193, 192, 7, 3],
  [366, 92, 264, 290, 288, 55, 10, 8, 4, 0],
  [360, 143, 134, 298, 293, 202, 103, 5, 4, 0],
  [328, 346, 274, 226, 288, 240, 34, 192, 96, 10, 8, 5, 9, 7, 3, 0],
  [326, 344, 85, 69, 101, 11, 7, 0],
  [277, 140, 336, 155, 290, 288, 203, 29, 7, 6, 1, 0],
  [276, 84, 39, 33, 10, 9, 1, 0]]

private def chk18 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 523 541 wit18).isSome = true) := ⟨by decide +kernel⟩

private lemma main18 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 523 541 3 :=
  run_sound chk18.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit19 : List (List ℕ) :=
  []

private def chk19 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 75321855 149819904 541 0 wit19).isSome = true) := ⟨by decide +kernel⟩

private lemma main19 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 1)] 541 0 3 :=
  run_sound chk19.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit20 : List (List ℕ) :=
  [[275, 133, 460, 223, 155, 148, 288, 144, 10, 2, 6, 0],
  [538, 142, 395, 506, 324, 85, 289, 11, 10, 9],
  [552, 490, 394, 124, 384, 368, 299, 296, 295, 289, 72, 2, 6, 0]]

private def chk20 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 36983030805 73561877376 493 503 wit20).isSome = true) := ⟨by decide +kernel⟩

private lemma main20 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 493 503 3 :=
  run_sound chk20.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit21 : List (List ℕ) :=
  [[488, 514, 244, 504, 240, 432, 155, 78, 8, 1],
  [538, 536, 268, 514, 394, 507, 432, 298, 154, 149, 288, 11, 8, 1],
  [539, 524, 514, 382, 108, 299, 81, 288, 10, 8, 5, 4, 6, 0]]

private def chk21 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 36983030805 73561877376 503 509 wit21).isSome = true) := ⟨by decide +kernel⟩

private lemma main21 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 503 509 3 :=
  run_sound chk21.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit22 : List (List ℕ) :=
  []

private def chk22 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 36983030805 73561877376 509 521 wit22).isSome = true) := ⟨by decide +kernel⟩

private lemma main22 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 509 521 3 :=
  run_sound chk22.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit23 : List (List ℕ) :=
  []

private def chk23 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 36983030805 73561877376 521 0 wit23).isSome = true) := ⟨by decide +kernel⟩

private lemma main23 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (491, 2)] 521 0 3 :=
  run_sound chk23.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit24 : List (List ℕ) :=
  []

private def chk24 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 489 491 wit24).isSome = true) := ⟨by decide +kernel⟩

private lemma main24 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 489 491 4 :=
  run_sound chk24.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit25 : List (List ℕ) :=
  []

private def chk25 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 493 499 wit25).isSome = true) := ⟨by decide +kernel⟩

private lemma main25 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 493 499 4 :=
  run_sound chk25.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit26 : List (List ℕ) :=
  [[370, 360, 348, 346, 322, 93, 298, 295, 203, 202, 197, 10, 1, 0],
  [370, 346, 298, 250, 293, 290, 203, 104, 192, 2, 6, 0],
  [368, 367, 360, 347, 341, 336, 212, 120, 192, 96, 10, 8, 6, 0],
  [368, 364, 360, 346, 322, 341, 336, 299, 149, 288, 58, 10, 8, 5, 7, 3],
  [368, 186, 346, 344, 299, 154, 289, 197, 27, 2],
  [368, 179, 175, 298, 296, 292, 288, 240, 202, 106, 196, 96, 2, 3],
  [188, 361, 180, 173, 336, 312, 293, 150, 202, 200, 199, 195, 10, 1],
  [188, 360, 348, 346, 343, 270, 213, 203, 199, 11, 8, 4],
  [365, 363, 346, 178, 336, 299, 295, 147, 101, 2, 1, 0],
  [185, 361, 360, 302, 295, 145, 200, 199, 97, 9, 6, 0],
  [369, 360, 345, 155, 295, 288, 144, 192, 11, 8, 1, 0],
  [189, 181, 336, 295, 106, 192, 96, 11, 9, 3],
  [189, 180, 338, 169, 298, 248, 203, 199, 198, 8, 7, 6, 1, 0],
  [367, 361, 344, 340, 298, 153, 289, 23, 192, 10, 4, 1],
  [187, 181, 344, 160, 296, 202, 200, 100, 192, 96, 10, 7],
  [364, 348, 168, 145, 57, 8, 4, 3],
  [280, 338, 336, 168, 153, 202, 105, 99, 2, 1],
  [351, 173, 162, 152, 146, 199, 193, 11, 10, 9, 1, 0]]

private def chk26 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 1)] 38504194785 76737024000 505 521 wit26).isSome = true) := ⟨by decide +kernel⟩

private lemma main26 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 1)] 505 521 2 :=
  run_sound chk26.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit27 : List (List ℕ) :=
  [[368, 367, 366, 346, 344, 306, 296, 64, 199, 194, 9, 0],
  [368, 350, 89, 336, 296, 295, 203, 202, 199, 195, 10, 8, 5, 2],
  [368, 360, 348, 347, 343, 336, 84, 289, 288, 192, 4, 0],
  [188, 346, 322, 341, 337, 299, 295, 126, 199, 97, 8, 6],
  [365, 279, 177, 336, 298, 80, 202, 106, 101, 192, 96, 11, 5, 6, 1, 0],
  [353, 173, 336, 312, 214, 288, 240, 201, 192, 96, 7, 3],
  [281, 343, 339, 296, 289, 200, 199, 99, 10, 8, 5, 9, 1, 0],
  [369, 360, 167, 336, 312, 298, 45, 103, 4, 0],
  [367, 186, 347, 343, 174, 298, 248, 144, 100, 10, 9, 6],
  [367, 360, 346, 336, 155, 147, 202, 106, 30, 6, 1, 0],
  [364, 360, 348, 177, 157, 295, 288, 200, 100, 10, 8, 9, 2, 1],
  [364, 346, 344, 298, 250, 295, 291, 202, 56, 192, 11, 10, 2, 0],
  [362, 360, 346, 305, 252, 288, 22, 96, 8, 2, 6, 0],
  [363, 346, 344, 88, 298, 296, 294, 100, 192, 10, 8, 7, 4, 0],
  [360, 348, 344, 338, 298, 290, 288, 144, 199, 11, 8, 9, 1, 0],
  [179, 87, 80, 106, 194, 192, 48, 6, 1, 0],
  [368, 282, 341, 337, 119, 288, 197, 50, 8, 9, 1, 0],
  [368, 346, 238, 295, 291, 20, 192, 10, 7, 2],
  [365, 182, 346, 322, 177, 296, 292, 203, 58, 192, 10, 5, 2, 1],
  [365, 360, 348, 346, 322, 341, 157, 202, 106, 104, 193, 192, 8, 9],
  [185, 361, 346, 232, 116, 288, 202, 56, 192, 10, 8, 9, 2, 1],
  [185, 360, 346, 322, 309, 298, 152, 288, 55, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [357, 344, 85, 202, 54, 1],
  [367, 183, 341, 337, 215, 289, 203, 106, 193, 96, 7, 0],
  [283, 346, 274, 114, 101, 192, 8, 4],
  [352, 344, 172, 83, 289, 106, 194, 192, 5, 0],
  [184, 276, 336, 264, 291, 58, 11, 8, 7, 0],
  [182, 180, 268, 113, 144, 98, 10, 8, 5, 9, 3, 0],
  [361, 176, 303, 295, 108, 102, 10, 8, 5, 9, 7, 4, 2, 3, 1, 0],
  [539, 189, 360, 255, 391, 384, 202, 103, 192, 10, 8, 5, 7, 6, 1, 0],
  [540, 374, 490, 485, 394, 346, 201, 384, 101, 289, 10, 8, 5, 9, 7, 4, 2, 3]]

private def chk27 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 1)] 38504194785 76737024000 521 541 wit27).isSome = true) := ⟨by decide +kernel⟩

private lemma main27 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 1)] 521 541 2 :=
  run_sound chk27.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit28 : List (List ℕ) :=
  [[353, 300, 59, 50, 8, 6, 1, 0],
  [285, 360, 348, 346, 94, 336, 312, 248, 241, 198, 10, 5],
  [367, 366, 337, 154, 203, 52, 10, 3],
  [367, 360, 346, 93, 336, 228, 205, 105, 5, 6, 1, 0],
  [331, 343, 339, 289, 202, 197, 49, 8, 2, 3],
  [352, 94, 336, 83, 122, 57, 12, 6, 1, 0],
  [363, 347, 344, 229, 202, 199, 15, 9, 2, 1],
  [95, 169, 295, 111, 199, 193, 7, 2, 1, 0],
  [367, 282, 346, 322, 265, 247, 72, 196, 192, 10, 1, 0],
  [367, 347, 344, 271, 298, 296, 67, 58, 195, 10, 8, 9, 3, 0],
  [364, 360, 141, 250, 62, 199, 102, 8, 9, 2],
  [280, 347, 262, 299, 289, 203, 22, 11, 10, 8, 3, 0],
  [278, 275, 87, 296, 210, 105, 192, 0],
  [538, 514, 280, 490, 317, 394, 149, 23, 195, 10, 4, 3],
  [467, 443, 93, 394, 392, 108, 289, 10, 8, 5, 2, 0],
  [362, 277, 272, 87, 298, 295, 288, 240, 202, 58, 195, 11, 10, 2, 6, 0],
  [186, 266, 298, 295, 203, 199, 198, 10, 8, 5, 9, 4, 1, 0],
  [361, 360, 308, 296, 63, 201, 192, 11, 10, 7, 1, 0],
  [344, 338, 336, 228, 121, 48, 3, 0]]

private def chk28 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 1)] 38504194785 76737024000 541 0 wit28).isSome = true) := ⟨by decide +kernel⟩

private lemma main28 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 1)] 541 0 2 :=
  run_sound chk28.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit29 : List (List ℕ) :=
  [[552, 269, 531, 190, 440, 303, 151, 49, 2, 3],
  [539, 536, 529, 488, 124, 442, 346, 343, 151, 10, 8, 5, 2, 1]]

private def chk29 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 2)] 19367609976855 38598875328000 505 0 wit29).isSome = true) := ⟨by decide +kernel⟩

private lemma main29 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (503, 2)] 505 0 2 :=
  run_sound chk29.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit30 : List (List ℕ) :=
  []

private def chk30 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 76549095 152256000 501 503 wit30).isSome = true) := ⟨by decide +kernel⟩

private lemma main30 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 501 503 3 :=
  run_sound chk30.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit31 : List (List ℕ) :=
  []

private def chk31 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 76549095 152256000 505 509 wit31).isSome = true) := ⟨by decide +kernel⟩

private lemma main31 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 505 509 3 :=
  run_sound chk31.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit32 : List (List ℕ) :=
  [[368, 367, 344, 343, 336, 312, 296, 242, 200, 103, 7, 1],
  [368, 360, 347, 343, 162, 221, 101, 5, 4, 0],
  [188, 360, 348, 346, 262, 336, 298, 250, 293, 63, 194, 192, 96, 10, 8, 5, 2, 3],
  [365, 361, 346, 322, 169, 247, 195, 10, 8, 5, 9, 4],
  [281, 346, 322, 173, 299, 296, 290, 289, 105, 11, 10, 9],
  [369, 360, 347, 238, 82, 288, 120, 98, 11, 8, 9, 0],
  [357, 347, 344, 338, 85, 295, 210, 101, 192, 96, 10, 9, 1, 0],
  [367, 182, 347, 344, 337, 298, 250, 295, 147, 202, 100, 11, 8, 6],
  [331, 346, 342, 209, 202, 104, 192, 10, 8, 5, 9, 7, 4, 2],
  [364, 175, 168, 148, 36, 193, 96, 9],
  [362, 180, 343, 135, 146, 203, 104, 193, 96, 7, 6, 0],
  [182, 180, 177, 288, 240, 202, 104, 192, 8, 2, 1, 0],
  [361, 272, 336, 298, 68, 202, 106, 99, 10, 7, 2, 0],
  [356, 276, 338, 336, 168, 203, 200, 196, 192, 10, 8, 9, 3, 0],
  [188, 344, 339, 84, 62, 200, 195, 192, 8, 4],
  [365, 360, 344, 343, 301, 295, 288, 202, 200, 196, 192, 10, 7, 0],
  [185, 360, 346, 94, 336, 312, 295, 291, 203, 199, 192, 96, 5, 0],
  [357, 346, 322, 299, 296, 114, 194, 193, 10, 8, 5, 9, 7, 4, 2, 0],
  [285, 341, 315, 149, 288, 202, 101, 192, 96, 8, 7, 2],
  [367, 186, 310, 336, 299, 244, 202, 197, 193, 11, 8, 7, 6, 0],
  [187, 347, 170, 223, 202, 17, 8, 7],
  [184, 346, 322, 343, 174, 295, 203, 200, 100, 11, 10, 7, 1, 0],
  [182, 346, 305, 299, 296, 126, 103, 192, 10, 8, 5, 9, 4, 0],
  [186, 346, 340, 119, 288, 202, 197, 192, 8, 9, 3, 0],
  [180, 161, 251, 60, 98, 192, 5, 6],
  [369, 360, 347, 236, 248, 107, 192, 7, 6, 0],
  [367, 363, 347, 93, 336, 296, 292, 288, 72, 98, 8, 4, 1, 0],
  [355, 346, 320, 298, 296, 148, 56, 193, 5, 4],
  [364, 341, 336, 83, 242, 101, 4, 3],
  [184, 346, 310, 336, 298, 296, 244, 200, 199, 96, 4, 1],
  [182, 91, 71, 243, 200, 16, 10, 7, 6, 0],
  [331, 346, 94, 315, 289, 58, 192, 11, 10, 9, 1, 0],
  [328, 346, 93, 336, 298, 250, 244, 203, 194, 49, 7, 0],
  [350, 92, 84, 76, 202, 106, 52, 10, 8, 2, 1, 0],
  [354, 94, 336, 47, 219, 54, 10, 6],
  [360, 346, 322, 336, 264, 247, 240, 102, 10, 8],
  [279, 274, 87, 82, 288, 240, 202, 106, 52, 7, 4, 0]]

private def chk32 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (509, 1)] 38963489355 77650560000 511 0 wit32).isSome = true) := ⟨by decide +kernel⟩

private lemma main32 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (509, 1)] 511 0 2 :=
  run_sound chk32.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit33 : List (List ℕ) :=
  [[510, 482, 109, 69, 298, 296, 55, 10, 8, 5, 9, 7, 4, 2, 6, 3, 1, 0]]

private def chk33 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (509, 2)] 19832416081695 39524287296000 511 0 wit33).isSome = true) := ⟨by decide +kernel⟩

private lemma main33 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1), (509, 2)] 511 0 2 :=
  run_sound chk33.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit34 : List (List ℕ) :=
  []

private def chk34 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 76549095 152256000 509 509 wit34).isSome = true) := ⟨by decide +kernel⟩

private lemma main34 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 509 509 3 :=
  run_sound chk34.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit35 : List (List ℕ) :=
  []

private def chk35 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 76549095 152256000 511 521 wit35).isSome = true) := ⟨by decide +kernel⟩

private lemma main35 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 511 521 3 :=
  run_sound chk35.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit36 : List (List ℕ) :=
  [[365, 361, 167, 339, 298, 82, 202, 199, 98, 10, 5, 6, 1, 0],
  [329, 346, 341, 336, 312, 298, 250, 116, 202, 199, 194, 24, 6, 0],
  [189, 360, 347, 173, 336, 298, 290, 202, 200, 194, 192, 96, 10, 8, 7, 1],
  [367, 363, 346, 322, 343, 299, 296, 295, 203, 199, 102, 10, 8, 5, 9, 6],
  [355, 346, 270, 291, 202, 200, 100, 192, 6, 0],
  [187, 180, 321, 336, 298, 293, 291, 202, 106, 200, 192, 48, 1, 0],
  [184, 311, 133, 125, 203, 199, 9, 0],
  [183, 237, 299, 128, 204, 194, 24, 2, 1, 0],
  [535, 531, 487, 480, 84, 384, 298, 296, 292, 288, 5, 3],
  [367, 360, 347, 346, 343, 299, 81, 31, 11, 7, 2, 1],
  [362, 361, 347, 310, 336, 312, 298, 250, 69, 196, 11, 10, 2, 3],
  [354, 344, 86, 298, 295, 288, 240, 53, 11, 5, 6, 0],
  [360, 346, 232, 292, 288, 202, 200, 16, 10, 7, 2, 1],
  [538, 365, 443, 314, 392, 218, 202, 199, 192, 96, 8, 4, 1, 0],
  [538, 274, 528, 371, 480, 204, 35, 288, 96, 10, 5, 2],
  [330, 161, 299, 295, 207, 196, 8, 9, 1, 0],
  [347, 344, 313, 80, 202, 197, 15, 2, 1, 0],
  [273, 264, 487, 480, 443, 64, 295, 288, 11, 8, 3, 0],
  [538, 514, 513, 388, 442, 313, 33, 288, 10, 9, 2, 1],
  [355, 344, 230, 298, 65, 203, 202, 194, 11, 8],
  [362, 360, 275, 336, 298, 154, 288, 202, 200, 99, 4, 0],
  [327, 321, 336, 82, 203, 199, 30, 10, 9, 3],
  [379, 161, 392, 336, 291, 11],
  [183, 336, 312, 295, 291, 35, 194, 193, 9, 2],
  [260, 356, 47, 315, 296, 292, 49, 5, 6, 0]]

private def chk36 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 76549095 152256000 521 0 wit36).isSome = true) := ⟨by decide +kernel⟩

private lemma main36 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 1)] 521 0 3 :=
  run_sound chk36.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit37 : List (List ℕ) :=
  [[552, 272, 514, 248, 109, 367, 149, 289, 10, 8, 7, 3],
  [539, 536, 268, 248, 240, 103, 298, 81, 288, 144, 3, 0],
  [273, 463, 105, 35, 291, 5, 6, 0]]

private def chk37 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 2)] 38197998405 75976048512 501 521 wit37).isSome = true) := ⟨by decide +kernel⟩

private lemma main37 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 2)] 501 521 3 :=
  run_sound chk37.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit38 : List (List ℕ) :=
  [[536, 271, 514, 512, 339, 88, 288, 8, 7, 2],
  [407, 270, 464, 437, 433, 151, 11, 9, 6, 0],
  [538, 135, 117, 95, 363, 295, 291, 11, 10, 5, 3, 0]]

private def chk38 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (499, 2)] 38197998405 75976048512 521 0 wit38).isSome = true) := ⟨by decide +kernel⟩

private lemma main38 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (499, 2)] 521 0 3 :=
  run_sound chk38.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit39 : List (List ℕ) :=
  []

private def chk39 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 499 499 wit39).isSome = true) := ⟨by decide +kernel⟩

private lemma main39 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 499 499 4 :=
  run_sound chk39.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit40 : List (List ℕ) :=
  []

private def chk40 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 501 503 wit40).isSome = true) := ⟨by decide +kernel⟩

private lemma main40 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 501 503 4 :=
  run_sound chk40.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit41 : List (List ℕ) :=
  [[368, 364, 360, 346, 233, 293, 288, 202, 106, 195, 11, 10, 5, 1],
  [284, 180, 230, 290, 61, 194, 192, 96, 4, 0],
  [365, 278, 94, 336, 298, 250, 297, 289, 200, 193, 192, 10, 8, 5, 2, 1],
  [329, 346, 322, 345, 336, 295, 210, 196, 11, 10, 5, 6],
  [369, 181, 305, 298, 81, 106, 97, 9],
  [189, 360, 348, 338, 336, 290, 217, 193, 10, 8, 4, 1],
  [189, 322, 251, 66, 24, 0],
  [367, 361, 346, 322, 261, 250, 288, 203, 22, 192, 96, 8, 9, 0],
  [364, 346, 322, 338, 336, 312, 79, 105, 192, 9],
  [362, 360, 344, 340, 336, 245, 203, 200, 195, 11, 9, 1],
  [351, 344, 254, 154, 145, 201, 96, 9, 3, 0],
  [361, 346, 161, 154, 288, 203, 197, 192, 11, 7, 3, 0],
  [188, 347, 346, 339, 298, 70, 288, 240, 199, 192, 96, 8, 7, 1],
  [365, 186, 164, 336, 299, 295, 291, 240, 198, 48, 6, 0],
  [185, 360, 276, 314, 44, 202, 106, 201, 192, 96, 8, 6],
  [369, 346, 322, 338, 296, 292, 203, 53, 11, 10, 9, 2],
  [367, 326, 257, 336, 288, 240, 202, 106, 192, 11, 10, 8],
  [367, 354, 340, 336, 84, 205, 98, 6],
  [367, 360, 346, 338, 337, 220, 200, 31, 8, 6, 1, 0],
  [184, 347, 260, 156, 290, 288, 58, 192, 96, 5, 6, 0],
  [182, 167, 336, 312, 146, 22, 10, 0],
  [181, 346, 269, 168, 295, 202, 19, 10, 2, 3],
  [360, 163, 295, 63, 53, 10, 8, 5, 1, 0],
  [285, 346, 344, 338, 336, 312, 296, 295, 205, 196, 193, 11, 5, 2],
  [367, 347, 166, 299, 112, 202, 58, 193, 48, 7, 2, 0],
  [364, 276, 343, 337, 312, 291, 107, 194, 192, 96, 11, 9],
  [362, 360, 346, 336, 312, 298, 80, 288, 104, 97, 3, 0],
  [278, 346, 302, 250, 288, 202, 200, 199, 193, 10, 8, 5, 9, 7, 4, 2],
  [277, 343, 87, 290, 145, 100, 11, 8, 9, 3],
  [364, 311, 299, 289, 35, 192, 96, 10, 7, 1],
  [362, 347, 176, 336, 296, 288, 203, 17, 192, 10, 1, 0],
  [361, 360, 336, 300, 290, 288, 240, 202, 200, 11, 10, 5, 2, 0],
  [360, 348, 344, 136, 202, 194, 11, 7, 3, 0],
  [539, 460, 276, 480, 394, 76, 202, 106, 56, 51, 7, 6],
  [539, 535, 529, 372, 369, 394, 392, 387, 10, 9, 6, 0]]

private def chk41 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1), (509, 1)] 39275821935 78271764480 511 0 wit41).isSome = true) := ⟨by decide +kernel⟩

private lemma main41 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1), (509, 1)] 511 0 2 :=
  run_sound chk41.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit42 : List (List ℕ) :=
  [[276, 409, 480, 103, 36, 51, 8, 7, 2, 1]]

private def chk42 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1), (509, 2)] 19991393364915 39840481594368 511 0 wit42).isSome = true) := ⟨by decide +kernel⟩

private lemma main42 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1), (509, 2)] 511 0 2 :=
  run_sound chk42.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit43 : List (List ℕ) :=
  []

private def chk43 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 77162715 153474048 505 509 wit43).isSome = true) := ⟨by decide +kernel⟩

private lemma main43 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 505 509 3 :=
  run_sound chk43.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit44 : List (List ℕ) :=
  []

private def chk44 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 77162715 153474048 511 521 wit44).isSome = true) := ⟨by decide +kernel⟩

private lemma main44 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 511 521 3 :=
  run_sound chk44.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit45 : List (List ℕ) :=
  [[353, 344, 336, 312, 298, 250, 40, 200, 199, 193, 10, 8, 5, 9, 7, 4, 3, 0],
  [369, 360, 348, 346, 322, 140, 336, 298, 217, 197, 97, 5, 4, 3],
  [367, 186, 346, 140, 298, 250, 293, 288, 202, 106, 197, 99, 5, 2, 1, 0],
  [367, 239, 174, 124, 202, 200, 28, 10, 5, 2, 6, 0],
  [364, 347, 346, 336, 228, 290, 288, 106, 193, 10, 8, 5, 9, 7, 4, 1],
  [184, 360, 344, 139, 298, 199, 198, 11, 8, 0],
  [182, 347, 344, 256, 124, 202, 106, 101, 193, 5, 3, 0],
  [538, 426, 439, 125, 202, 106, 32, 10, 7, 0],
  [538, 514, 511, 491, 485, 408, 316, 21, 11, 7, 3, 0],
  [364, 361, 85, 69, 199, 192, 11, 7, 2, 0],
  [182, 305, 46, 240, 52, 10, 8, 5, 7, 6, 1, 0],
  [360, 348, 320, 336, 300, 40, 202, 197, 195, 11, 10, 2, 6, 0],
  [360, 347, 308, 248, 37, 198, 8, 2, 6, 0],
  [538, 514, 535, 267, 483, 442, 346, 170, 154, 5, 3, 0]]

private def chk45 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 77162715 153474048 521 523 wit45).isSome = true) := ⟨by decide +kernel⟩

private lemma main45 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 521 523 3 :=
  run_sound chk45.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit46 : List (List ℕ) :=
  [[364, 347, 344, 313, 64, 200, 199, 193, 192, 10, 4, 3],
  [363, 347, 161, 298, 46, 288, 240, 29, 192, 7, 4, 0],
  [539, 430, 181, 132, 386, 384, 288, 202, 197, 195, 10, 8, 9, 0],
  [276, 268, 482, 394, 200, 298, 296, 52, 7, 0],
  [538, 514, 281, 276, 395, 128, 197, 30, 9, 6],
  [383, 529, 490, 226, 480, 394, 118, 298, 288, 11, 10, 5, 4, 3],
  [516, 139, 489, 443, 45, 432, 33, 288, 10, 2, 1, 0],
  [515, 498, 485, 480, 443, 63, 53, 10, 9, 0]]

private def chk46 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 77162715 153474048 523 0 wit46).isSome = true) := ⟨by decide +kernel⟩

private lemma main46 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 1)] 523 0 3 :=
  run_sound chk46.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit47 : List (List ℕ) :=
  [[420, 136, 251, 442, 58, 298, 154, 295, 288, 144, 4, 0],
  [275, 529, 463, 443, 41, 22, 25, 7, 2, 1],
  [552, 535, 522, 334, 443, 92, 168, 8, 7, 1],
  [539, 401, 464, 504, 440, 306, 295, 289, 10, 8, 7, 6, 1, 0]]

private def chk47 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 1), (503, 2)] 38812845645 77197750656 505 0 wit47).isSome = true) := ⟨by decide +kernel⟩

private lemma main47 : Ext [(3, 2), (5, 1), (7, 1), (487, 1), (503, 2)] 505 0 3 :=
  run_sound chk47.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit48 : List (List ℕ) :=
  []

private def chk48 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 503 503 wit48).isSome = true) := ⟨by decide +kernel⟩

private lemma main48 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 503 503 4 :=
  run_sound chk48.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit49 : List (List ℕ) :=
  []

private def chk49 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 505 509 wit49).isSome = true) := ⟨by decide +kernel⟩

private lemma main49 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 505 509 4 :=
  run_sound chk49.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit50 : List (List ℕ) :=
  [[369, 360, 346, 322, 236, 299, 225, 202, 199, 193, 192, 5, 1, 0],
  [367, 362, 346, 341, 302, 298, 293, 110, 200, 196, 192, 96, 11, 7, 4, 0],
  [355, 344, 343, 300, 220, 202, 20, 192, 11, 5, 2, 3],
  [352, 343, 337, 296, 211, 203, 106, 97, 8, 2],
  [350, 343, 339, 298, 129, 203, 194, 192, 11, 6],
  [354, 173, 298, 250, 209, 288, 72, 10, 8, 4, 6, 0],
  [360, 310, 337, 298, 130, 204, 195, 10, 8, 5, 7, 3],
  [362, 360, 347, 346, 336, 84, 290, 288, 201, 10, 8, 9, 2, 1],
  [347, 344, 91, 296, 43, 196, 49, 2],
  [326, 274, 337, 298, 44, 288, 202, 199, 192, 10, 8, 5, 9, 3]]

private def chk50 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 1)] 153405 304512 509 0 wit50).isSome = true) := ⟨by decide +kernel⟩

private lemma main50 : Ext [(3, 2), (5, 1), (7, 1), (487, 1)] 509 0 4 :=
  run_sound chk50.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit51 : List (List ℕ) :=
  [[275, 268, 540, 514, 511, 227, 333, 295, 145, 11, 7, 3],
  [550, 214, 540, 106, 34, 298, 82, 75, 10, 9, 3, 0],
  [552, 550, 410, 406, 98, 55, 296, 295, 289, 288, 4, 1]]

private def chk51 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 36681743385 72962600256 493 503 wit51).isSome = true) := ⟨by decide +kernel⟩

private lemma main51 : Ext [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 493 503 3 :=
  run_sound chk51.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit52 : List (List ℕ) :=
  [[548, 410, 511, 504, 252, 364, 155, 295, 147, 9, 6, 0],
  [550, 214, 540, 132, 129, 504, 371, 220, 108, 11, 10, 9, 2, 1],
  [551, 548, 546, 504, 365, 433, 298, 41, 10, 8, 5, 9, 7, 2, 1, 0]]

private def chk52 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 36681743385 72962600256 503 509 wit52).isSome = true) := ⟨by decide +kernel⟩

private lemma main52 : Ext [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 503 509 3 :=
  run_sound chk52.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit53 : List (List ℕ) :=
  []

private def chk53 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 36681743385 72962600256 509 521 wit53).isSome = true) := ⟨by decide +kernel⟩

private lemma main53 : Ext [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 509 521 3 :=
  run_sound chk53.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit54 : List (List ℕ) :=
  []

private def chk54 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 36681743385 72962600256 521 0 wit54).isSome = true) := ⟨by decide +kernel⟩

private lemma main54 : Ext [(3, 2), (5, 1), (7, 1), (487, 2), (491, 1)] 521 0 3 :=
  run_sound chk54.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit55 : List (List ℕ) :=
  []

private def chk55 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 2)] 74708235 148297968 489 491 wit55).isSome = true) := ⟨by decide +kernel⟩

private lemma main55 : Ext [(3, 2), (5, 1), (7, 1), (487, 2)] 489 491 4 :=
  run_sound chk55.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit56 : List (List ℕ) :=
  []

private def chk56 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 2)] 74708235 148297968 493 499 wit56).isSome = true) := ⟨by decide +kernel⟩

private lemma main56 : Ext [(3, 2), (5, 1), (7, 1), (487, 2)] 493 499 4 :=
  run_sound chk56.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit57 : List (List ℕ) :=
  [[552, 142, 349, 504, 468, 440, 432, 360, 152, 72, 3, 0],
  [276, 206, 451, 442, 367, 432, 299, 80, 75, 8, 4, 0],
  [464, 540, 510, 368, 433, 298, 79, 288, 10, 7, 3, 0]]

private def chk57 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 2), (499, 1)] 37279409265 74148984000 501 521 wit57).isSome = true) := ⟨by decide +kernel⟩

private lemma main57 : Ext [(3, 2), (5, 1), (7, 1), (487, 2), (499, 1)] 501 521 3 :=
  run_sound chk57.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit58 : List (List ℕ) :=
  [[550, 207, 233, 252, 222, 148, 288, 8, 4, 0],
  [527, 543, 514, 259, 442, 370, 165, 298, 154, 81, 11, 10, 7, 3],
  [550, 393, 71, 194, 49, 295, 291, 7, 1, 0]]

private def chk58 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (487, 2), (499, 1)] 37279409265 74148984000 521 0 wit58).isSome = true) := ⟨by decide +kernel⟩

private lemma main58 : Ext [(3, 2), (5, 1), (7, 1), (487, 2), (499, 1)] 521 0 3 :=
  run_sound chk58.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit59 : List (List ℕ) :=
  []

private def chk59 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 2)] 74708235 148297968 499 499 wit59).isSome = true) := ⟨by decide +kernel⟩

private lemma main59 : Ext [(3, 2), (5, 1), (7, 1), (487, 2)] 499 499 4 :=
  run_sound chk59.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit60 : List (List ℕ) :=
  []

private def chk60 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 2)] 74708235 148297968 501 503 wit60).isSome = true) := ⟨by decide +kernel⟩

private lemma main60 : Ext [(3, 2), (5, 1), (7, 1), (487, 2)] 501 503 4 :=
  run_sound chk60.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit61 : List (List ℕ) :=
  [[528, 138, 454, 504, 468, 225, 298, 153, 5, 6, 1, 0],
  [491, 542, 106, 440, 163, 298, 293, 145, 10, 8],
  [552, 548, 541, 514, 346, 504, 443, 440, 433, 153, 11, 0],
  [551, 548, 543, 514, 504, 442, 89, 298, 154, 153, 11, 7, 3, 0]]

private def chk61 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 2)] 74708235 148297968 503 509 wit61).isSome = true) := ⟨by decide +kernel⟩

private lemma main61 : Ext [(3, 2), (5, 1), (7, 1), (487, 2)] 503 509 4 :=
  run_sound chk61.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit62 : List (List ℕ) :=
  []

private def chk62 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (487, 2)] 74708235 148297968 509 0 wit62).isSome = true) := ⟨by decide +kernel⟩

private lemma main62 : Ext [(3, 2), (5, 1), (7, 1), (487, 2)] 509 0 4 :=
  run_sound chk62.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit63 : List (List ℕ) :=
  []

private def chk63 : PLift ((go 5 [(3, 2), (5, 1), (7, 1)] 315 624 487 487 wit63).isSome = true) := ⟨by decide +kernel⟩

private lemma main63 : Ext [(3, 2), (5, 1), (7, 1)] 487 487 5 :=
  run_sound chk63.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit64 : List (List ℕ) :=
  []

private def chk64 : PLift ((go 5 [(3, 2), (5, 1), (7, 1)] 315 624 489 491 wit64).isSome = true) := ⟨by decide +kernel⟩

private lemma main64 : Ext [(3, 2), (5, 1), (7, 1)] 489 491 5 :=
  run_sound chk64.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit65 : List (List ℕ) :=
  [[334, 347, 343, 337, 336, 70, 203, 200, 196, 193, 10, 8, 5, 7, 2, 0],
  [190, 360, 348, 346, 344, 270, 288, 202, 106, 199, 193, 10, 5, 6, 1, 0],
  [368, 364, 361, 346, 343, 267, 211, 200, 196, 10, 5, 6, 1, 0],
  [368, 362, 361, 298, 149, 144, 196, 8, 4, 3],
  [368, 360, 347, 346, 338, 336, 312, 296, 290, 288, 202, 106, 199, 97, 3, 0],
  [188, 361, 360, 339, 84, 203, 202, 194, 193, 8, 2, 3],
  [365, 182, 346, 178, 171, 250, 202, 197, 10, 8, 9, 3],
  [365, 186, 346, 175, 336, 298, 154, 289, 202, 195, 11, 8, 1, 0],
  [365, 347, 258, 295, 126, 199, 97, 10, 5, 2],
  [369, 360, 143, 336, 298, 152, 288, 240, 98, 11, 2, 3],
  [189, 360, 348, 346, 232, 295, 150, 202, 104, 193, 10, 9, 6, 0],
  [367, 351, 177, 337, 252, 75, 52, 8, 2, 3],
  [367, 361, 346, 177, 168, 153, 37, 30, 7, 2],
  [187, 360, 348, 346, 255, 208, 200, 15, 3, 0],
  [184, 360, 348, 346, 168, 149, 288, 202, 106, 98, 192, 10, 7, 3],
  [362, 360, 180, 344, 338, 336, 312, 298, 153, 289, 202, 104, 194, 10, 8, 7],
  [362, 346, 176, 170, 298, 149, 147, 203, 104, 192, 96, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [455, 361, 179, 163, 386, 105, 192, 10, 7, 2, 1, 0],
  [552, 532, 490, 385, 104, 18, 7, 6, 1, 0],
  [368, 367, 325, 337, 298, 250, 249, 203, 194, 193, 192, 8, 4, 0],
  [368, 361, 360, 346, 345, 337, 336, 293, 289, 240, 195, 11, 7, 6],
  [284, 360, 347, 338, 169, 295, 288, 202, 199, 193, 10, 8, 7, 1],
  [365, 363, 180, 267, 203, 198, 2, 3],
  [353, 347, 345, 336, 296, 148, 101, 193, 10, 8],
  [185, 346, 344, 340, 294, 106, 195, 10, 8, 5, 9, 7, 4, 2, 6, 0],
  [369, 360, 348, 346, 341, 174, 113, 202, 200, 194, 192, 10, 8, 5, 4, 3],
  [189, 360, 180, 175, 336, 149, 203, 200, 99, 10, 8, 7, 3, 0],
  [367, 360, 179, 338, 293, 145, 58, 97, 5, 0],
  [364, 360, 348, 346, 175, 168, 149, 145, 202, 195, 11, 8, 1, 0],
  [362, 361, 170, 43, 200, 10, 8, 7, 3, 0],
  [362, 360, 346, 305, 298, 250, 81, 199, 195, 10, 8, 5, 9, 7],
  [363, 346, 267, 247, 200, 194, 97, 7, 3, 0],
  [346, 316, 144, 104, 13, 6, 1, 0],
  [368, 360, 348, 163, 289, 200, 199, 194, 11, 10, 8, 1],
  [188, 360, 348, 346, 86, 298, 297, 289, 202, 106, 56, 192, 96, 9, 2, 1],
  [365, 361, 311, 87, 200, 196, 192, 10, 8, 5, 6, 0],
  [281, 346, 322, 343, 337, 264, 288, 200, 100, 10, 8, 5, 9, 7, 1, 0],
  [369, 360, 180, 309, 296, 147, 202, 196, 192, 10, 7, 2],
  [369, 340, 298, 153, 288, 202, 200, 99, 8, 7, 2, 0],
  [367, 182, 347, 176, 337, 299, 248, 203, 194, 192, 96, 10, 4, 0],
  [283, 179, 175, 155, 202, 200, 26, 1],
  [352, 310, 298, 247, 107, 105, 10, 8, 5, 9, 6, 0],
  [362, 347, 236, 148, 202, 200, 195, 10, 9, 2],
  [182, 347, 343, 337, 155, 124, 197, 97, 10, 8, 4, 1],
  [349, 336, 112, 58, 192, 96, 6, 0]]

private def chk65 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (503, 1)] 38820451005 77366016000 505 541 wit65).isSome = true) := ⟨by decide +kernel⟩

private lemma main65 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (503, 1)] 505 541 2 :=
  run_sound chk65.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit66 : List (List ℕ) :=
  [[369, 361, 360, 176, 298, 248, 39, 192, 96, 8, 7, 1],
  [367, 182, 343, 336, 312, 298, 82, 243, 197, 194, 11, 10, 8, 6],
  [367, 360, 348, 305, 111, 194, 192, 10, 8, 5, 3, 0],
  [364, 360, 348, 346, 341, 336, 84, 146, 200, 195, 48, 4, 1, 0],
  [364, 346, 94, 315, 243, 202, 200, 196, 192, 6, 1, 0],
  [362, 347, 344, 337, 242, 202, 106, 199, 10, 7, 3, 0],
  [347, 342, 298, 250, 295, 288, 202, 106, 57, 10, 9, 2],
  [367, 360, 347, 305, 154, 202, 199, 195, 192, 9],
  [364, 360, 347, 94, 258, 295, 78, 202, 201, 193, 10, 8, 5, 9, 7, 6],
  [362, 360, 348, 343, 84, 290, 288, 203, 202, 192, 10, 0],
  [362, 344, 298, 81, 202, 106, 102, 7, 4, 0],
  [361, 95, 270, 82, 243, 202, 200, 199, 192, 4, 6, 0],
  [282, 95, 270, 82, 38, 52, 192, 10, 7, 0],
  [276, 90, 298, 250, 290, 202, 199, 195, 11, 10, 5, 2, 6, 0]]

private def chk66 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (503, 1)] 38820451005 77366016000 541 0 wit66).isSome = true) := ⟨by decide +kernel⟩

private lemma main66 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (503, 1)] 541 0 2 :=
  run_sound chk66.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit67 : List (List ℕ) :=
  [[552, 273, 528, 252, 243, 202, 196, 299, 56, 8, 7, 6, 1, 0],
  [538, 528, 117, 442, 106, 303, 148, 9, 2, 1]]

private def chk67 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (503, 2)] 19526686855515 38915259552000 505 0 wit67).isSome = true) := ⟨by decide +kernel⟩

private lemma main67 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (503, 2)] 505 0 2 :=
  run_sound chk67.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit68 : List (List ℕ) :=
  []

private def chk68 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 77177835 153504000 501 503 wit68).isSome = true) := ⟨by decide +kernel⟩

private lemma main68 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 501 503 3 :=
  run_sound chk68.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit69 : List (List ℕ) :=
  []

private def chk69 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 77177835 153504000 505 509 wit69).isSome = true) := ⟨by decide +kernel⟩

private lemma main69 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 505 509 3 :=
  run_sound chk69.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit70 : List (List ℕ) :=
  [[368, 364, 360, 347, 273, 297, 289, 203, 197, 194, 96, 0],
  [284, 347, 343, 337, 298, 296, 290, 288, 240, 199, 30, 5, 2, 0],
  [365, 326, 92, 298, 296, 295, 289, 288, 200, 196, 11, 8, 9, 3],
  [329, 346, 91, 298, 225, 202, 200, 199, 18, 9, 1, 0],
  [369, 181, 344, 336, 168, 292, 288, 240, 202, 106, 20, 10],
  [189, 360, 347, 344, 336, 298, 296, 292, 288, 202, 106, 201, 192, 11, 10, 7, 3, 0],
  [367, 362, 177, 290, 288, 59, 192, 10, 7, 2, 1, 0],
  [367, 361, 346, 322, 338, 336, 298, 293, 291, 202, 55, 9, 6, 0],
  [364, 346, 176, 168, 295, 219, 53, 8, 4, 0],
  [362, 348, 174, 298, 296, 290, 288, 202, 101, 192, 96, 10, 5, 6, 1, 0],
  [279, 309, 296, 290, 200, 199, 96, 11, 8, 2, 6, 0],
  [361, 177, 337, 153, 288, 194, 192, 10, 8, 5, 7, 3],
  [188, 275, 337, 81, 202, 29, 10, 5, 4, 3],
  [365, 186, 346, 340, 298, 296, 246, 10, 8, 5, 9, 7, 4, 0],
  [185, 360, 347, 317, 227, 202, 200, 11, 6, 0],
  [369, 346, 322, 177, 227, 288, 194, 193, 10, 8, 7, 0],
  [367, 326, 342, 296, 145, 200, 193, 10, 9, 2],
  [367, 330, 343, 298, 292, 106, 98, 5, 1, 0],
  [367, 360, 94, 212, 202, 106, 102, 7],
  [184, 95, 336, 298, 296, 38, 100, 11, 8, 7, 6, 0],
  [182, 346, 309, 296, 62, 197, 193, 0],
  [181, 343, 174, 119, 241, 199, 192, 96, 7, 6],
  [347, 94, 336, 298, 250, 65, 199, 198, 10, 5],
  [285, 260, 296, 79, 197, 192, 96, 11, 5, 6, 1, 0],
  [367, 347, 176, 298, 293, 78, 200, 194, 192, 10, 8, 5, 9, 7, 4, 1],
  [364, 347, 310, 336, 298, 290, 288, 202, 106, 199, 102, 4, 6, 0],
  [362, 360, 343, 339, 298, 250, 81, 202, 106, 57, 11, 10, 7, 2, 1, 0],
  [182, 346, 274, 135, 249, 36, 192, 96, 10, 5],
  [360, 348, 167, 337, 299, 221, 202, 56, 192, 8, 2, 3],
  [364, 346, 322, 273, 336, 84, 244, 202, 104, 192],
  [362, 275, 46, 288, 202, 199, 194, 10, 8, 7, 4, 0],
  [361, 347, 344, 91, 312, 218, 196, 192, 96, 8, 7, 2, 1, 0],
  [360, 180, 340, 264, 289, 202, 106, 56, 193, 8, 4, 0],
  [538, 502, 528, 490, 273, 394, 77, 240, 11, 8, 6, 0],
  [538, 514, 530, 528, 488, 363, 386, 299, 56, 10, 8, 5, 9, 7, 4, 2, 6, 1]]

private def chk70 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (509, 1)] 39283518015 78287040000 511 0 wit70).isSome = true) := ⟨by decide +kernel⟩

private lemma main70 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (509, 1)] 511 0 2 :=
  run_sound chk70.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit71 : List (List ℕ) :=
  [[539, 528, 487, 483, 442, 106, 339, 296, 52, 11, 8, 4, 6, 0]]

private def chk71 : PLift ((go 2 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (509, 2)] 19995310669635 39848256864000 511 0 wit71).isSome = true) := ⟨by decide +kernel⟩

private lemma main71 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1), (509, 2)] 511 0 2 :=
  run_sound chk71.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit72 : List (List ℕ) :=
  []

private def chk72 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 77177835 153504000 509 509 wit72).isSome = true) := ⟨by decide +kernel⟩

private lemma main72 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 509 509 3 :=
  run_sound chk72.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit73 : List (List ℕ) :=
  []

private def chk73 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 77177835 153504000 511 521 wit73).isSome = true) := ⟨by decide +kernel⟩

private lemma main73 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 511 521 3 :=
  run_sound chk73.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit74 : List (List ℕ) :=
  [[329, 360, 346, 166, 336, 47, 150, 202, 28, 10, 8, 7],
  [369, 360, 348, 239, 298, 296, 217, 201, 25, 7],
  [367, 186, 346, 139, 130, 289, 202, 201, 11, 7, 4, 0],
  [367, 346, 322, 341, 337, 46, 288, 216, 99, 10, 9, 0],
  [364, 347, 341, 336, 299, 40, 202, 106, 31, 8, 7, 3],
  [184, 180, 237, 336, 226, 289, 203, 200, 100, 11, 9, 1],
  [182, 167, 336, 312, 298, 222, 200, 199, 193, 192, 8, 7, 4, 0],
  [538, 251, 480, 395, 153, 289, 11, 7],
  [364, 325, 161, 298, 297, 288, 29, 10, 7, 1],
  [366, 347, 344, 254, 65, 203, 196, 192, 11, 10, 4, 1],
  [360, 347, 346, 88, 125, 202, 99, 8],
  [360, 95, 337, 220, 202, 199, 193, 11, 8, 9, 3, 0],
  [538, 507, 329, 216, 434, 301, 147, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [364, 347, 339, 299, 291, 202, 106, 200, 51, 8, 3, 0],
  [363, 346, 322, 341, 337, 298, 295, 289, 103, 10, 8, 5, 4, 3],
  [455, 347, 486, 389, 202, 106, 197, 195, 10, 7, 4, 0],
  [539, 530, 445, 439, 394, 146, 50, 10, 5, 2],
  [538, 532, 528, 274, 251, 219, 197, 194, 192, 10, 5, 6, 1, 0],
  [538, 513, 528, 485, 394, 201, 298, 296, 98, 7, 4, 0],
  [539, 533, 529, 395, 480, 442, 159, 50, 8, 4],
  [538, 536, 499, 369, 443, 440, 433, 298, 296, 288, 10, 1]]

private def chk74 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 77177835 153504000 521 0 wit74).isSome = true) := ⟨by decide +kernel⟩

private lemma main74 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 1)] 521 0 3 :=
  run_sound chk74.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit75 : List (List ℕ) :=
  [[552, 269, 529, 515, 247, 504, 456, 442, 105, 296, 290, 288, 144, 10, 8, 2, 1, 0],
  [538, 530, 528, 132, 125, 504, 456, 442, 105, 298, 82, 291, 10, 5, 2, 0],
  [539, 535, 135, 394, 504, 443, 320, 81, 11, 10, 8, 0],
  [538, 272, 205, 457, 173, 299, 149, 289, 24, 2, 6, 0],
  [539, 526, 515, 237, 442, 364, 298, 296, 292, 289, 6, 0],
  [538, 526, 525, 514, 466, 187, 106, 432, 48, 290, 289, 10, 8, 5, 9, 7, 4, 2, 6, 0]]

private def chk75 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (499, 2)] 38511739665 76598803008 501 0 wit75).isSome = true) := ⟨by decide +kernel⟩

private lemma main75 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (499, 2)] 501 0 3 :=
  run_sound chk75.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit76 : List (List ℕ) :=
  []

private def chk76 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 1)] 154665 307008 493 499 wit76).isSome = true) := ⟨by decide +kernel⟩

private lemma main76 : Ext [(3, 2), (5, 1), (7, 1), (491, 1)] 493 499 4 :=
  run_sound chk76.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit77 : List (List ℕ) :=
  []

private def chk77 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 1)] 154665 307008 501 503 wit77).isSome = true) := ⟨by decide +kernel⟩

private lemma main77 : Ext [(3, 2), (5, 1), (7, 1), (491, 1)] 501 503 4 :=
  run_sound chk77.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit78 : List (List ℕ) :=
  [[368, 362, 360, 348, 347, 344, 343, 337, 336, 68, 203, 197, 198, 11, 8, 1],
  [365, 362, 360, 344, 337, 298, 295, 203, 200, 199, 195, 8, 9, 1],
  [365, 361, 347, 346, 340, 229, 290, 289, 202, 106, 196, 10, 3, 0],
  [369, 361, 347, 92, 228, 199, 194, 8, 6, 0],
  [189, 360, 348, 346, 236, 298, 77, 203, 20, 10, 8, 7, 6, 0],
  [367, 186, 84, 288, 203, 196, 192, 10, 8, 5, 9, 7, 4, 2, 6, 1],
  [367, 361, 360, 344, 170, 295, 288, 202, 106, 199, 192, 10, 4, 0],
  [187, 360, 347, 338, 336, 83, 291, 202, 52, 10, 2, 3],
  [362, 360, 346, 178, 162, 296, 290, 202, 106, 103, 10, 8, 7, 1],
  [363, 173, 298, 296, 289, 200, 196, 192, 5, 3],
  [539, 533, 361, 401, 168, 213, 202, 199, 102, 11, 8, 4],
  [540, 530, 528, 180, 395, 391, 384, 299, 101, 291, 10, 8, 5, 7],
  [365, 366, 347, 346, 340, 154, 203, 200, 55, 10, 8, 4, 6, 0],
  [365, 360, 275, 299, 298, 63, 103, 12, 1, 0],
  [369, 360, 346, 322, 343, 339, 299, 296, 295, 63, 199, 193, 11, 10, 7, 6, 1, 0],
  [189, 91, 298, 296, 295, 202, 200, 55, 2, 3],
  [367, 361, 347, 344, 338, 337, 298, 126, 196, 7, 2, 0],
  [367, 360, 180, 86, 81, 199, 10, 8, 5, 9, 4, 3],
  [364, 360, 348, 346, 261, 298, 46, 197, 192, 96, 11, 2],
  [182, 311, 215, 288, 202, 106, 20, 192, 10, 9],
  [181, 346, 260, 295, 147, 202, 200, 103, 192, 10, 8, 5, 9, 4, 1, 0],
  [367, 363, 276, 343, 339, 298, 44, 200, 196, 193, 11, 9, 6, 0],
  [364, 360, 347, 274, 336, 312, 298, 293, 288, 240, 202, 106, 201, 193, 11, 5, 4, 0],
  [362, 360, 276, 255, 295, 288, 202, 56, 49, 2],
  [363, 344, 337, 264, 290, 288, 104, 192, 96, 10, 8, 5, 2, 0],
  [361, 346, 338, 265, 292, 288, 202, 194, 10, 8, 5, 9, 7, 1],
  [362, 360, 263, 336, 248, 73, 199, 54, 10, 8, 5, 7, 2, 0],
  [279, 94, 298, 82, 289, 202, 197, 193, 11, 2, 1, 0],
  [552, 535, 531, 249, 71, 193, 297, 10, 8, 5, 9, 4, 1, 0],
  [417, 490, 110, 440, 436, 432, 298, 296, 295, 13, 4, 3]]

private def chk78 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (503, 1)] 77796495 154732032 505 521 wit78).isSome = true) := ⟨by decide +kernel⟩

private lemma main78 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (503, 1)] 505 521 3 :=
  run_sound chk78.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit79 : List (List ℕ) :=
  [[369, 361, 347, 346, 343, 134, 298, 294, 101, 11, 10, 4],
  [189, 360, 346, 337, 46, 72, 11, 8, 9, 0],
  [367, 360, 346, 322, 317, 38, 202, 194, 192, 10, 8, 9, 2, 1],
  [364, 360, 263, 298, 292, 288, 202, 106, 195, 8, 2, 0],
  [362, 360, 347, 142, 336, 312, 298, 224, 288, 202, 106, 200, 48, 0],
  [350, 308, 298, 295, 240, 11, 7, 0],
  [361, 346, 345, 300, 289, 104, 24, 2, 1, 0],
  [362, 361, 348, 162, 292, 288, 240, 192, 96, 10, 5, 6, 1, 0],
  [325, 160, 298, 68, 202, 196, 192, 96, 11, 4]]

private def chk79 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (503, 1)] 77796495 154732032 521 523 wit79).isSome = true) := ⟨by decide +kernel⟩

private lemma main79 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (503, 1)] 521 523 3 :=
  run_sound chk79.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit80 : List (List ℕ) :=
  [[362, 360, 347, 341, 337, 298, 250, 290, 241, 201, 192, 96, 10, 8, 4, 1],
  [311, 295, 147, 199, 99, 5, 2, 3]]

private def chk80 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (503, 1)] 77796495 154732032 523 0 wit80).isSome = true) := ⟨by decide +kernel⟩

private lemma main80 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (503, 1)] 523 0 3 :=
  run_sound chk80.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit81 : List (List ℕ) :=
  [[552, 269, 265, 392, 60, 296, 292, 288, 10, 9, 1, 0],
  [533, 528, 515, 512, 112, 442, 43, 78, 10, 9, 2, 1]]

private def chk81 : PLift ((go 3 [(3, 2), (5, 1), (7, 1), (491, 1), (503, 2)] 39131636985 77830519104 505 0 wit81).isSome = true) := ⟨by decide +kernel⟩

private lemma main81 : Ext [(3, 2), (5, 1), (7, 1), (491, 1), (503, 2)] 505 0 3 :=
  run_sound chk81.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit82 : List (List ℕ) :=
  []

private def chk82 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 1)] 154665 307008 503 503 wit82).isSome = true) := ⟨by decide +kernel⟩

private lemma main82 : Ext [(3, 2), (5, 1), (7, 1), (491, 1)] 503 503 4 :=
  run_sound chk82.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit83 : List (List ℕ) :=
  []

private def chk83 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 1)] 154665 307008 505 509 wit83).isSome = true) := ⟨by decide +kernel⟩

private lemma main83 : Ext [(3, 2), (5, 1), (7, 1), (491, 1)] 505 509 4 :=
  run_sound chk83.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit84 : List (List ℕ) :=
  [[367, 362, 360, 347, 235, 298, 292, 288, 240, 198, 10, 8, 2, 0],
  [367, 361, 360, 346, 238, 298, 250, 292, 288, 202, 194, 193, 24, 6, 1, 0],
  [364, 346, 343, 342, 295, 288, 240, 202, 106, 201, 192, 96, 7, 6],
  [362, 346, 344, 338, 229, 295, 202, 197, 192, 11, 8, 7, 4, 0],
  [361, 239, 336, 295, 289, 202, 194, 9],
  [360, 347, 343, 159, 296, 150, 200, 199, 193, 10, 8, 5, 9, 7, 2, 3],
  [363, 347, 344, 339, 251, 291, 36, 198, 12, 4],
  [361, 346, 322, 257, 293, 207, 194, 193, 8, 9, 3, 0]]

private def chk84 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 1)] 154665 307008 509 0 wit84).isSome = true) := ⟨by decide +kernel⟩

private lemma main84 : Ext [(3, 2), (5, 1), (7, 1), (491, 1)] 509 0 4 :=
  run_sound chk84.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit85 : List (List ℕ) :=
  [[552, 272, 542, 263, 257, 258, 437, 432, 15, 7],
  [550, 141, 133, 106, 504, 370, 362, 299, 296, 295, 42, 2],
  [551, 269, 514, 130, 504, 396, 29, 296, 290, 11, 9, 6],
  [550, 548, 542, 540, 514, 512, 232, 189, 432, 291, 11, 8, 9, 0],
  [276, 135, 176, 191, 432, 360, 41, 10, 8, 3],
  [143, 542, 540, 103, 118, 432, 46, 289, 288, 4]]

private def chk85 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 2)] 75940515 150741552 493 503 wit85).isSome = true) := ⟨by decide +kernel⟩

private lemma main85 : Ext [(3, 2), (5, 1), (7, 1), (491, 2)] 493 503 4 :=
  run_sound chk85.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit86 : List (List ℕ) :=
  [[552, 548, 270, 514, 512, 193, 220, 48, 289, 10, 8, 7, 6, 0],
  [548, 136, 515, 256, 362, 298, 296, 74, 10, 4]]

private def chk86 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 2)] 75940515 150741552 503 509 wit86).isSome = true) := ⟨by decide +kernel⟩

private lemma main86 : Ext [(3, 2), (5, 1), (7, 1), (491, 2)] 503 509 4 :=
  run_sound chk86.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit87 : List (List ℕ) :=
  []

private def chk87 : PLift ((go 4 [(3, 2), (5, 1), (7, 1), (491, 2)] 75940515 150741552 509 0 wit87).isSome = true) := ⟨by decide +kernel⟩

private lemma main87 : Ext [(3, 2), (5, 1), (7, 1), (491, 2)] 509 0 4 :=
  run_sound chk87.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit88 : List (List ℕ) :=
  []

private def chk88 : PLift ((go 5 [(3, 2), (5, 1), (7, 1)] 315 624 491 491 wit88).isSome = true) := ⟨by decide +kernel⟩

private lemma main88 : Ext [(3, 2), (5, 1), (7, 1)] 491 491 5 :=
  run_sound chk88.down (by decide) (by decide) (by decide) (by decide) (by decide)

private def wit89 : List (List ℕ) :=
  []

private def chk89 : PLift ((go 5 [(3, 2), (5, 1), (7, 1)] 315 624 493 499 wit89).isSome = true) := ⟨by decide +kernel⟩

private lemma main89 : Ext [(3, 2), (5, 1), (7, 1)] 493 499 5 :=
  run_sound chk89.down (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma mainE : Ext [(3, 2), (5, 1), (7, 1)] 487 499 5 :=
  ext_split (ext_peel (p := 487) (E := 2) (by norm_num) (by decide) (main63) (main64) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main24) (main25) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main4) (main5) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main0) (main1)) (main2), main3]) (by decide)) (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main10) (main11) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main6) (main7)) (main8), main9]) (by decide)) (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main15) (main16) (fun e he0 heE => by interval_cases e; exacts [ext_split (main12) (main13), main14]) (by decide)))) (ext_split (ext_split (main17) (main18)) (main19)), ext_split (ext_split (main20) (ext_split (main21) (main22))) (main23)]) (by decide)) (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main39) (main40) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main30) (main31) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main26) (main27)) (main28), main29]) (by decide)) (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main34) (main35) (fun e he0 heE => by interval_cases e; exacts [main32, main33]) (by decide))) (main36), ext_split (main37) (main38)]) (by decide)) (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main48) (main49) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main43) (main44) (fun e he0 heE => by interval_cases e; exacts [main41, main42]) (by decide)) (main45)) (main46), main47]) (by decide)))) (main50), ext_split (ext_split (ext_peel (p := 491) (E := 1) (by norm_num) (by decide) (main55) (main56) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main51) (ext_split (main52) (main53))) (main54)]) (by decide)) (ext_split (ext_peel (p := 499) (E := 1) (by norm_num) (by decide) (main59) (main60) (fun e he0 heE => by interval_cases e; exacts [ext_split (main57) (main58)]) (by decide)) (main61))) (main62)]) (by decide)) (ext_peel (p := 491) (E := 2) (by norm_num) (by decide) (main88) (main89) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_peel (p := 499) (E := 2) (by norm_num) (by decide) (main76) (main77) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main68) (main69) (fun e he0 heE => by interval_cases e; exacts [ext_split (main65) (main66), main67]) (by decide)) (ext_peel (p := 509) (E := 2) (by norm_num) (by decide) (main72) (main73) (fun e he0 heE => by interval_cases e; exacts [main70, main71]) (by decide))) (main74), main75]) (by decide)) (ext_peel (p := 503) (E := 2) (by norm_num) (by decide) (main82) (main83) (fun e he0 heE => by interval_cases e; exacts [ext_split (ext_split (main78) (main79)) (main80), main81]) (by decide))) (main84), ext_split (ext_split (main85) (main86)) (main87)]) (by decide))

private lemma leafW : WCloses [(3, 2, true), (5, 1, true), (7, 1, true)] 487 499 5 (10 ^ 21) := by
  intro xs ys hU ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  exact mainE ys hU hys hlen hpr hpw hlt hW hD

end Erdos470S165A

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := Erdos470S165A.leafW
