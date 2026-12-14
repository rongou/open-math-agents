import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1

-- Adapted from @intellicoins1 (#67161), building on @npnelson (#59078), @manolosake (#54006), @MacChan1203 (#53501) and @adammcarter.
namespace OMA.FiveMissing37
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem root_index_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ q+1 = 2^k*5^j := by
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) leaf
  refine ⟨k, j, ?_, ?_, he⟩
  · by_contra h
    have hk : k = 0 := by omega
    have ho := Nat.odd_iff.1 (hq.odd_of_ne_two hq2)
    have hf := Nat.odd_iff.1 ((by decide : Odd (5 : ℕ)).pow (n := j))
    simp only [hk, pow_zero, one_mul] at he
    omega
  · by_contra h
    have heven : Even (k+j) := Nat.not_odd_iff_even.1 h
    obtain ⟨m, hm⟩ := heven
    have modEq : q+1 ≡ 1 [MOD 3] := calc
      q+1 = 2^k*5^j := he
      _ ≡ 2^k*2^j [MOD 3] := (Nat.ModEq.refl _).mul ((by decide : 5 ≡ 2 [MOD 3]).pow j)
      _ = 2^(k+j) := (pow_add _ _ _).symm
      _ = (2^2)^m := by rw [hm, ← pow_mul]; congr 1; omega
      _ ≡ 1^m [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow m
      _ = 1 := one_pow m
    have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by change (q+1)%3=1%3 at modEq; omega)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 d).symm

private theorem parent_form {q r : ℕ} (pq : q.Prime) (hq : q ≠ 2) (pr : r.Prime)
    (hr : r ≠ 2) (hd : r ∣ 1+q) : ∃ t : ℕ, 0 < t ∧ 1+q = 2*t*r := by
  obtain ⟨u,hu⟩ := pq.odd_of_ne_two hq
  have he : 2 ∣ 1+q := ⟨u+1, by omega⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  have hnr : ¬ 2 ∣ r := fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).1 h).symm
  obtain ⟨t,ht⟩ := (Nat.prime_two.dvd_mul.1 he).resolve_left hnr
  refine ⟨t, ?_, by rw [hk, ht]; ring⟩
  by_contra! ht0
  simp [show t=0 by omega] at ht
  simp [ht] at hk

-- The default potential bounds the weight of any odd support prime.
private def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

private def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

private def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

private theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).2
    linarith
  · rfl

private theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

-- The first K possible parents are tested individually. The remaining parents share a geometric bound.
private def maxList (b : ℚ) (xs : List ℚ) : ℚ := xs.foldr max b

private theorem maxList_base (b : ℚ) (xs : List ℚ) : b ≤ maxList b xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right ..)

private theorem le_maxList_of_mem {x b : ℚ} {xs : List ℚ} (h : x ∈ xs) :
    x ≤ maxList b xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.1 h with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

private def primeParent (r i : ℕ) : ℕ := 2*(i+1)*r-1

private def parentTail (K r : ℕ) : ℚ :=
  let n := (2*((K:ℚ)+1)*r)
  n/(n-2)

private def windowValue (permitted : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ) (r : ℕ) : ℚ :=
  maxList (parentTail K r) ((List.range K).map fun i =>
    let q := primeParent r i
    if permitted q then abundance q * w q else 1)

private theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

private theorem tail_dominates {q r K : ℕ} (hq : 2<q) (hr : 2<r)
    (h : 2*(K+1)*r ≤ 1+q) : abundance q*potential q ≤ parentTail K r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have he : 2*((K:ℚ)+1)*r ≤ 1+q := by exact_mod_cast h
  have hk : 0 ≤ (K:ℚ)*r := by positivity
  have hz : (q:ℚ)≠0 := by linarith
  have id : abundance q*potential q = ((q:ℚ)+1)/((q:ℚ)-1) := by
    simp only [abundance, potential, if_pos hq]
    field_simp
  simp only [id, parentTail]
  apply (div_le_div_iff₀ (by linarith) (by nlinarith)).2
  nlinarith

private theorem parent_window_bound (P : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ)
    (hle : ∀ n, w n ≤ potential n) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (hd : r ∣ 1+q) (hp : P q = true) : abundance q*w q ≤ windowValue P K w r := by
  have q2 : 2 < q := by have h := pq.two_le; omega
  have r2 : 2 < r := by have h := pr.two_le; omega
  obtain ⟨t,ht,he⟩ := parent_form pq oq pr orr hd
  by_cases h : t ≤ K
  · have hi : t-1 < K := by omega
    have he' : primeParent r (t-1) = q := by
      simp only [primeParent, show t-1+1=t by omega]
      omega
    apply le_maxList_of_mem
    apply List.mem_map.2
    refine ⟨t-1, List.mem_range.2 hi, ?_⟩
    simp only [he', hp, if_true]
  · apply (mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)).trans
    apply (tail_dominates q2 r2 (K := K) ?_).trans (maxList_base ..)
    rw [he]
    exact Nat.mul_le_mul_right r (by omega)

-- An entry stores the prime, the search width, and the improved upper bound.
private def profileWeight (rows : List (ℕ × ℕ × ℚ)) (p : ℕ) : ℚ :=
  match rows.find? (fun e => e.1 == p) with
  | some e => e.2.2
  | none => potential p

private def permittedParent (c : ℕ) (D : Finset ℕ) (q : ℕ) : Bool :=
  decide (¬q ∣ c ∧ q ∉ D) &&
    (List.range 31).all (fun i => decide (q ≤ i+2 ∨ ¬(i+2) ∣ q))

private theorem permittedParent_of_prime {q c : ℕ} {D : Finset ℕ} (hp : q.Prime)
    (hc : ¬q ∣ c) (hD : q ∉ D) : permittedParent c D q = true := by
  simp only [permittedParent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hc, hD⟩, ?_⟩
  intro i _
  by_cases hi : q ≤ i+2
  · exact Or.inl hi
  · refine Or.inr fun hd => ?_
    rcases (Nat.dvd_prime hp).1 hd with e | e <;> omega

private theorem child_size {q r : ℕ} (pq : q.Prime) (oq : q ≠ 2)
    (pr : r.Prime) (orr : r ≠ 2) (h : r ∣ 1+q) : 2*r ≤ 1+q := by
  simpa only [Nat.add_comm 1 q] using
    two_mul_le pr orr pq oq (by simpa only [Nat.add_comm 1 q] using h)

private def fiveProfileOK (P : ℕ → Bool) (rows : List (ℕ × ℕ × ℚ)) : Bool :=
  rows.all fun e => decide (1 ≤ e.2.2 ∧ e.2.2 ≤ potential e.1 ∧
    (e.1 = 3 ∨ windowValue P e.2.1 (profileWeight rows) e.1 ≤ e.2.2))

private theorem fiveProfile_bounds {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
    (h : fiveProfileOK P rows = true) (p : ℕ) :
    1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
  unfold profileWeight
  cases he : rows.find? (fun e => e.1 == p) with
  | none => exact ⟨potential_ge_one _,le_rfl⟩
  | some e =>
    have eq : e.1 = p := by
      simpa using List.find?_some (p := fun e : ℕ × ℕ × ℚ => e.1 == p) he
    have hv := List.all_eq_true.1 h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    exact ⟨hv.1,eq ▸ hv.2.1⟩

private theorem fiveProfile_child {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
    (h : fiveProfileOK P rows = true) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (div : r ∣ 1+q) (permitted : P q = true) (r3 : r ≠ 3) :
    abundance q*profileWeight rows q ≤ profileWeight rows r := by
  have lepot (x : ℕ) := (fiveProfile_bounds h x).2
  cases he : rows.find? (fun e => e.1 == r) with
  | none =>
    have key : profileWeight rows r = potential r := by simp only [profileWeight,he]
    rw [key]
    apply (mul_le_mul_of_nonneg_left (lepot q) (by unfold abundance; positivity)).trans
    apply charge_le_at_floor (by have := pq.two_le; omega) (by have := pr.two_le; omega)
    exact child_size pq oq pr orr div
  | some e =>
    have eq : e.1 = r := by
      simpa using List.find?_some (p := fun e : ℕ × ℕ × ℚ => e.1 == r) he
    have hv := List.all_eq_true.1 h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    have hb := parent_window_bound P e.2.1 (profileWeight rows) lepot pq oq pr orr div permitted
    have key : profileWeight rows r = e.2.2 := by simp only [profileWeight,he]
    rw [key]
    exact hb.trans (eq ▸ hv.2.2.resolve_left (fun h3 => r3 (eq.symm.trans h3)))

private def fiveLargeSourcePermitted (p : ℕ) : Bool :=
  decide (p=3 ∨ p%3=1 ∨ 5000≤p) && permittedParent 1 ∅ p &&
    decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) && decide (p ≠ 37)

-- Each row is checked against all permitted small parents and its infinite tail.
private def fiveLargeSourceRows : List (ℕ × ℕ × ℚ) :=
[
  ⟨3, 0, (5001/4999 : ℚ)⟩,
  ⟨7, 1, (12/11 : ℚ)⟩,
  ⟨13, 5, (78/77 : ℚ)⟩,
  ⟨19, 5, (304/301 : ℚ)⟩,
  ⟨31, 1, (155/152 : ℚ)⟩,
  ⟨61, 4, (305/304 : ℚ)⟩,
  ⟨79, 1, (632/625 : ℚ)⟩,
  ⟨103, 2, (309/308 : ℚ)⟩,
  ⟨127, 1, (254/253 : ℚ)⟩,
  ⟨151, 1, (302/301 : ℚ)⟩,
  ⟨157, 1, (628/625 : ℚ)⟩,
  ⟨199, 1, (796/793 : ℚ)⟩,
  ⟨313, 1, (626/625 : ℚ)⟩,
  ⟨397, 1, (794/793 : ℚ)⟩,
  ⟨487, 1, (974/973 : ℚ)⟩,
  ⟨499, 0, (499/498 : ℚ)⟩
]

private theorem five_large_source_profile_checked :
    fiveProfileOK fiveLargeSourcePermitted fiveLargeSourceRows = true := by
  decide +kernel

-- The finite rectangle uses exact weights at small primes and the default bound at large indices.
private def fiveRootFactor (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤2000 then
      if 0 < p ∧ permittedParent 1 ∅ p = true then abundance p*profileWeight fiveLargeSourceRows p else 1
    else terminalFactor p
  else 1

private def fiveRootRectangle : ℚ :=
  ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveRootFactor i j

private def fiveRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^14)+1/(4*(5:ℚ)^6))

private theorem five_large_source_numeric_gap :
    (4/3 : ℚ)*(5001/4999)*(1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
      fiveRootRectangle/(1-fiveRootTailLoss) < 2 := by
  decide +kernel

private theorem five_large_source_permitted_of_prime {p : ℕ} (prime : p.Prime) (pass : decide (p ≠ 37) = true)
    (cases : p=3 ∨ p%3=1 ∨ 5000≤p) : fiveLargeSourcePermitted p = true := by
  simp only [fiveLargeSourcePermitted,Bool.and_eq_true,decide_eq_true_eq]
  have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
    by_cases le : p≤d
    · exact Or.inl le
    · refine Or.inr fun div => ?_
      rcases (Nat.dvd_prime prime).1 div with one | eq <;> omega
  exact ⟨⟨⟨⟨cases,permittedParent_of_prime prime prime.not_dvd_one (by simp)⟩,
    gate 41 (by decide)⟩,gate 43 (by decide)⟩,of_decide_eq_true pass⟩

private theorem abundance_eq_one_add_inv {p : ℕ} (pos : 0<p) :
    abundance p = 1+1/(p:ℚ) := by
  unfold abundance
  rw [add_div,div_self (by exact_mod_cast pos.ne')]

-- The master chain estimate turns the balance equation into a lower bound on the root product.
private theorem five_kernel_profile_leaf_bound {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, fiveLargeSourcePermitted p = true)
    (no3 : ∀ p ∈ P, ¬ 3 ∣ p+1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q := by
  let β (p : ℕ) := abundance p*profileWeight fiveLargeSourceRows p
  have hB (p : ℕ) (hp : p ∈ P) :
      1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have bounds := fiveProfile_bounds five_large_source_profile_checked p
    have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
    have apos : 0≤abundance p := by unfold abundance; positivity
    constructor
    · rw [← abundance_eq_one_add_inv (prime p hp).1.pos]
      exact le_mul_of_one_le_right apos bounds.1
    · change abundance p*profileWeight fiveLargeSourceRows p ≤ terminalFactor p
      rw [← charge_eq p2]
      exact mul_le_mul_of_nonneg_left bounds.2 apos
  have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
      (1+1/(r:ℚ))*β p ≤ β r := by
    have step := fiveProfile_child five_large_source_profile_checked (prime p hp).1 (prime p hp).2
      (prime r hr).1 (prime r hr).2 (by simpa [Nat.add_comm] using div)
      (permitted p hp) (fun e => no3 p hp (e ▸ div))
    have nonneg : 0≤abundance r := by unfold abundance; positivity
    have scaled := mul_le_mul_of_nonneg_left step nonneg
    simpa only [β,abundance_eq_one_add_inv (prime r hr).1.pos] using scaled
  obtain ⟨L,sub,leaves,bound⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime
      (fun c cp div => Finset.mem_singleton.2
        ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).1 (cp.dvd_of_dvd_pow div))) (by positivity) balance β hB
      (fun p hp r hr div _ _ => h4 p hp r hr div)
  refine ⟨L,sub,?_,?_⟩
  · intro q hq c cp odd div
    exact Finset.mem_singleton.1 (leaves q hq c cp odd div)
  · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using bound

private def rootWeight (q : ℕ) : ℚ := abundance q * profileWeight fiveLargeSourceRows q

private theorem rootWeight_nonneg (q : ℕ) : 0 ≤ rootWeight q :=
  mul_nonneg (by unfold abundance; positivity)
    (zero_le_one.trans (fiveProfile_bounds five_large_source_profile_checked q).1)

private theorem rootWeight_one {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight q := by
  have pos : (0 : ℚ) < q := by exact_mod_cast hq
  apply one_le_mul_of_one_le_of_one_le _ (fiveProfile_bounds five_large_source_profile_checked q).1
  unfold abundance
  exact (one_le_div pos).2 (by linarith)

private theorem rootWeight_le {q : ℕ} (hq : 2 < q) : rootWeight q ≤ terminalFactor q := by
  rw [← charge_eq hq]
  exact mul_le_mul_of_nonneg_left (fiveProfile_bounds five_large_source_profile_checked q).2
    (by unfold abundance; positivity)

private theorem rootFactor_one (k j : ℕ) : 1 ≤ fiveRootFactor k j := by
  unfold fiveRootFactor
  dsimp only
  split_ifs with ho hcut hp
  · exact rootWeight_one hp.1
  · rfl
  · unfold terminalFactor
    have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
    exact (one_le_div (by linarith)).2 (by linarith)
  · rfl

private theorem rootWeight_le_factor {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight q ≤ fiveRootFactor k j := by
  have ep : 2^k*5^j-1=q := by omega
  have accepted : 0 < q ∧ permittedParent 1 ∅ q = true :=
    ⟨hq.pos, permittedParent_of_prime hq hq.not_dvd_one (by simp)⟩
  simp only [fiveRootFactor, ep, if_pos ho, if_pos accepted]
  split
  · exact le_rfl
  · exact rootWeight_le (lt_of_le_of_ne hq.two_le hq2.symm)

-- Distinct roots occupy distinct cells because their indices recover q + 1.
private theorem rectangle_root_product (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 14 ∧ J q < 7 ∧
      Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight q ≤ fiveRootRectangle := by
  let key (q : ℕ) := (K q, J q)
  let F (x : ℕ × ℕ) := fiveRootFactor x.1 x.2
  have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
    intro q hq r hr eq
    have hk : K q = K r := congrArg Prod.fst eq
    have hj : J q = J r := congrArg Prod.snd eq
    have e := (index q hq).2.2.2.2
    rw [hk, hj, ← (index r hr).2.2.2.2] at e
    omega
  have sub : S.image key ⊆ (Finset.Icc 1 14) ×ˢ (Finset.range 7) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨(index q hq).1, (index q hq).2.1⟩,
      Finset.mem_range.2 (index q hq).2.2.1⟩
  calc
    _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg q)
      (fun q hq => rootWeight_le_factor (hp q hq).1 (hp q hq).2
        (index q hq).2.2.2.1 (index q hq).2.2.2.2)
    _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
    _ ≤ ∏ x ∈ (Finset.Icc 1 14) ×ˢ (Finset.range 7), F x :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun x _ => zero_le_one.trans (rootFactor_one x.1 x.2)) (fun x _ _ => rootFactor_one x.1 x.2)
    _ = _ := Finset.prod_product _ _ F

private def fiberCap (j : ℕ) : ℚ :=
  let u : ℕ := 2^14*5^j
  (u : ℚ)/((u : ℚ)-2)

-- Beyond the first-index cutoff, bound each of the seven second-index fibers separately.
private theorem large_first_index_product (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, 2 < q)
    (index : ∀ q ∈ S, 14 < K q ∧ J q < 7 ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight q ≤ ∏ j ∈ Finset.range 7, fiberCap j := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 7) (g := J)
    (fun q hq => Finset.mem_range.2 (index q hq).2.1) rootWeight]
  refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg q) ?_
  intro j _
  let T := S.filter fun q => J q = j
  have sub : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg q)
      (fun q hq => rootWeight_le (hp q (sub hq)))
    _ ≤ fiberCap j := by
      have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
      apply fiber_bound (u := 2^14*5^j) (by omega)
      intro q hq
      have eq := (Finset.mem_filter.1 hq).2
      obtain ⟨hk, _, he⟩ := index q (sub hq)
      refine ⟨K q - 14, by omega, ?_⟩
      calc
        q+1 = 2^(K q)*5^j := eq ▸ he
        _ = 2^(K q-14)*(2^14*5^j) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

-- The rectangle and its two disjoint tails cover all roots other than three.
private theorem product_non_three (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (ne_three : ∀ q ∈ S, q ≠ 3)
    (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∏ q ∈ S, rootWeight q ≤ fiveRootRectangle/(1-fiveRootTailLoss) := by
  choose! K J form using (fun q hq =>
    root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
  let C := S.filter fun q => J q < 7
  let Z := S.filter fun q => ¬ J q < 7
  let D := C.filter fun q => K q ≤ 14
  let T := C.filter fun q => ¬ K q ≤ 14
  have csub : C ⊆ S := Finset.filter_subset _ _
  have zsub : Z ⊆ S := Finset.filter_subset _ _
  have dsub : D ⊆ C := Finset.filter_subset _ _
  have tsub : T ⊆ C := Finset.filter_subset _ _
  have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
  have rect := rectangle_root_product D K J (fun q hq => prime q (csub (dsub hq))) (by
    intro q hq
    obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
    exact ⟨hk, (Finset.mem_filter.1 hq).2, (Finset.mem_filter.1 (dsub hq)).2, ho, he⟩)
  have tailK := large_first_index_product T K J (fun q hq => gt q (csub (tsub hq))) (by
    intro q hq
    exact ⟨lt_of_not_ge (Finset.mem_filter.1 hq).2, (Finset.mem_filter.1 (tsub hq)).2,
      (form q (csub (tsub hq))).2.2⟩)
  have tailJ : ∏ q ∈ Z, rootWeight q ≤ (5:ℚ)^7/((5:ℚ)^7-3) := by
    refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg q)
      (fun q hq => rootWeight_le (gt q (zsub hq)))).trans ?_
    apply zleaf_bound (z := 5) (by decide) 7 (by decide)
    intro q hq
    obtain ⟨hk, _, he⟩ := form q (zsub hq)
    exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.1 hq).2, he⟩
  have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight q := Finset.prod_nonneg fun q _ => rootWeight_nonneg q
  have rect_nn := (nn D).trans rect
  have cap_nn := (nn T).trans tailK
  have caps : (∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3)) ≤
      1/(1-fiveRootTailLoss) := by decide +kernel
  calc
    _ = (∏ q ∈ C, rootWeight q)*(∏ q ∈ Z, rootWeight q) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 7) rootWeight).symm
    _ = ((∏ q ∈ D, rootWeight q)*(∏ q ∈ T, rootWeight q))*(∏ q ∈ Z, rootWeight q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 14) rootWeight]
    _ ≤ (fiveRootRectangle*(∏ j ∈ Finset.range 7, fiberCap j))*((5:ℚ)^7/((5:ℚ)^7-3)) :=
      mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
    _ = fiveRootRectangle*((∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3))) := mul_assoc _ _ _
    _ ≤ fiveRootRectangle*(1/(1-fiveRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
    _ = _ := by ring

private theorem five_kernel_root_product_bound (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q) ≤
      (4/3 : ℚ)*(5001/4999)*fiveRootRectangle/(1-fiveRootTailLoss) := by
  let S := L.filter fun q => ¬q=3
  have sub : S ⊆ L := Finset.filter_subset _ _
  have rest := product_non_three S (fun q hq => prime q (sub hq))
    (fun _ hq => (Finset.mem_filter.1 hq).2) (fun q hq => leaf q (sub hq))
  have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight q ≤ (4/3:ℚ)*(5001/4999) := by
    rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
      decide +kernel
    · rw [Finset.prod_empty]
      norm_num
  calc
    _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight q)*(∏ q ∈ S, rootWeight q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) rootWeight).symm
    _ ≤ (4/3:ℚ)*(5001/4999)*(fiveRootRectangle/(1-fiveRootTailLoss)) :=
      mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg q) (by norm_num)
    _ = _ := by ring

-- Apply the root estimate to the squarefree part of the unitary-perfect integer.
private theorem profile_leaf_lower {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (a_min : 20 ≤ padicValNat 2 n) (e_min : 41 ≤ n.factorization 5)
    (gateP : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → decide (p ≠ 37) = true)
    (large : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q+1) :
    ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        ∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ))
  have nz := perfect.2.ne'
  have five_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.2
    ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((repeated 5).2 rfl).2.2,nz⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
      n.factorization p = 1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact p5 ((repeated p).1 ⟨prime,p2,(prime.pow_dvd_iff_le_factorization nz).2 (by omega)⟩)
  obtain ⟨prime,balance⟩ := kernel_balance_one perfect five_mem (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have permits (p : ℕ) (hp : p ∈ P) : fiveLargeSourcePermitted p = true := by
    obtain ⟨erased,not_five⟩ := Finset.mem_filter.1 hp
    have pmem := Finset.mem_of_mem_erase erased
    have p2 := Finset.ne_of_mem_erase erased
    have p5 : p ≠ 5 := fun e => not_five (Finset.mem_singleton.2 e)
    have pp := (prime p hp).1
    apply five_large_source_permitted_of_prime pp (gateP p pmem p2 p5)
    by_cases p3 : p=3
    · exact Or.inl p3
    by_cases one : p%3=1
    · exact Or.inr (Or.inl one)
    have nzmod : p%3 ≠ 0 := fun h => p3
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).1 (Nat.dvd_of_mod_eq_zero h)).symm)
    exact (large p pmem p2 p5 (by omega)).elim
  obtain ⟨L,sub,leaves,bound⟩ := five_kernel_profile_leaf_bound prime balance permits (by
    intro p hp
    obtain ⟨erased,not_five⟩ := Finset.mem_filter.1 hp
    exact large p (Finset.mem_of_mem_erase erased) (Finset.ne_of_mem_erase erased)
      (fun eq => not_five (Finset.mem_singleton.2 eq)))
  refine ⟨L,fun q hq => prime q (sub hq),leaves,?_⟩
  have seed5 : (1+(5:ℚ)^n.factorization 5)/(5:ℚ)^n.factorization 5 =
      1+1/(5:ℚ)^n.factorization 5 := by rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at bound
  have coeff (b : ℚ) (hb : 1 ≤ b) {i j : ℕ} (h : i ≤ j) :
      1 + 1/b^j ≤ 1 + 1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have weights : 0 ≤ ∏ q ∈ L, abundance q * profileWeight fiveLargeSourceRows q := by
    apply Finset.prod_nonneg
    intro p _
    exact mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (fiveProfile_bounds five_large_source_profile_checked p).1)
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (coeff 2 (by norm_num) a_min) (coeff 5 (by norm_num) e_min)
      (by positivity) (by positivity)) weights)


theorem bound_with_profile {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (e_min : 41 ≤ n.factorization 5) (gateP : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → decide (p ≠ 37) = true)
    (large : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q+1) :
    padicValNat 2 n ≤ 19 := by
  by_contra! h
  obtain ⟨L,prime,leaf,lower⟩ := profile_leaf_lower perfect repeated
    (by omega) e_min gateP large
  have upper := five_kernel_root_product_bound L prime leaf
  have contradiction : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ _ := mul_le_mul_of_nonneg_left upper
      (by positivity : (0:ℚ) ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41))
    _ = (4/3 : ℚ)*(5001/4999)*(1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        fiveRootRectangle/(1-fiveRootTailLoss) := by ring
    _ < 2 := five_large_source_numeric_gap
  exact (lt_irrefl _ contradiction)

end OMA.FiveMissing37

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1.H4 := by
  refine ⟨19, ?_⟩
  intro n perfect repeated e_min e_odd e_residue e_prime a_min a_residue a_prime core clean unique absent37
  apply OMA.FiveMissing37.bound_with_profile perfect repeated (by omega)
  · intro p hp _ _
    exact decide_eq_true (fun e => absent37 (e ▸ hp))
  · exact clean
