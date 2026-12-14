import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1

/-! After cancelling the eight prescribed primes, the unused odd factors are 5, 11, 13 and 17.
A least remaining prime consumes the odd part of its successor and enters the unused list.
To bound the remaining abundance, attach each successor to an internal prime factor whenever
possible. The terminal primes below a cutoff are enumerated and the higher chains telescope.
A path cannot receive a successor at a ruled-out multiple: for each root we check the
first three even multiples minus one for compositeness. This sharpens its contribution
to j(p+1)/(jp-1), where 2jp-1 is the first remaining possibility.
The finite table contains proper divisors for discarded candidates. All table entries and all
search branches are checked in the kernel.

The path and Mersenne bounds are from @adammcarter's parent reduction. The resource
interpretation also appears in @nocluetoday's work, and the common-denominator cutoff follows
@alanaut24's Bernoulli estimate. @ruben-deev independently checked the bounded search and
described prioritizing internal factors in note 348709. @manolosake independently checked
the initial cancellation. The intervals, witnesses and traversal here are specific to this leaf.
-/
-- uses note #348709

namespace SixFactorGap
open Finset
open scoped BigOperators

private def fixed : Finset ℕ := {5, 7, 11, 13, 17, 23, 137, 547}

private theorem cancel_fixed (P : Finset ℕ) (contains : fixed ⊆ P) (a : ℕ)
    (ledger : (∏ p ∈ P, (p + 1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p)
    (below : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * ∏ p ∈ P, p)
    (near : 2^256 * 4374 * (∏ p ∈ P, p) ≤ (2^256+1) * 2188 * ∏ p ∈ P, (p+1)) :
    let Q := P \ fixed
    (∏ q ∈ Q, (q+1)) ∣ 2^a * 12155 * ∏ q ∈ Q,q ∧
    32768 * (∏ q ∈ Q, (q+1)) < 36465 * ∏ q ∈ Q,q ∧
    2^256 * 36465 * (∏ q ∈ Q,q) ≤ (2^256+1) * 32768 * ∏ q ∈ Q,(q+1) := by
  dsimp only
  have hsucc := Finset.prod_sdiff (f := fun q : ℕ => q+1) contains
  have hprime := Finset.prod_sdiff (f := fun q : ℕ => q) contains
  have herase : fixed.erase 547 ⊆ P.erase 547 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, contains (Finset.mem_erase.mp hp).2⟩
  have hsplit := Finset.prod_sdiff (f := fun q : ℕ => q) herase
  have hset : P.erase 547 \ fixed.erase 547 = P \ fixed := by
    ext q
    by_cases e : q = 547
    · subst q
      simp [fixed]
    · simp [Finset.mem_sdiff, Finset.mem_erase, e]
  rw [hset] at hsplit
  rw [show (∏ q ∈ fixed, (q+1)) = 263447396352 by decide +kernel] at hsucc
  rw [show (∏ q ∈ fixed, q) = 146652250745 by decide +kernel] at hprime
  rw [show (∏ q ∈ fixed.erase 547, q) = 268102835 by decide +kernel] at hsplit
  rw [← hsucc, ← hsplit] at ledger
  rw [← hsucc, ← hprime] at below near
  constructor
  · obtain ⟨w, hw⟩ := ledger
    refine ⟨16384*w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16079553)
    calc
      _ = 2^a * 3^6 * ((∏ q ∈ P \ fixed, q) * 268102835) := by ring
      _ = _ := hw.trans (by ring)
  constructor <;> omega

private theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

private theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
    (separate : Disjoint R F) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
  have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
    rw [Finset.prod_union separate]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
    factorProduct (R ∪ F) prime r] using val

private def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
private theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,hm,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hm] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
    (by
      intro p hp q hq eq
      exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 eq)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
private def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

private theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

private theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

private structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  distinct : O.Nodup
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^64 * A * (∏ q ∈ R,q) ≤ (2^64+1) * B * ∏ q ∈ R,(q+1)

private theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    List.nodup_cons.mpr ⟨pnot,s.distinct.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
private def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^64*A / (A*2^64-B*(2^64+1))
private def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^64+1)*B*(U+1)^(E+1) < 2^64*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
private theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

private theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^64+1) < A*2^64) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^64
  let b := B*(2^64+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^64*A = (2*e+4)*(A*2^64) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

private theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  rw [←ids] at hled
  have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (s.primes q h).1) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
  rw [List.toFinset_card_of_nodup s.distinct] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^64+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^64*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

private theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]
/-- Small prime factors are checked in bulk. Larger factors in a row are stored
as base-64 digits, with the seventh bit indicating a following digit. -/

private def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0, s)
  | k + 1, s =>
    let v := s % 64
    if v < 32 then (v, s / 64) else
      let tail := readVar k (s / 64)
      (v % 32 + 32 * tail.1, tail.2)

private def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p % f == 0)

private theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq | eq <;> obtain ⟨low, high⟩ := h.1 <;> omega

private def P3000 : ℕ := 0x5a83f8529991073a3a0aedefc2fd99d81c07211f112f2a200cc01dde04a0dd83bf859cb2189cf40e53ed283240e3f62e09c493805bc46caa2212ea88460beabdfcd4cd1b7835ced868f335b1ba7a5b5866696a3cb11abaef9cfa570d62cf97cab7389544b507238b2f38e5003758974d021b6d8c4765e65e86987d18514f4820720fb888c564b8541210937d45c1a731a450eeac34c97a2bbd0349f0c8af819092cd563261cb3a5419578fc18048eababbe05c3ce1f853e1a181e13d06fb0e79901f7efec92d48fdef36941387b49fec25fbbe87bb4b7558750de439b9dccab84c8a1ef6f68609a651cc1807f0f25e310c8aeb512d36019971f7593b8468abe231538829d7ea8c292fc7fbfab4242f07671b4e366a6a5200b1d0b2b382d7b4d4911250f916b08c9761b0ee91c029c58a7c27863b439ba28047bb117681e8021d8f829016ada136375ddc984088bc9fa2295507f4baeb5d74de4ac9b0ac2119ead75066fbe81481cbcb43559fc6fde7257b48fef2c8bbfe78d0703264177cdb0260f7a18baf9780d4bf5940d95ae4e2e507e01a901a2bfb74fa7c7601e07be62c92c2e45e4f13a1726d57b272f96c9de841bb3477972f4f92645e07876d48886c575e5d3f862da8f55da824a7d12cc5cc22f799874f06f73b8b17bec28ddc9f4934d7fddeacd81163ecca0071b13a0e2d4abe8ef3162de9935fd56498ba568ce9fba2e067095d9660c57bfb33ae8d7d79ba

private def verifyCell (p s : ℕ) : Bool × ℕ :=
  let g := Nat.gcd p 2305567963945518424753102147331756070
  if properFactor p g then (true, s) else
    let g2 := Nat.gcd p P3000
    if properFactor p g2 then (true, s) else
      let factor := readVar 16 s
      (properFactor p factor.1, factor.2)

private theorem verifyCell_sound {p s : ℕ} (hp : p.Prime)
    (ok : (verifyCell p s).1 = true) : False := by
  simp [verifyCell, noFactor hp] at ok

private def verifyRow : ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, cert => (true, cert)
  | k + 1, hm, b, cert =>
    if hm % 2 == 1 then verifyRow k (hm / 2) (2 * b) cert
    else
      let cell := verifyCell (b - 1) cert
      if cell.1 then verifyRow k (hm / 2) (2 * b) cell.2 else (false, cell.2)

private theorem verifyRow_sound : ∀ k hm b cert j : ℕ,
    j < k → (verifyRow k hm b cert).1 = true → (2 ^ j * b - 1).Prime → (hm / 2 ^ j) % 2 = 1
  | 0, _, _, _, _, h, _, _ => by omega
  | k + 1, hm, b, cert, 0, _, h, hp => by
    simp only [pow_zero, one_mul, Nat.div_one] at hp ⊢
    unfold verifyRow at h
    split at h
    · rename_i hm1; exact beq_iff_eq.mp hm1
    · dsimp only at h
      split at h
      · rename_i hc; exact False.elim (verifyCell_sound hp hc)
      · cases h
  | k + 1, hm, b, cert, j + 1, small, h, hp => by
    have eq : 2 ^ (j + 1) * b = 2 ^ j * (2 * b) := by rw [pow_succ]; ring
    rw [eq] at hp
    have hdiv : hm / 2 ^ (j + 1) = (hm / 2) / 2 ^ j := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hdiv]
    unfold verifyRow at h
    split at h
    · exact verifyRow_sound k (hm / 2) (2 * b) cert j (by omega) h hp
    · dsimp only at h
      split at h
      · exact verifyRow_sound k (hm / 2) (2 * b) _ j (by omega) h hp
      · cases h

private def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
private def jump (p : ℕ) : ℕ :=
  if knownComposite (2 * p - 1) then
    if knownComposite (4 * p - 1) then
      if knownComposite (6 * p - 1) then 4 else 3
    else 2
  else 1

private def maskToHits : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | _, 0, _ => []
  | k + 1, hm + 1, b =>
    let rest := maskToHits k ((hm + 1) / 2) (2 * b)
    if (hm + 1) % 2 == 1 then (b - 1, jump (b - 1)) :: rest else rest

private theorem maskToHits_mem : ∀ k hm b j : ℕ, j < k → (hm / 2 ^ j) % 2 = 1 →
    (2 ^ j * b - 1, jump (2 ^ j * b - 1)) ∈ maskToHits k hm b
  | 0, _, _, _, h, _ => by omega
  | k + 1, 0, _, _, _, h => by simp at h
  | k + 1, hm + 1, b, 0, _, h => by
    simp only [pow_zero, one_mul, Nat.div_one] at h ⊢
    simp [maskToHits, h]
  | k + 1, hm + 1, b, j + 1, small, h => by
    have eq : 2 ^ (j + 1) * b = 2 ^ j * (2 * b) := by rw [pow_succ]; ring
    have hdiv : (hm + 1) / 2 ^ (j + 1) = ((hm + 1) / 2) / 2 ^ j := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hdiv] at h
    have ih := maskToHits_mem k ((hm + 1) / 2) (2 * b) j (by omega) h
    rw [← eq] at ih
    simp only [maskToHits]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

private theorem maskToHits_agree : ∀ k hm b e, e ∈ maskToHits k hm b → e.2 = jump e.1
  | 0, _, _, _, h => by simp [maskToHits] at h
  | k + 1, 0, _, _, h => by simp [maskToHits] at h
  | k + 1, hm + 1, b, e, h => by
    simp only [maskToHits] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact maskToHits_agree k ((hm + 1) / 2) (2 * b) e h
    · exact maskToHits_agree k ((hm + 1) / 2) (2 * b) e h

private structure RowData where
  w : ℕ
  k : ℕ
  hits : List (ℕ × ℕ)
  deriving Inhabited

private def RowData.valid (r : RowData) : Prop :=
  ∃ hm cert, r.hits = maskToHits r.k hm (2 * r.w) ∧ (verifyRow r.k hm (2 * r.w) cert).1 = true

private theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.distinct,
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

private def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

private theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

private theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
    ¬ (2*j*p-1).Prime := by
  intro prime
  have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
    Bool.false_ne_true ((noFactor hp _).symm.trans h)
  by_cases a : knownComposite (2*p-1) = true
  · by_cases b : knownComposite (4*p-1) = true
    · by_cases c : knownComposite (6*p-1) = true
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
        · exact bad _ c prime
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
    · simp [jump,a,b] at lt
      obtain rfl : j=1 := by omega
      exact bad _ a prime
  · simp [jump,a] at lt
    omega

private theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

private def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

private theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

private theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

private theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

private theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

private theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

private theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

private theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,hled⟩ := s.ledger
  rw [←ids] at hled
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
    (Finset.mem_union.mp hq).elim (pr q) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by by_contra h; rw [if_neg h] at b; omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos (info hp hr h2 hd).1] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
    intro p hp q hq eq
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
    exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
      hr h2 (hf p).1 (eq ▸ (hf q).1))
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.distinct)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
private structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ


private def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2 ^ (r.k + 1) * w) then
    some ((r.hits.filter (fun z => decide (L ≤ z.1 ∧ z.1 < H) && (decide (547 < z.1) || decide (z.1 ∉ fixed)))).map
      (fun z => ⟨z.1, w, kept, z.2⟩))
  else none

private theorem entries_complete {r : RowData} {w L H p i : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid) (ip : 1 ≤ i) (eq : p + 1 = 2 ^ i * w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (out : entries r w L H kept = some xs) :
    (⟨p, w, kept, jump p⟩ : Entry) ∈ xs := by
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at yes
    obtain ⟨tag, cap⟩ := yes
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have small : j < r.k := by
      by_contra! h
      have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r.k + 1 ≤ j + 1))
      omega
    have peq : 2 ^ j * (2 * w) - 1 = p := by rw [← mul_assoc, ← pow_succ, ← eq]; omega
    obtain ⟨hm, cert, hhits, hcert⟩ := ok
    rw [tag] at hhits hcert
    have hm1 := verifyRow_sound r.k hm (2 * w) cert j small hcert (peq ▸ hp)
    have hmem : (p, jump p) ∈ r.hits := by
      rw [hhits, ← peq]
      exact maskToHits_mem r.k hm (2 * w) j small hm1
    exact List.mem_map.mpr ⟨(p, jump p), List.mem_filter.mpr ⟨hmem, by simp [lo, hi, nf]⟩, rfl⟩
  · contradiction

private def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

private theorem gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
    ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
      (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
      ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
  | [],d,_,_,kept,xs,_,h,_,yes => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨xs,by simpa [gather] using yes,fun _ h => h⟩
  | c::cs,d,_,_,kept,xs,pos,h,le,yes => by
    have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some left =>
      have lsub : ∀ e ∈ left, e ∈ xs := by
        by_cases cut : H < 2*(c*d)
        · simp [gather,el,cut] at yes
          exact fun e he => yes ▸ he
        · cases er : gather f H cs (c*d) kept with
          | none => simp [gather,el,cut,er] at yes
          | some right =>
            simp [gather,el,cut,er] at yes
            exact fun e he => yes ▸ List.mem_append_left _ he
      rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le el
        exact ⟨ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
          fun e he => lsub e (sub e he)⟩
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        have hv : 0 < v := by
          have rhs : cs.prod = v*W.prod := (split_resources hw).2
          apply Nat.pos_of_ne_zero
          intro hz
          exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
        have eq : d*(c*v)=(c*d)*v := by ring
        rw [eq] at le ⊢
        have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
        cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,er,not_lt_of_ge low] at yes
        | some right =>
          simp [gather,el,er,not_lt_of_ge low] at yes
          obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le er
          exact ⟨ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩

private def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

private theorem gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
    (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.j = jump e.p) :
    ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.j = jump e.p
  | [],d,kept,xs,yes => leaf d kept xs yes
  | c::cs,d,kept,xs,yes => by
    intro e he
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some l =>
      by_cases small : H < 2*(c*d)
      · simp [gather,el,small] at yes
        exact gather_agree H leaf cs d (c::kept) l el e (yes.symm ▸ he)
      · cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,small,er] at yes
        | some r =>
          simp [gather,el,small,er] at yes
          rw [←yes] at he
          exact (List.mem_append.mp he).elim (gather_agree H leaf cs d (c::kept) l el e)
            (gather_agree H leaf cs (c*d) kept r er e)


private theorem collect_agree {pool : ℕ → RowData} (ok : ∀ w, (pool w).valid)
    {L H : ℕ} {O : List ℕ} {xs : List Entry} (yes : collect pool L H O = some xs) :
    ∀ e ∈ xs, e.j = jump e.p := by
  apply gather_agree H _ O 1 [] xs yes
  intro w kept ys out
  unfold entries at out
  split at out
  · cases out
    intro e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    obtain ⟨hm, _, hhits, _⟩ := ok w
    have hzm := (List.mem_filter.mp hz).1
    rw [hhits] at hzm
    exact maskToHits_agree _ _ _ z hzm
  · contradiction

private theorem collect_complete {pool : ℕ → RowData} (valid : ∀ w, (pool w).valid)
    {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry} (pos : ∀ c ∈ O, 0 < c)
    (sp : (w, F) ∈ splits O) (ip : 1 ≤ i) (eq : p + 1 = 2 ^ i * w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (yes : collect pool L H O = some xs) :
    (⟨p, w, F.reverse, jump p⟩ : Entry) ∈ xs := by
  have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0 < 2) ip)
  simp only [pow_one] at b
  have le : 2 * (1 * w) ≤ H := by simp only [one_mul]; omega
  obtain ⟨ys, ey, sub⟩ := gather_sound pos sp le yes
  simp only [one_mul, List.append_nil] at ey
  exact sub _ (entries_complete (valid w) ip eq hp lo hi nf ey)

private theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

private theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

private theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^64*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^64+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^64*A*(H-1)^O.length*(H-3)*den ≤ (2^64+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
private def descending (a b : Entry) : Prop := b.p ≤ a.p
private instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
private instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
private instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

private def sweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool
  | [],_,_ => true
  | e::es,X,Y =>
    let X' := X*(e.j*e.p-1)
    let Y' := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (Y' < X') || test e) && sweep test U es X' Y'

private def lowerProd (xs : List Entry) := (xs.map (fun z => z.j*z.p-1)).prod
private def upperProd (xs : List Entry) := (xs.map (fun z => z.j*(z.p+1))).prod

private theorem sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.p < U) :
    ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
      X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true
  | [],_,_,h,_,_ => by simp at h
  | z::zs,X,Y,mem,bound,yes => by
    simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases List.mem_cons.mp mem with eq|inTail
    · subst z
      have ok := bound [] zs rfl
      simp only [lowerProd,upperProd,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one] at ok
      exact yes.1.resolve_left (fun bad => bad.elim (not_le_of_gt hi) (not_lt_of_ge ok))
    · apply sweep_find hi inTail _ yes.2
      intro a b eq
      have lend := bound (z::a) b (by simpa only [List.cons_append,List.cons.injEq,true_and] using eq)
      simpa only [lowerProd,upperProd,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lend

private theorem sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.p)
    (cs : List Entry) (agree : ∀ z ∈ cs, z.j=jump z.p) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
      e.p ≤ q ∧ ∃ z ∈ cs, z.p=q) :
    ∀ a b, cs.insertionSort descending = a ++ e::b →
      (2^64*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
      ((2^64+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
  intro a b eq
  have sorted := List.pairwise_insertionSort descending cs
  rw [eq] at sorted
  obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sorted
  have pa : ∀ z ∈ a, e.p ≤ z.p := fun z hz => cross z hz e (by simp)
  have rightOrder := (List.pairwise_cons.mp right).1
  let qs := (e::a).map Entry.p
  have qlow : ∀ q ∈ qs, 2 ≤ q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hz with rfl|rest
    · exact low
    · exact low.trans (pa _ rest)
  have qc : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := by
    intro q hq hh hn
    obtain ⟨le,z,hz,eqz⟩ := cover q hq hh hn
    have hz' := (List.perm_insertionSort descending cs).mem_iff.mpr hz
    rw [eq] at hz'
    rcases List.mem_append.mp hz' with first|rest
    · exact List.mem_map.mpr ⟨z,List.mem_cons_of_mem _ first,eqz⟩
    rcases List.mem_cons.mp rest with he|last
    · exact List.mem_map.mpr ⟨e,by simp,he ▸ eqz⟩
    · have zle := rightOrder z last
      exact List.mem_map.mpr ⟨e,by simp,le_antisymm le (eqz ▸ zle)⟩
  have correct (z : Entry) (hz : z ∈ e::a) : z.j=jump z.p := by
    apply agree z
    apply (List.perm_insertionSort descending cs).mem_iff.mp
    rw [eq]
    rcases List.mem_cons.mp hz with hz|hz
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hz))
    · exact List.mem_append_left _ hz
  have minus : ((e::a).map (fun z => z.j*z.p-1)) = (e::a).map (fun z => jump z.p*z.p-1) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have plus : ((e::a).map (fun z => z.j*(z.p+1))) = (e::a).map (fun z => jump z.p*(z.p+1)) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have h := reach_numbers s high qs qlow qc
  simp only [lowerProd,upperProd,minus,plus]
  simpa only [qs,List.map_map,Function.comp_def] using h
private def ordered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_ => false
  | k+1,N,t,O =>
    if cut N t O then true else
      let A := 3*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^64*A*(H-1)^O.length*(H-3)
      let Y := (2^64+1)*B*(H+1)^(O.length+1)
      decide (B*(2^64+1) < A*2^64) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) X Y)

private theorem ordered_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid)
    (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
    ∀ k N t O, ordered pool cut k N t O = true → Dead N t O
  | 0,_,_,_,h => by simp [ordered] at h
  | k+1,N,t,O,h => by
    intro R s
    by_cases done : cut N t O = true
    · exact closed N t O done R s
    let A := 3*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [ordered,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨z,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least z hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) (2^64*A*(H-1)^O.length*(H-3)) ((2^64+1)*B*(H+1)^(O.length+1))) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.p=q := by
        intro q hq hh hn
        obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
        have he := collect_complete valid pos sp ip eq (s.primes q hq).1 (lb q hq) hh (free q hq) ec
        exact ⟨least q hq,_,he,rfl⟩
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      have he := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      let e : Entry := ⟨p,w,F.reverse,jump p⟩
      have reach := sorted_reach s high e (s.primes p hp).1.two_le cs (collect_agree valid ec) cover
      have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending cs).mem_iff.mpr he) reach pass
      exact ordered_sound pool valid cut closed k _ _ _ recur _ (next_dyadic s hp least sp eq)


private def decodeRaw : ℕ → ℕ → ℕ → Bool → List (ℕ × ℕ × ℕ)
  | 0, _, _, _ => []
  | _, _, 0, _ => []
  | fuel + 1, curW, s, first =>
    let (w, s1) := if first then (curW, s) else let (dw, s') := readVar 16 s; (curW + dw, s')
    let (tag, s2) := readVar 16 s1
    let k := tag / 2
    let (hm, s3) := if tag % 2 == 1 then readVar 16 s2 else (0, s2)
    (w, k, hm) :: decodeRaw fuel w s3 false

private def seekRaw (w : ℕ) : List (ℕ × ℕ × ℕ) → RowData
  | [] => default
  | (rw, rk, rhm) :: rs =>
    if w == rw then ⟨rw, rk, maskToHits rk rhm (2 * rw)⟩
    else if w < rw then default
    else seekRaw w rs

private def validRaw : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (w, k, hm) :: rs, c =>
    let res := verifyRow k hm (2 * w) c
    res.1 && validRaw rs res.2

private theorem seekRaw_valid (w : ℕ) : ∀ rs c, validRaw rs c = true → (seekRaw w rs).valid
  | [], _, _ => ⟨0, 0, rfl, rfl⟩
  | (rw, rk, rhm) :: rs, c, h => by
    simp only [validRaw, Bool.and_eq_true] at h
    unfold seekRaw
    split
    · exact ⟨rhm, c, rfl, h.1⟩
    · split
      · exact ⟨0, 0, rfl, rfl⟩
      · exact seekRaw_valid w rs _ h.2

private inductive ChunkTree where
  | lf (w0 rb : ℕ)
  | nd (s : ℕ) (l r : ChunkTree)

private def ChunkTree.seek (w : ℕ) : ChunkTree → RowData
  | .lf w0 rb => seekRaw w (decodeRaw 16 w0 rb true)
  | .nd s l r => if w < s then l.seek w else r.seek w

private def checkTree : ChunkTree → List ℕ → Bool × List ℕ
  | .lf w0 rb, c :: cs => (validRaw (decodeRaw 16 w0 rb true) c, cs)
  | .lf _ _, [] => (false, [])
  | .nd _ l r, cs =>
    let res := checkTree l cs
    if res.1 then checkTree r res.2 else (false, res.2)

private theorem checkTree_sound : ∀ t cs, (checkTree t cs).1 = true → ∀ w, (t.seek w).valid
  | .lf w0 rb, c :: cs, h, w => seekRaw_valid w _ c h
  | .lf _ _, [], h, _ => by cases h
  | .nd s l r, cs, h, w => by
    unfold checkTree at h
    dsimp only at h
    split at h
    · rename_i hl
      unfold ChunkTree.seek
      split
      · exact checkTree_sound l cs hl w
      · exact checkTree_sound r _ h w
    · cases h

private theorem nd_valid {s : ℕ} {l r : ChunkTree}
    (hl : ∀ w, (l.seek w).valid) (hr : ∀ w, (r.seek w).valid) :
    ∀ w, ((ChunkTree.nd s l r).seek w).valid := fun w => by
  unfold ChunkTree.seek; split; exact hl w; exact hr w

private noncomputable def gt0 : ChunkTree := (.nd 0x3493 (.nd 0xaeb (.nd 0x27b (.nd 0x67 (.lf 0x1 0x40d1908a50af188862802a46060828c02c420683c442a928d029c654d3018208208a00b718106d1948248258b10a73018208350af091821a82844120822902d420608208220b318282092ad2a0b1101820aa48b70f9) (.nd 0x14f (.lf 0x67 0x220a81dca0a0a208a40a320e062060822842b5806c68189f1888627461208609280a15828208419de120820820c42e4208b110075201aa18248a5a82ad04208208039522862218a40b1) (.lf 0x14f 0xa08200ad0885918208310a5482801cd2060828901fcc122922842852420922902a4e217304811708820820c038c6528d01942a82344060817782820822801f41804a30801f464209208200a3))) (.nd 0x575 (.nd 0x403 (.lf 0x27b 0x60901ec1a945ce081d0a302941c4218a0a083183407b064060802d46060928801d4e06282007b288c22901d41e01d86220801d5004306c1208620a106442886a077) (.lf 0x403 0x853082ca060901a41a8280184c160c5f19082007306019c060828820802841d88c13690830a24a01fd02205cc112420820801cc1c041c2120061290820821073)) (.nd 0x86f (.lf 0x575 0x8820802a4288182083106f6108a00713048a08200710ae0a05460a0a20065184aa58a18a40a51a828a468c1f3821c28108208318200ab081815288820841f5804706405f1a2122820079) (.lf 0x86f 0x206730458281d38606e2208a40790784225ca120841d520a13c19108240a76011de18e060c2082a0791055d20a082082007b0fe06412020b)))) (.nd 0x1de9 (.nd 0x1303 (.nd 0xfe5 (.lf 0xaeb 0xa0a310a70827048210750ba781901148886788822901a42c0a06e042941d82b01a8406d0ec0628019cc14f1a806207d0e4122860801fc2d84) (.lf 0xfe5 0x17cc0b53d2442b4c0660f80454945c3c848210731262842208a007f0aa09c1208029c480e06e101841984aa0a01e5c230075484820069)) (.nd 0x188b (.lf 0x1303 0x1e04e81149988820802fc1a908308218a00a70e806086806d064089701d82083f11452411788815188820820860902cc191207607c12444f60885b) (.lf 0x188b 0x1090a80b00633700470762208240770a222106b0a22208a407979183006d50a07a06e06a068828801ac2a908208a1801f45e0c38292006b1280a230ad018c1c1182406b))) (.nd 0x261b (.nd 0x23bf (.lf 0x1de9 0x29018c2c0806f2aa06082006d1b6501dc2b944de060801cc3e900ac08c0a08208208b10b10762217c6b02901fc6062064101fd2060901dc3f848210670ba049) (.lf 0x23bf 0x12a8419c606091b3013c8086104086381901c02c108018c44130aa08b1604208018c2a10825065481881a903c1f01067)) (.nd 0x29db (.lf 0x261b 0x46c1a842c39900b020f0ea06080184e101a018a46cc4530ec06e06a221546060802842b88c22901f4610e20f1e831a087) (.lf 0x29db 0x10801cc58029029040620a08210751a6422801cc498463838188407d22e062801942e841c4f163fa0740623924130fa18c289))))) (.nd 0x9c55 (.nd 0x5cc5 (.nd 0x486d (.nd 0x3d15 (.lf 0x3493 0x100ab6018208208a00a178607c0a007f0e655d2a40435360683c8984075302c0f12016806730181107a2208a007906c06c122488d822562308a4067) (.lf 0x3d15 0x120920901bc80a0831801cc490188184188182082007936a0b164bd102cf8820a01193081be06049406b136060802bc3b018240750e6122c418ccc942c490e)) (.nd 0x4fff (.lf 0x486d 0x21aa306c818a45c6302b82c41cc4f04272441ade606612420901c47d8668188f07a408a08841b4c0452340b4aa0065) (.lf 0x4fff 0x520962079276101e4d8021c2f820bc31090446828d0a242054288282882207107411536a1019cc045781e088845c4d8e076072))) (.nd 0x825b (.nd 0x6e17 (.lf 0x5cc5 0x1082407907623106b2a620d48282086a073708c5d1760603c5b08820801fc490114ea8296806b128060828841ec7d88841dd4a0a0a204b0b4066064281c6a043) (.lf 0x6e17 0x681e02642e04342b8a822901a4bd02820828941ec2e848208200731a638399452206a1e42247c4a81f8e8856ccf81642870081941881241d8281b)) (.nd 0x9247 (.lf 0x825b 0x292081a88801b4d901c89a0c72e0a444c0a582083407722a507d0c0700491302200b7176082e01d03c818208208240a71ac696e08) (.lf 0x9247 0x303f81a2482406f2220727843f828607e0aa303f8e226292481d828418c58848207d2e028208019c1d82901c44d84063188c13)))) (.nd 0xf553 (.nd 0xc961 (.nd 0xa9c3 (.lf 0x9c55 0x304c888200612ec10f1ac51517c30404b090835881a5af942aa10932e2b1881bdc041e5807a17a0a08200730ae060820801c52802801cc1a88) (.lf 0xa9c3 0x89d84260287d8106f32006407c22082006b06a0b18340730abc81824063132220820881c47884553d812c1862182a023c1b6a0419d0b1181517210b)) (.nd 0xd8d9 (.lf 0xc961 0x881f0a2422941dc4c1261c1ea40d5ee09204716a109a88822901bcba84820801a4a04727e460801cccf820ae16a82ac029d7b8545206c) (.lf 0xd8d9 0x282a120fe420d018d5801e098048257d9f01820642881152b010c2bbe29cc882f8101d4c520841cd0c04a2082006f181986220746988))) (.nd 0x121b7 (.nd 0x1076f (.lf 0xf553 0x12569018207de062801ac190182482006b0ba20ed103cdc821340419c7c1006760182406306c8840e00a0601d8ac01804c01805d0c) (.lf 0x1076f 0x182006f36411b0fe2304de981d8c501bde428c019509029019438011c18e416074490264ca918a083107b37610f0e6060820841b53f048218b007d4f0220061204813)) (.nd 0x13f1b (.lf 0x121b7 0x8820801cc3f82920801a419ae0477e028d07438fd01811232460801b47f141a820b06210b13010d061b0848464ff842c1f018200654fc12081b) (.lf 0x13f1b 0x608171b2204f080f20604b4082b04248882801d4ca026380a081b3be592101ac2d981b010f382341d028018c5882))))))
private noncomputable def ct0 : List ℕ := [0x1dec7de45c792c314593f0c70c70defc31450c5070fcd0c9f459cb065a751bf1730c50c79434c30d1ca52c30c5bf7bc69b9361dc7a570c70c3,0xf10c33e2cc48c75c3168ac68308cd0d10c4a430c50aa8bd075fe9ad7d430650c34474f9fc3fc314b0cd0c7432f354e3cc5fab0c5,0x52d3558311e19fd5b5ec7afb3f7220f572ff0c3757ae71430c5326dc50d782f144add231ac5fc3,0x78c30c1a6eac4a6d62ffc1ab9ba573f9455c69c3941953bb7135,0x50ed7430f5c44ac28354790c70c50697c32c5fc5,0x51cbd430c7c471c79f90e195e9c4d41bc32b5ec76f70cb175d79,0x51aebc3078aed0f10a4ab2a43141ec19b8dc4f27,0x425a488432aedc2fe9061b45fd5f471f4d471290f3be7,0x1bb51e317c8e96b3d439cb070a394b9e331ef0c50b3f210ed260d330f3ac7,0xc50df9450cb1435a5,0x44514a8b5a41e77143c3d2bd0ff145,0x30cdd2b1e8ec7a57077cfd1c183a8470e8bc1ab7370fb316afd0f4513d,0xf3ac8d4b16d2ff143ac342b1f10cca67,0xcce43b435f2dc4a6d23bac33fd,0x64cc3630a489d0a7522ad711e31450e70e71e50eb,0x4fff428d4312b13bfb50f2e44f489c5fd3f3106dcc30c3,0x3abe48bc73e7144f43b47faece5165a6bbd18a3852a3f1e2bd6bcb,0xd31a795b96f0c8aaf1733ad,0x58b91af9b723b137064ac6fb71e916d,0x1230d6db31e98c6e6f231c430a4af306d8370ac8672ab,0x5c2f424c578dbf7f761e41e6727bcc1c64e47efb1632bd1629436f112b,0xdb7d0e5127c45b4e977,0x5b43ac78c6be8cc692f2fb127f59f58843,0x149dc33a2dc7c43eeb0ff,0x6fc6b210e8fab0ebe4b84b9c1a2084ece3335cc2873,0xcbd3313facfc2f1350c8b4306697f,0x9e45caf0e5,0x1a5060ec71de9c7ec5,0xea432b9fda9cf8370e9848e5cbcabeca51eab0ed,0x1f78c9cc5de10c48c5,0x32ceb459c3]
private def ok0 : PLift ((checkTree gt0 ct0).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt1 : ChunkTree := (.nd 0x3ffdf (.nd 0x24853 (.nd 0x1aa25 (.nd 0x15ff5 (.lf 0x14ebd 0x10da88813c05d30881578285b4240603f446892a0730a228cb0882007170816a2131e804913604d2fa0a05c491c484) (.nd 0x19175 (.lf 0x15ff5 0x648182006122242080184989081b23806e07c0a05c3e867047d298a91d166c0281d062901895d01881c0188d063d01801b48981b8282012086006f) (.lf 0x19175 0x60c01c41a88901a41982062d040651742018020670a6181bb80871340680642a48218200a75fa0530fe46090184fb014cc40f0ae508d90a1b))) (.nd 0x2002f (.nd 0x1e0f7 (.lf 0x1aa25 0x81932062817462186ba8102941f02911384813124087374160860901bdfd81b02884821063664120c418cac04a340631be162801843b045caf023fe062) (.lf 0x1e0f7 0x4a20a3007f26011907c060817181646b01d82d02c5b1f606c7ac1550a0a821b2462801cc187e0a08200692281092e80a03c99888019d4e843418fa40d)) (.nd 0x21943 (.lf 0x2002f 0x182006b0f2211a0807af844345868083fe404f0466405b2661090fe708b810651f02099843c2890065222047) (.lf 0x21943 0x190383807406bc88071166128801bddf1807cf0c0b41091320a0a9b128702836188902353d120fe06e37c20fc8188c109)))) (.nd 0x2c8ab (.nd 0x28129 (.nd 0x25ef7 (.lf 0x24853 0x788881544d8407f3ae0620ae420841ad8d05a110620454624209018c7f1276e12095b5fa0740f20a04d9d828137818a15c3e010c1d90) (.lf 0x25ef7 0x1e56206882006b5a8397e848a506506ea812c6420901e46182b829110ede0213440b5b606081d0b423006f0780628200671848130fe181e90820075)) (.nd 0x29dfb (.lf 0x28129 0x22081f0be060c1d0700a0648b88c1933848c0a48200633321156ae115064062181241b340a006b730181bfa11573c062224428543908) (.lf 0x29dfb 0x68c9022fc181878220881bc1cac081ce2289c048306c2d0881d67010b2f4049332051062a8606cd102cdc8214aa908019c5888))) (.nd 0x36031 (.nd 0x32a9d (.lf 0x2c8ab 0x4f0e22156a60530b3b81356c112c998618198c0609418419321208419c1c1454ce0182006127de8407132c078125f08820801b41a818b17c3c6210b) (.lf 0x32a9d 0x12c1f062fa128901c4ef082c4a0a1f62248a006b301b01c2c0430a8c940710a9801aa08018d5f02801ac1db8420d01bc8881d81cfe081c2c086e12)) (.nd 0x3cadb (.lf 0x36031 0x28dc1082083007706f8904d8501b7e055122a905ccdb0301866047562087078e014c28852d5988c20801bc8b81820746802c1753411dd02917) (.lf 0x3cadb 0x70cc848a582107116e602b912c1c0188ff84078a084e4060801943e32422822c41d5e06806cb8a81d06ba8a16250ee810715ee128801f41964417))))) (.nd 0x63115 (.nd 0x4bec5 (.nd 0x451f3 (.nd 0x41ddf (.lf 0x3ffdf 0x184f0182083006b0738011418f441d27e1019c4a818207ce1284cce08728221063076686401b45a01149e0c0e00a13d2b028018558018218208210ab) (.lf 0x41ddf 0x18300610ad902073c863361980a00690b6215330102aa40a0a24801b41a22102941cec060c1d7812ceb82820802841d8a0a80a182007107ea100612fa40b)) (.nd 0x49717 (.lf 0x451f3 0x1806a220641f1a7857c2d7c0a006f53a28ed08c1d736060d170ba4029aa0a083006707ac8a8287dc18cc8885d0a790206d12ed11442d14) (.lf 0x49717 0x12434607b0182488194ab902d9a9483007b664187f8282286006d4b2101b818240670e004927e05b0bba840ba05722e043260041841c7c11f))) (.nd 0x53df5 (.nd 0x51541 (.lf 0x4bec5 0x10c286822082006d2b0102876081c2a117061990542d161fc48ed140ae8080aa888801b43f9006917b90252e428841b43e884c4a02811) (.lf 0x51541 0x163a2103f81888d02d5553406895d0ae1155aa2a15d6e06064101e3804507eb828190ba460841bd6901c81f108a0069073b86734515)) (.nd 0x5953f (.lf 0x53df5 0x19ea04069e082a2c048208a00790a7a018245c1a902d691e124062801bc1a744111385207dea904c19ec045236614984342d108217d8d01811) (.lf 0x5953f 0x28152e2060820801c58282a2c05d06fe810673e6520801f52b6a0a006132222089f0b0f9054bf04a1f067982069162f018200670adb818a0069784730120820c01bc2dfe23006d)))) (.nd 0x7a569 (.nd 0x6a0f7 (.nd 0x6621d (.lf 0x63115 0x680ba80c7be401f1a132592c8892a7c186a206597b810c386406081d78281d0a8781a380a1801842b0c06688406d1be049) (.lf 0x6621d 0x607e02153902070a9c7be07622808dc048200610a6901803801146109981883f8282090194c802168e12222085e82)) (.nd 0x6e173 (.lf 0x6a0f7 0x91e9e07ee843c6b8ac600613b2681baa0602220a454dd9273c04f07e888065d810776f8703aaa2206c283007206406427a162067) (.lf 0x6e173 0x29019d8c8154ea02801ac1f029208019c7902801b42a7c195f841b4d10314747ffe160801854c222058ea2b04c2cfa41312404506af8474c157))) (.nd 0x852d9 (.nd 0x7fab3 (.lf 0x7a569 0x882806346006c3f80495e24156ec0744f6108a04071a850610e642291f4be608d3e2208200710ba41f0fd8905c283c06a370086b04) (.lf 0x7fab3 0x106d6e685c2640f332105d821c1c3630be81821648b8475691e42a101f04572303990742a702208208310a90a20a0a2082007d068a84)) (.nd 0x8a655 (.lf 0x852d9 0x11306a0a483406f2fa0534828170fae8406146204b0f2f840701018a620d112172b18766202b906e00a18310695bc2200690e7908) (.lf 0x8a655 0x48200610aee1174190464182e604baa082ce204d06c8810c3c2a120801945c222208200690b4084afe703934428c419c4a3010185af084c5b08801b41a8891f))))))
private noncomputable def ct1 : List ℕ := [0x63a46e772210eddceb43,0x11e439c3af90659371e984bd4ad29b43a230718df92b2ff,0x5ca5123727fcea6f471953830e350ff1ada47bc1e29,0x3650f11bf9af0c994aeaf,0x237b44a46ee1d478f30af82d,0xc8841d3d0e7,0xe9845d43ac5df7,0x149a96acdc69c8e45abf3e70e7,0x35249775331292bd,0x18958cc3463136d27135463,0x4eed070c55accc48bcb843,0x13941aea943def4b112ba44dfdec3,0x1a1062cbb13d175,0x59c4eb70ebdf12354ab17336f,0x222fcee791a152d5f53fd1bbac3831121e43ded0eb,0xcf234fee4ddb116bda36fecc58ad,0x4f714b9c9f4987d0f8acdc751e3,0xecc8b4b844ae312dc35,0x12ca16f2f3d0bf848f2f0ff,0x442d21f43bb3062a67,0x1aaa44df89c19bcfc4a677f5,0xfcc19f7d43b43b25,0x333dce939530c7722eeb3146875062d635ef068b77,0x1da5143fb31350f2dc3948bf5,0xfbfd7d47,0x130b451c68755e5fcae7f169f45c7d,0x1d66f41d21848e75175f45fe1,0x1aa2d44c3d144a2b1629529ef0fded5ac5f7f,0xd4ea1121fc9ef36ed52d845d334bf,0xee3b0af87972b,0x3eebcdebd]
private def ok1 : PLift ((checkTree gt1 ct1).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt2 : ChunkTree := (.nd 0x138db7 (.nd 0xd6bf7 (.nd 0xa6f2d (.nd 0x97f8d (.lf 0x93367 0x403be606852c301a7a4018c396210d9021642910a208288466811106404d0a2060c17175d901300a05418bc06e079f8281b) (.nd 0xa0927 (.lf 0x97f8d 0x6607de846e0197d02820c01c41cec1075fa1018428302307c69857c8eb2401b43f8180aca20a04c18e20430b4f847cc9860760a064ad81067) (.lf 0xa0927 0x10065071c0627a09fa180608829116ec784b780a182006f572064062d86060a0182006107ed8181107aa089208019c4a62406b020aff0806a98182406d))) (.nd 0xc44c5 (.nd 0xaaa7f (.lf 0xa6f2d 0x428820860842ad0b084c8a01802bfa0a0446505d0e77c060541c70181f7c08773c10991a7a069cf88079a825f40a0441a68115) (.lf 0xaaa7f 0x66130e08813063b20060334a0a3adc840e5c088627ccb0844ac0214987422082006d276a840e1c165f4102c2e060801ac4c6405307c4418d5810077)) (.nd 0xca6af (.lf 0xc44c5 0xe0feb120a4a824c1e6a103e7c220653a826f8184bfa41d0a8711a0182483106b60281d131c1c0760a04c2a1e06bd84743f8a) (.lf 0xca6af 0x88208019c38b4683de241d1e4c8a069d0582107566a0608193a20b0741d302200690f298e16ca8182006907cf8207cb82920067126c8406b1a0c84546b3e113079e8180d)))) (.nd 0x11006f (.nd 0xf4c03 (.nd 0xdc8e5 (.lf 0xd6bf7 0xa4641cf21131ac12881d0f7a01241c7604306c8858a5741d680660b98903c3d22703c844c1baa2200650a229fc0182006d184820069073c9c7be059) (.lf 0xdc8e5 0x10d073c843418a4230069160d814c1b6618ceba419435d010650e610b067c3c0819f228ea6a10766a0683e011b0fa08f1a6220a1f77240f)) (.nd 0xffffd (.lf 0xf4c03 0x292084284292806a4b2045072a083644131be0a482406707da9e6018019380a082007916690a801941c260a1451c78101dc7dfc0a00675fa2a14c487e082a02) (.lf 0xffffd 0x50630ba18b87a281fa8101cf2068620117e900631b898895d3bec028288019c6936281aa80855b441d0eeb94138d0243045726680482182007f))) (.nd 0x128ca5 (.nd 0x11bbc1 (.lf 0x11006f 0x488ce80a0741aa8204ff6788f60122941a41f34115f013ccf900611eb9040670a2a081a3f8a6c5b02817332082d81a0d072f90510897) (.lf 0x11bbc1 0x41841a8617de010650f488281d0798080a5c8c0e0221061067b026e00a054ae2242081f46222064cd300a0a194720a482006d076802901a46ca00680fe043)) (.nd 0x12df69 (.lf 0x128ca5 0x106d43c0430e004378285b0e19018a07c1eb042290185828482e492b8217e310e06074d1c26658292e0a406b13290a5418ee0a5a19) (.lf 0x12df69 0x22519903d292405d56c06091b3b3a16062d90346f900612720a006f2fc42092206953428b0faf8e0a8c82132060650d01c03f8281530c))))) (.nd 0x1b22cd (.nd 0x1749f7 (.nd 0x150b0b (.nd 0x1430ab (.lf 0x138db7 0x180b890e48281513bb818240a316421f168e14a171a408ac3e2310670ae0605bc12081b48a1e689a0779088208019c3f82828801942c6c51e0a0065) (.lf 0x1430ab 0x120a5982156184abe29490216e8048171013c69820b088a9190fda045c9e01644d81142b828019caf760684e3b81345f10)) (.nd 0x15a723 (.lf 0x150b0b 0x426ef888150b7f810670e7f161f6683e01065174501b280a483107506bb0886006316606e16da0213ce0a066910a1d0bae02068e86063b90) (.lf 0x15a723 0x28208019c2df421523fc82138e81654d0482506943680406f06a420841d479162e3d8284f13998198582c18aaa0083e68083cfe087277b848208019d69b211d))) (.nd 0x19ebbf (.nd 0x1925a1 (.lf 0x1749f7 0x20973c42064598a22189a1eec01246b3e12081d0668908240710e6528920901e49cac41716188291542a122841ec398291b260b0881306a55307ec7e04516ab91820071) (.lf 0x1925a1 0x420644eba0700a9f1082006f076b0288aa3c062820c01d56901d1e22082506f3e8881913c8874ad0e732082964586801243ff00a03c19b4060801a5ef88)) (.nd 0x1a5dc5 (.lf 0x19ebbf 0x5b0e9d0a077d05441a81908b95346cb20497be082de80608200670b2881820642c0190596a460901b419ae082930064062b84342b8c47a066) (.lf 0x1a5dc5 0x622f4486f828018c3aee060820801b428be401d2c18183e072062a8881d4f61609418d260c81e17ce92165f8881d0b4109be6309c362a0820067)))) (.nd 0x213cdf (.nd 0x1f6ec1 (.nd 0x1e3e89 (.lf 0x1b22cd 0x102c22064532c010c182ad10742beeb0882a06307ad011d6d920e1d866f4d828286dca0280f1fee88235c116c583c101acc41b0bc88182006113dc90819) (.lf 0x1e3e89 0x2968b6101ac1c20401bc69f60430e3f82d5b1abe888170f5f84171b90a018caa10542f7e41117d8018a00751a8e8a0b8d843e0581df00727f6064)) (.nd 0x204943 (.lf 0x1f6ec1 0x1142d20484dbe0a2127f8e07c3860621a5d121388885e84228018c4f048300a12a891a13c0a4ab006b0bbd812c2b8a070386c6e043) (.lf 0x204943 0x406542480407c4190aee02841855e827c18b40a0067224e862e80430a0d81247c26084e2e089cb8401d821b1e84060b90441d9a))) (.nd 0x23f917 (.nd 0x22544b (.lf 0x213cdf 0x20e7910124404d0464e060543fee204a30101a43e32060801aca83c0603fc0450f6d883b4120d1b16b988820801ccceec41fa960bc881820073) (.lf 0x22544b 0x2a489f47ac0c7f84206c2e36281a4599c474f843cccb205b7a0590f2605306a2254c3be0501d302860a1551d181ac60ee6e064)) (.nd 0x24fc0d (.lf 0x23f917 0x8462386dbc70a91082006313cc8198a9fe0a43c5884a206c1d818206c1a906c88844449a20a0450fe6194b81641ebc109b0c367818) (.lf 0x24fc0d 0x608190705170ae066069d02813138a018305cad640a5801943cb00516ba0a44d1c06702801844cb448aa8895b0a9d840612a1a0180d231c027be0b0063))))))
private noncomputable def ct2 : List ℕ := [0x5b54846ab1,0xf5dc39a743dbdbc23123,0x372b41d3ad51ec386f064ef3,0xb7a77cc2bb4bc8ba1429,0xcf8af,0x1fc5e86b,0xfd848b350bebc1837f43066851afdbc8eeb,0x13c8439e50f1132cc4ae9,0x578fc69f5,0x26dcad0e727707cf42aac8c68750a3e27,0x13cf90e5,0x174cc7c330e7079aed1bbcc1b67,0x121fc4fe0dc5c7d,0x175a4394312b,0x1b6726fdc1865126a43,0x5a370e6f630be8c5,0x1ac844f439e56ff8d7a33,0x3db1,0x1a4948b750fd845a2b1e3aa9,0x2e6bc6df312d94182d9c39c18f0844d73123cc3f63,0x334fc39438f3,0x19a094306ed44aa5,0x4f2cc3db50f89c6b631658438650a4c670e5,0x1290e9b49b2d339,0x2b3ac596bfcbdeb3f313b9c3931,0x53cfc30fd9d5931,0x4b651b30658fb,0x14a370e9ae956f9c1df0e44dc183ed44c30f53caf1bf,0x2229c58c38bf07f84a8e113d,0x3b43bb3,0x15c2b0eff43c370eb0ed]
private def ok2 : PLift ((checkTree gt2 ct2).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt3 : ChunkTree := (.nd 0x439de3 (.nd 0x3238c3 (.nd 0x29cf71 (.nd 0x27c7e7 (.lf 0x25c417 0x46c2eea509838402849f8182406b424e0482006b1fb8818205cbaa85098760494a19018206c1b3a41ff3e06627e060860c208028418b8288c6408583038c115) (.nd 0x28e499 (.lf 0x27c7e7 0x21e5c088018c3f946459b623006b328d041c6c9007828f4a6982220060817068d8106713df81801849f1a3942b1c143a60608170b6d02) (.lf 0x28e499 0x613c0a5be183eea11b06a3018280491759821e80b14520a13c3eae181bbc587ab25819b470ec601819fa06034ca6a0a4))) (.nd 0x2c9a2b (.nd 0x2aa801 (.lf 0x29cf71 0x18066d8482080194aa9a2e4984244934390d2408907da1c0e5d826c3ef60849a420f0be90292074383020aa960a27879047c6814) (.lf 0x2aa801 0x1c074a010c5e2a04b23da040a27038fc1132b8181dac10eca406e67fa88c1363e98262ce1806a220646b7c617b9c0e3e018b1075)) (.nd 0x2e9e8b (.lf 0x2c9a2b 0x60204893069814065575a0481b06ba902ae8904c5ab41593f206443bb81441872101fe0102aa2687981912934288aba101843f6205d) (.lf 0x2e9e8b 0xc064c2c203cbc0a0641c64060920801c41f32102ee020488188dc041d2ff646090184fb12126d141aaf02822d01a52a6006081f6120fda7640b1fa904)))) (.nd 0x3abc0d (.nd 0x35b4bf (.nd 0x345bdd (.lf 0x3238c3 0x2206468e004506d89c3f9e98072d048208200791b28083ba04f0a2f981e6c04a2180195bd640a0820065320c828288019c2a2022165fc320a065ef820f8d083d1a7a0a4821067) (.lf 0x345bdd 0x174cd3a10aebe09d0ef9053d283808fc2a428841bd5c8281f12d8018206c28f20839780a074c990781992c9032fc81141c1e52e551)) (.nd 0x368419 (.lf 0x35b4bf 0x1613f99832c0a04c1cf84018c1ce64190b4818128c882f0e018245c58b810184c060817067b048210612fa284e340a06c48fa420901946aaa0430b8d96) (.lf 0x368419 0x13c4effb821ffc986bfa0c6b1d0207fd8e66a462801ac1af809b226e88820801ac381a6105a480282080194288280f073b01543de8086ab006081f))) (.nd 0x40261f (.nd 0x3ef719 (.lf 0x3abc0d 0x1019b2a8612f8810654369901a0981a1ac2241b1399982660642f6a01c06be60a08200a1339c0426ba08801a59b22297bb806406a9b214f5eaa08) (.lf 0x3ef719 0x818e23e91082407f0e2a0e27cd8a1e388a06ef104c5fa4115577d0281d120d0106d6702a06c4dfc120801945888828801ad1e9272a0a03c5eac043)) (.nd 0x417ca9 (.lf 0x40261f 0x4641ca8486c2610880c2bbd04123d115c8b811c59fa06807c5018721130f2e0a0f880881b0ada046c2a0213aa81143ee0119) (.lf 0x417ca9 0x4a93792067902133f848200a30f0d8e3ba3818f4f813de21244d5bc14907998216e804a340616f2298ba210d339f0a663a06))))) (.nd 0x5487bb (.nd 0x4bad53 (.nd 0x48de9d (.nd 0x451e4f (.lf 0x439de3 0x48b182007b72dc8474486208d2aa0684dfa147289053c1eb8082f3a103c3a41316831df022201113fff08d20801a44ce0102cf40a0a3007143c060) (.lf 0x451e4f 0x89e760a0644a7a581feff906ea90881506dc888150a2db006246e40f2347018a498e0709828150b4406e76160801bcf808c150bed92075886)) (.nd 0x4a736d (.lf 0x48de9d 0x1112a2f0c12f88433eb062eee0a78e325e9447a0b164b874101bd2e6a40f601881c7c0603ba4115e8088bb8506daa419) (.lf 0x4a736d 0x1033222065cdb8111162f848200691bda0c20e0a0b96628181b6a0a03c3a68081c62281f028176761590b8908c0184697a0451b6a84))) (.nd 0x50bfff (.nd 0x4e3f7f (.lf 0x4bad53 0x45419a804306592c122901941826a9206c9e40870f98844e1c914c8a1817ae01912122c41841e3a68d904345e6e120841847b78483ff8394f94) (.lf 0x4e3f7f 0x11b07ee8406f22e98e27c8080694f61200613e8c841cca342307ccbb0483be4682eea583f8106d3b2c018205c2fe24018c397a0a43c2aba0a08a0065069ff422082006b)) (.nd 0x537763 (.lf 0x50bfff 0x1006332fe08813078e30181c04241fba0a544fa080a008290180f1e58905cc0607e9e810c1c708987bc104906060d0453a060957) (.lf 0x537763 0x81eac482ca811116d88a0b40552a629b22e982144f38420554d108150aeb162e5d914c2bfc087ba4301b78481d828193ae230067)))) (.nd 0x642df9 (.nd 0x58cf03 (.nd 0x55c561 (.lf 0x5487bb 0x492329140f0f1044aab210f1b5b10a258200793320490f3c1406061ef88563d88819138e90121f813d29823022b5b880fbe12) (.lf 0x55c561 0xe774c811c8e3e1200675760600602208818c1ae980881f06dffc0454f6c840a8802801ad24153ae10ed040aa88a33b981a0c8e0082c3404b)) (.nd 0x5d3ba1 (.lf 0x58cf03 0xa0820065328f1827cd01e82b72d88c01841a81a206419e0113063cbc29990807ee8232631e585b2a0a1448a38441a41d3da9852cf0613dd88) (.lf 0x5d3ba1 0x55f1f98029137960a8202b68230647d3620eb6e111b7a698b16220d812c1ab5c8534a8283818ee78be3005f070c2a230647fa7b90))) (.nd 0x690ba1 (.nd 0x66307f (.lf 0x642df9 0x28110b7b143fe509c8606bb2838ceba281d200896ac41f12a9914c99ac4819a42194eaa841ce8fc305968060349bbe5150a8996) (.lf 0x66307f 0x101af0706e044cdee24208018418f02137b8f0882a801adae81b119b040f0a6a848200610fe2217418f389e23ae040631fff818200654e8a8c53ca048210650bde1006d)) (.nd 0x6bfbd5 (.lf 0x690ba1 0x10f5fa3019e650fcfc614d2679982851814f225f848206cde36060061122e840bba8e0fe0a03c1e79a82819264f015c1abe06c6b7f84) (.lf 0x6bfbd5 0x517f3a025c392e7028305154a2e940fe11b06fd103c9a6c04507c8018315cdd8a06290e4e9c04560c0434af380a03c1bfa10f0f805d))))))
private noncomputable def ct3 : List ℕ := [0x3ba7136c41db3,0x2a6e42b3e8c6baf0eb0faec3b270ff,0x3ea8c39c4d2f42cef6955831,0x8873379fc5cf5072d3f,0x7fe8c5cf556cdceb4fbaf,0x8a32842bf0fc6b750f8acddad0a6a25,0xed1f6adbf637bfa4ee6d,0xf9f9cc6ea70679f10a1879072ee3,0x6318499bf0eddc9bb916d2f8952babc46f67,0x39fb0acec98bf,0x2bd9af0e5,0x521571e41976848f7133be4ecab,0x3c4393d7a9953eed1e51b6a49c350fa8c4c3f06cd2b,0x1aef5221,0x1dfe8c5fe10f1,0x13fa9d45e67121ac38bb1e2d46c63069a691788f5,0x4d4493322d,0x13d,0x2aa8af168dcbba5,0x8ce3473ecedf3,0x5f3f12b964b56b290f8cb71fdd41aeec4bda12ecf47b3f,0x3f63c42ff506f9232a0fc5ea1,0xcb48aaf2acecb96d,0x127c4a8bd0f1ec8847bc6a35,0x12afc48f91a2b4cbb536bec1bebc44aef17a845b37,0x26fe5fab9,0x6962fc8af3179cc5f3b,0x4f55ac5c290eeec9f73628a43db5,0x58eb1b3ac7df712d9c5b43b67f59dc7da70f3b33,0x6cb10eddc7f656b78489ef,0x5a8dc4e2d0eeec5a65]
private def ok3 : PLift ((checkTree gt3 ct3).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt4 : ChunkTree := (.nd 0xb04619 (.nd 0x8efb7d (.nd 0x80ab23 (.nd 0x795b5f (.lf 0x6e1727 0x1c273c047e44132e1a01901c2e888121f74381b76a8434da360a0449c3098280f0a23098b430baba0a43c29f1e18069c2e2207c2be0613b2645f) (.nd 0x7d577d (.lf 0x795b5f 0x10ab08350737810637a038282a07e17ed8662fe0a735a042c2fe8062667e0e3bbc01243bb40494eaf81a2183106f07c401851af8494f22102eea44d) (.lf 0x7d577d 0x292a74effe29da2c0a05cf801813ca2419d8c1ede02819178a8a8228419d9b2e40183dc901fda8190c93c0b4441d625888680b04c2fe8115066e62220079))) (.nd 0x8754d9 (.nd 0x83d9d3 (.lf 0x80ab23 0x43c1968f048200630b4e7611507aa812c2881241dbe06c0a2f948307c687208b139806577b04127c91443fe40628192e6912077a9826381c12ef08) (.lf 0x83d9d3 0x2857075af8283da4581b3a220547db241932a901901ce6e100e0309981883fb82248300672f0a01b01d2a09090e07192623174eeac04912ab08815)) (.nd 0x8a72af (.lf 0x8754d9 0x146c7bf4203a22420c1f07ae28587df640d07b8e4683c90549da6460546db01206c8a086f658820b264519f821feb014c1877a02) (.lf 0x8a72af 0x188c38eae0417074c01881ab80600a58640620628040f8c60205af22205c1fbc88e3058250670f2401a41bf4181b6604f0a9f16223f0a)))) (.nd 0xa18613 (.nd 0x979b43 (.nd 0x933b65 (.lf 0x8efb7d 0x6062d904363b842c1861d96434f0e06083e0855e0a82241df4401cec41d335e01812b7c0553e61590f851c8e2051136f82075c24060820063) (.lf 0x933b65 0x181a311de62829a42092ef88a72db018300672aae16064ea878ae7e0899b81130e98082f0881883c3050d8bc0470e9d342205418e2060)) (.nd 0x9c69d7 (.lf 0x979b43 0x511e6e601f37e90467b84241e35a8207c93048593a060841c43d7808297e062801a419b406a4888019c3c6a0600611658061e7f0c4be128c41847b600a4067) (.lf 0x9c69d7 0x482482007106898481f337c8406b7759182b9f840f6d8257aa045ce92e120820c41c5efb2282888801942f6c441841df0294bf0204d2418ee84242aa4f02))) (.nd 0xa82df5 (.nd 0xa5aa47 (.lf 0xa18613 0x8079c382090a0a142c1fba0452b610b1a0285c78599b2242081f06a220a2007107bd0a0aada204b16ad0182006707f9f6102d76205a81811063882) (.lf 0xa5aa47 0x12c4d81253d81810f6c18bdec0953ed8842e69100a2f812c4ff80453fad08c151778843baf086f6d81455d2840c826301a88)) (.nd 0xab8893 (.lf 0xa82df5 0x388fb6487a7a10b0b4201bf41070f7882473b845c987c041aca970283fba42086a06b067f2810d47ca14624a8881b0e9e9e06e876115363d82) (.lf 0xab8893 0x206706ba820610b7fea060442e2bd1206a11548a3e0301e6050f222498f740555fd99206a40f7278018240615ecc01644c64211b90))))) (.nd 0xe0565d (.nd 0xcc786d (.nd 0xc3fe11 (.nd 0xb49643 (.lf 0xb04619 0x114183c06054abfe220550c70060320055076f9e16bf848210610618e8096a7439b96606081f06a22082106b169a81820061434f08062c7c081920b0881707bf2e107) (.lf 0xb49643 0x18200611360a13cf8a81170799b23999e00533b9ea22829aa183ee2b042c192e9048153b5a02857078d920eb9848210610babf8301db2081a69d82801842fedd0c)) (.nd 0xc7ce3d (.lf 0xc3fe11 0x45166a86321f12069a78209069dac597dae399c12077c054429b2a04820743f84343da404d4e1f8280f07c4839f0292b2c419d9a) (.lf 0xc7ce3d 0xa061167f8190fe1006b1fe8817c2bb81038f88100aae844cecfc40286648fe1e17e91207cf8607b934510ee212285b279c11342965d0a917))) (.nd 0xd5b5b7 (.nd 0xd0a6e9 (.lf 0xcc786d 0x10b170d0181f866420c0184288281f071901a245c7ff211f467901888ce60470b0b90342e6828283bd01442f2e101ad3ce606081d4a9f81d0197a918069d6a117) (.lf 0xd0a6e9 0x40e06a7c3c1236cd011c2b6dc018151eb908241c77d08820d019c1e26f060afc04067d34506e142dbba21018c2bbe2216ce513db6482d12)) (.nd 0xd9a9cb (.lf 0xd5b5b7 0x60063f62481bbdb907d3d6e049162e0c0e660dd840b2a81550f26601b31f815cdb2806007fe04821750c120ec481beec9842fe90) (.lf 0xd9a9cb 0x1446ffe9061a63838a058286e482978381aa60628590619f6719e600a0543b7699e0e7a90343c8c06d80247d804542f3a0a0443990)))) (.nd 0x100b3f7 (.nd 0xf7f45f (.nd 0xf2cd55 (.lf 0xe0565d 0xa13c4db239aeb248bbf60a054eb362a14c3ee6c9407bcee408836e053c3c302208b10677912c1e3a04948452a83009990817bc0257bb04) (.lf 0xf2cd55 0x1a83e02801b4ee3c701c20f90457fee0a47c18e2e1407f804a216c3f8c07bb620517adf061a0453065da0606981981fba507fa23828b8b08)) (.nd 0xfe18e9 (.lf 0xf7f45f 0x1070a3904125a88841c41ae59051d7e88669d16068f7610b0b6d04256abe04d6ffd820ad83610912fdba05f06406407c781f3e79c908813) (.lf 0xfe18e9 0x160a9c0c0762018f5d81f8fde8045538f101fcf9c661f900653e612085f2ace903081a60a47c9cbe5929f040d075b862f6a02))) (.nd 0x10bd7a1 (.nd 0x104fc89 (.lf 0x100b3f7 0x86fe410f074b6c44f37ee8a331e8434ec0206f9f8581a77f818207c3aaa5149fa60ac3e085f22520801859d82077a9e6efc818205dfd86) (.lf 0x104fc89 0x50ace02018b7a84830759c0e0e29e211106a04f7b0a81253d360a04ce8be04f52d886730b10748b88066eb8381e2e8012c38e6087a88)) (.nd 0x10efdff (.lf 0x10bd7a1 0x1881861d908200610adaae0a18350630e8283faa11dcb6103d3448a90e0e6201fe619aa018a174ed2c0a0543ce40623b7b12226d81807f7c066) (.lf 0x10efdff 0x878aa30bbf00b06c3d3de821ceaac183da5901813faa08d8b60873a6714f0a063f8445859a2128ac111061f8206daa406e))))))
private noncomputable def ct4 : List ℕ := [0xcae7146bfd07bea5,0x60ee6ec19ecdc7d2f32deb12b2fc1b38f459c2a34b4a83b,0x4e271b4a4a87d0eb373ac99bd222fc7977,0x16313d12b,0x3fc2da784aceb0678e75fbd2f1350e5,0x4ace873,0xae67321ec4bfb176ec4f21,0x282cfcb9c4efb1f1,0x22aeceb3b474845ea12abd4693d,0x1bbbb0e3cc6827,0x38273a7fd3b710f0dd48a5,0x1308215a4ea3174dbb0fee4cebb,0x3da3,0x6d27e4b8b71a69cc8f1,0x28acac6cfb0729b50a1a39125c63,0x1a74e47b771ee9469bf,0x3f6d,0x6a3b469c5d1a3fc4e26dc4d7f,0x286fc54f79221b4ab3b1631f11e3,0xe4a49bb90fd9c4e2d0ff,0x161da1072bbf12a9c4d2f,0x58731e58c29e0bc4a44d2f,0x12fbc88e3,0xbf21124cc3d770b8caf,0xa38bb0f3c51aa906eff92e1,0xff43df41c3bfd3a690e50f1,0x60fed5ef,0x230ec3ffb1a6843ac68a3,0x10a7f068fff,0x332f6f12c8c39e5260943d27,0x1371a3fd2ca1]
private def ok4 : PLift ((checkTree gt4 ct4).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt5 : ChunkTree := (.nd 0x194ae41 (.nd 0x14314b7 (.nd 0x12910cd (.nd 0x11dd3ff (.lf 0x114c31f 0xa1fab14821881a568ae0a40650ea9820634b690e0bae6e19def258aa9e532e84ab47c2bf6c81984a2fe818200630e6e080ba81c2b641be2221906ad94) (.nd 0x1246c7b (.lf 0x11dd3ff 0x1532218828019468ec104a75a842d0d30081ae429840d2abd908207d2f8c065ae441eb088133eeb82811074aa06839bfc90a1f0a3896238c05821063) (.lf 0x1246c7b 0x281cb3d061f699034588c7843c79087bb801142825901981d35b8207e9ee506cf0202881984d820f788c1810c9982))) (.nd 0x1301e21 (.nd 0x12d285f (.lf 0x12910cd 0x60801941eb044f0aa8625839907dcd62106d60484c3204f57aa0c1a6f8e1b3c0c135a01452b704818a688413df0c0698ea0a0543892) (.lf 0x12d285f 0xa0f788c0e8e848200610aae8291d5bc0a1750ce220feea0a06cfffc060730c8a067e2005116e3089600b04c3b32708cb608e9ee10185bc74055)) (.nd 0x13d7595 (.lf 0x1301e21 0x1801e7da858971a2e140fbf9006107b881a0fe1e07660ccb27019f7a080a9a74060828801ac4f3c91e0a8c3612080184c93ab0489b27de1a0ecb0a638043) (.lf 0x13d7595 0x20f0f3844d0b1da6062c200630adb1e56dc01a02bfc381d20d1422e81e32c11d574a020a2804071f018200630e4a925b604706cc7811f073c88)))) (.nd 0x15a71af (.nd 0x151feaf (.nd 0x14ab947 (.lf 0x14314b7 0x11123290206fd0a0f7f7819dce210b1689811c4bbc10ceba4818b6101941b7e504b20a8a5abc1a0fe05512bdf604307fd1406814f) (.lf 0x14ab947 0x706601a3b892074cf840f06e8be311df64173f806081b061efe06e06ed2a403e3e2849a210d064f8c0ad928204c0c42bc04541eb9c82815)) (.nd 0x155ba47 (.lf 0x151feaf 0x11c3b76081f7c44f53f8908200637908a007d2adc8182082006b372a1406fc020b7d81063378a81902a288045c6ea8496f6408ba102d5a100a3aaa049) (.lf 0x155ba47 0x14d071e6c0a44c1d30060819066d0c4f80606d6c241090abd3406c0b8d81b81bb7d8891f0ba801820741a64e8280184eef0309bf221de853daae0089b0a))) (.nd 0x184ce6d (.nd 0x16920d3 (.lf 0x15a71af 0x12459b604b735e8174287a113323f816c38fef860a19fa4152220601b1d204130b0efe08d561a907bb8018930e4785c66e98131e2619ddec411) (.lf 0x16920d3 0x15ddce5a060baf24093069ba648599012df6e481c63d14767a114480604ca9f006081d19e22afe8501aeae04821067161a102c49e60a13c4b66986)) (.nd 0x18bfddf (.lf 0x184ce6d 0x8183e481cec141843be651ef9412de7c41917fe81341b720a0541ab598406fd0a170d024aac1652788881d07c9858a07c4ef6e844c19e8e82813) (.lf 0x18bfddf 0x12081d0619902c1b6ec140b5fea06095f060f72296ea4087d6e08efbe183cb18082f3d01251ca4482dfae84820744de40430ababc59def6282d6a068))))) (.nd 0x1efffa3 (.nd 0x1b0bbb7 (.nd 0x1a2cb91 (.nd 0x19a4055 (.lf 0x194ae41 0x18245dfe2e781d23b942a9d01801b222a00671bef8826ce1213ee8c1ac93c2138340601b7c100e28144818206cce8c0f7c900afc14) (.lf 0x19a4055 0x107c1a66994137b84446ab0481837c840610b7a66220067072e8182074fffc70183ad018113bcf844c18248840eebf6413073c8e1acb120688e2483b33910)) (.nd 0x1ad6f7f (.lf 0x1a2cb91 0x48cd72306ef8082936a907b798c0fe381bf40a0442fbfc90567f08061a6808b0fcb765818a0896132fa430587431690e124c82) (.lf 0x1ad6f7f 0x1a061bf21091e2c02915364062801acbcb62205c4cf8483f811c18a0a0e33e1113a28164b9a848206d1b94541dbeb0135adfe23464482206a0fe0a0820063))) (.nd 0x1da5857 (.nd 0x1b9c3af (.lf 0x1b0bbb7 0x108247c6fb205d063b32601875d8e070fea203fa5b861ea71210f327a9a4815c2eb7d045d7ef0120820c01dc79fe0a44d4972081ffaa040bc93a04b) (.lf 0x1b9c3af 0x80e6405bf5d0c1e18104c3d66045071ffe0819a1b7a28288e062926181dede0a7843c6f24e0134b8f6101939904542aec305af9908)) (.nd 0x1e7ffff (.lf 0x1da5857 0x41d0fde81830741dea0a00613fff05831744970990342b8424b922091e84820061171b0c0a4ee4220820067062d81811c6c0662a29082e0abe0a03ccbf2707be0d84) (.lf 0x1e7ffff 0x6a0f8f816c7fe0383d2be08075b2a5828ac801803f848207c3de26048e24228019c3de28018200614bbe018207c1971d91544eaa111676060801955f880aaa32068)))) (.nd 0x213b299 (.nd 0x2024fed (.nd 0x1fd8ec1 (.lf 0x1efffa3 0x10b0bce82851067a220510ff9013c191207fe0281b5a2a8c325d01b03ee00600b48ba28fb1a071b2248ba048216dfe2e0514b5f62062792) (.lf 0x1fd8ec1 0x10a24069067fa640d2a6b8406512199a322b828130f4a046c4ff24029f0b9007d177e01d12fa610f1b6a84341b2b98115e82050380434187be10a207d0af0064)) (.nd 0x20be32b (.lf 0x2024fed 0x406166ba881388fc220742d26301873c120abff660288c2b030187e982124cfc0a1543826382978e04441ee7b8633db814c18e84150bcd8a) (.lf 0x20be32b 0xa261d8c274e818206de492401c763158042c1a8807b9e804506a0b0742bb840f0f2b04441a6fd9257599006a405b6090e))) (.nd 0x2298eb3 (.nd 0x21a7c05 (.lf 0x213b299 0x28fda40a0449b100fdb841c1ca2402ba3811a3006912a981a01f3870fffc0a00670b7ebc583964b0616a8818210612b1c04069f2222106b0fe15b1a7c0a) (.lf 0x21a7c05 0x8064fa0181b22707a79a10060a3e0a13cac204111bcbb60535f1802819565b8a6b88108950f6484934b8281f0a7df20a006912799e134d3e120443d8a)) (.nd 0x23bffff (.lf 0x2298eb3 0x20946cd01820648060556888071a740a06c4bb640d231968202c7268786ff8a079db010d0b3d8c1a6b6e0a04d18be059228bf2201bebb0174efee555) (.lf 0x23bffff 0x280f56191013998607e9a406206a10f60a1b5c84062a62043123e8e222483a72083e2c04306a185d33810078dac0a14468e2e85065))))))
private noncomputable def ct5 : List ℕ := [0x3c67169f43c6f07b86122f0acaef0e5ed796095d8eb1bcc43eeb269c488e50e7,0x7dbbb528c4cc47b37b45ef7163,0xe7c49a71,0xac3317cd48c3b,0xd8c6829fc8dbb376b5aaf1067d73,0xd9b3770bdc82f0f1,0x130b5efe9,0xa9bb0f3d7f,0x58ad2b1,0x179ce8750799fbe4787d065da1,0xc945c2f2e72ad9ddf730a3bb1,0x9c250f1461a44c2d,0x17ea4acf313dbc2ae6e44f31,0x6f3d16b942de0e43bbb2eecc4879,0x4fb912b2275f4943a3f623cc3b63,0x627d4dd2b0e9f5383506e8b506cae5,0x6c32d4aeab1b3,0x48c1aefcc3b49825,0xf821,0x52d9c3d793a6a459b506493b,0x1ebf43bff0e7,0x12b8c1a61844dfd22ef43eb90f5e49af31afaa5,0x1b9dcef79164b45cf79c9da30638ef,0xe98538b5574bcd92b,0xa7e733b0fc7def078bef,0x684ebfb7b5845ae5,0xbacf70f7e4c9bf22afc38f3,0xbcbcad083b06bde9,0x12d946b711630bceef,0xf49c5ff3123e48b750e9ac39c487d3fd,0x39e30a986d]
private def ok5 : PLift ((checkTree gt5 ct5).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt6 : ChunkTree := (.nd 0x33f5eab (.nd 0x29ea7f5 (.nd 0x2600623 (.nd 0x24e850d (.lf 0x246f469 0x451730810076ff679adf8202966c844c1ee69041fc8102c4bf411116b9843439ac1019f2c816cbaf2702a102c4db228c962081c7ee82851) (.nd 0x25a01c1 (.lf 0x24e850d 0x8d076cfa083a065a7c05455982437e060679a40a08200635a0e9a0e792c18dbaa10d638e88077fa8284901891128ca0082f2ca817429fa051) (.lf 0x25a01c1 0xa082007513c304d3c128c01941b66060819139f64388a080afa2811f5679061fba0806aae806081b234f85241a2ba90443df431cc02472f013c1a30415))) (.nd 0x286148f (.nd 0x277ffb1 (.lf 0x2600623 0x601ac12281d667b0a0acfe6084e75f861fb89c0f3b3a3968ea215263cb604f4768ac102966081ae4b827b798216c87e795c24419f10) (.lf 0x277ffb1 0x881927a186f33f0c77a0a07c8b84546bec208fb61018519f47049a6908815072bf6185c22402af3f112c1da0f8291b061aee581aea408fb790291d)) (.nd 0x29157ad (.lf 0x286148f 0x4f6b438286d882069ebe0a04c1f0c1a6ae2096ffe10b966221541bf6e81341a21808c130a211d0a3c104c5ab41092369b0302a06164d82) (.lf 0x29157ad 0x9573cf88131f3c4028618828171f6c8e0b7924282db1c8607f936147078be4086bfe096d361191eaf6840b13c683cb81862018f023481f)))) (.nd 0x309a3f9 (.nd 0x2afea55 (.nd 0x2a9bd7f (.lf 0x29ea7f5 0xa0a0936201f6c2950bb8e6110afc2207c5966b024bba0c4b8d90348a041c187490c5ae1090ac90a0b0060443cb089407c1093a2e9e) (.lf 0x2a9bd7f 0xa006f0e9fb819f976302872a843e039586440d0758b2788a3840182844b0a3d9806fa32482d2c064060af429096e781a84a200630b4220067)) (.nd 0x2d039f1 (.lf 0x2afea55 0x14555b7c0a006b2aaaa410f227e905c1dbc908813798162f6e50b131c78081afa086c3a8040e2926060841ac799c16688199feb2d01a85a2006806a066) (.lf 0x2d039f1 0x12079c6e05d07db62d04078afa782be8f10897179d0e373df82a154793818ba65990230e7e50a8b6389d7be0281713639aa02234103b74f10820065))) (.nd 0x322ffff (.nd 0x318e6fb (.lf 0x309a3f9 0x54c68f240187e8011dd8843c8f7821fb224110bd8062bc208f7fa8a073c902cfc6e682aae9921a190423ce8183464cd63b040aaef6419) (.lf 0x318e6fb 0x40d4a3b8807fef6409e0e27080c229892481442d62a810c1e32a9045e681fa789026c060801843cac785bea202a37d018205c892599c)) (.nd 0x331da0d (.lf 0x322ffff 0x101827e8213ce025a5c062b492c101eb999226bb880669e42068fe120443e71f1022ac82815163e7e0a18200650e8fa40a075bd220839a6111126e94) (.lf 0x331da0d 0x10130e013d5a3a582daaa121a09f010b0a6ab20a0a208200790e60a082106b1ab881809b01a86e65910343b1207ff3c383960a841c3ff6120801843b123e610f))))) (.nd 0x3fc8e51 (.nd 0x3abc1ed (.nd 0x35d91ff (.nd 0x34a9d31 (.lf 0x33f5eab 0x5312ef015c39e2c01801e78205ea2d046d0c0281132af105c1f0406fb880f2e2842074698e4e1f0e0a4de80603c587ce047dfcb406622ad04) (.lf 0x34a9d31 0x302926c081b49fa7819bed810690ee8a630288e16880a1f9b26603a3a104d7a10d4f642281f062d64182879b0c1eaf300490aa8ac28190a)) (.nd 0x36ac747 (.lf 0x35d91ff 0x40b424e10069d2604d0e5e3006081b076c913d2e01343f810c3caea0281d0bfa08828801ac1ceac01aa15c3aa2e064b6b81246fbcd927fff862e0d903c3eebe82857) (.lf 0x36ac747 0x102b22a3820f0b5bba193fe99828175a6884273d3604f320a047ac081be609396c0915a2d01747ae8d846c7f75d05444e0462ab9c49c))) (.nd 0x3d83e83 (.nd 0x3cdfe19 (.lf 0x3abc1ed 0x430ef8011d7a7c683b122e3d903c2bbc9012c1b7810f1a1f06076c3c11d07cf84443f901ee906728f0e066a7398c1b0b3438ba75e8a) (.lf 0x3cdfe19 0x18493e30aa6fa883fcf108207c5e3c58683e10f12780a3642828a0084bbdf1617481106307611d1f099872e90281b1e9e8e0b586c41f)) (.nd 0x3ef94f7 (.lf 0x3d83e83 0x4018c7b72089ae4b8182575804f334e9056693023006d1f1d8281b7846d3e6060492042081f060a6470fdb60471b6a3c602974b92121c86120d6a059) (.lf 0x3ef94f7 0x4d0aec24381d2a206a7e04f07c87c10c8f8120820801ec897e4018c3ce4062228a6c482823b903c4ce62205c7fe023006513cf860a8bb410792628396cc18)))) (.nd 0x44a842b (.nd 0x4219183 (.nd 0x4094749 (.lf 0x3fc8e51 0x12418f08902c1d302300671f89e2301a888170f7ffa2028813d7f3a0a03d1972207901243a39e86066a70420901ac1c70b0434486cc8c7b7d0a2a8f08) (.lf 0x4094749 0x9598c0e6bb4382bb9f08078b6e284a62085ff989c1fe881545ef9808078b811d192de8280f7845bfb020a6efa08187ed041ac966415)) (.nd 0x432a94b (.lf 0x4219183 0x282b84345a60e90a20061227e818240631b4b6a183d3288c13c411239b820ac9ae0472b2a1e0a1cbc2019e8a02801947f0895b1a2b9027b9842f1bba060) (.lf 0x432a94b 0x4641cf9d813c592204d7863a8e2c61408722c90a344a2da829191f3d14123f2604b124a780550f7e6e22155c938789962b0a1f0304cf6906))) (.nd 0x475fdc5 (.nd 0x45b05ed (.lf 0x44a842b 0x68cf2a1819060bed6823083006b574e88c1522a88e12ab01645a3823082006d07c93c11d1f4c014c2b6fa862f0f36085569f126180feb1e068a86) (.lf 0x45b05ed 0xc0f1a0833b8e0303c8606bc6c2018848216c3972c120e62217c2ae3f81a08abc2153b68600a0643e2e09d325af62216d1b9206abb4484cf0c02)) (.nd 0x48dbf2b (.lf 0x475fdc5 0x1132759b8604c2be9207fcb2085f62d163e604717387608d0f2a860b5878401c588f8302ea0045323af42304c4b0180f239f903600870f79ae10f) (.lf 0x48dbf2b 0x1141d2e90612aab0402d02819370203af1e011da8a0083d601471b1d0c668d84078cee18d8fa0a0656f7c420901848fee303f339828192ad98a))))))
private noncomputable def ct6 : List ℕ := [0x173d48cf3,0x23912b8cdb7d,0x1f5b439794e79c3b2123b,0x136b51ec1c7f847dbd173,0x1c8b717afe5268e55e3f4aa945,0x18adcc6ef3,0xeb0e0c4a9b5,0xedf45fc1823947b351a3f43ea3,0x166eab1f8bc39e537af59c21,0x1a21844d4dd6d,0x3e691b49cbfaf,0xab9634fbec69a726fe5fe33,0x5fd6ce7069ba12faac1ff3d49be1,0xe2850d25,0x1968948eeb2e2dd8ca6944cfd3fb9c7cf1,0x5daf0f9f370e9fc5aeb,0x168c7f16b9c1e3adc3fc3b25,0x4cbf1a4bf33b1b77266bbb,0x6d794769cd941824b45b7b,0x9eb50e50648ed,0x1ea6d710a2abb0f1,0x78293fd13fcc5aff133f45ff3077ff1,0x3a3f0628a3,0x7e6ded2937,0x266944cbf17f,0x1f10f5c4ea6f22fc448f3066df3,0x1c9af1f0f3b125bc3da3239bc7bbb,0xeabc68b51e58c8eb1227,0x787d1b08c4d6f,0x382b0f0f46a351bedc487d067ea3,0x42b1e0e51cf9]
private def ok6 : PLift ((checkTree gt6 ct6).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt7 : ChunkTree := (.nd 0x66fff31 (.nd 0x542ea65 (.nd 0x4e5f8cf (.nd 0x4b40da1 (.lf 0x499fdb3 0xc12ebbe0918222305c1b2da0c077866287c26105a2019fd9c134e2e08987df160a6e7e40f1e9f6010d139b3204d0f7e845fa0601a38e610f) (.nd 0x4bafead (.lf 0x4b40da1 0x188af410c8b2205aec381832d884ea30c83e40f06c88284f3fff160e9816062b662128ae218abc2245c3926d0c1e08840638fc10b) (.lf 0x4bafead 0x657da0406906dc3608dda4c060f0aac5108b1a8c061c6f910341c2c04f3e63019af901141c24f0281b23cb81986838468801843c62990742a3ca81803dbba90))) (.nd 0x512965f (.nd 0x4f09cdb (.lf 0x4e5f8cf 0x608173640908b041f5b69907c6b01067277881887f7006881706cfee502864d108200754f6051071eb0381d20e8c239d7c2a40612a3e813d4ba67838e2d0c) (.lf 0x4f09cdb 0x281332bcf6193a34e884ae890139dbe602b048216c3bf8e08820801a47aeff02641f62581824b81801f71a8a5bac01145ba2e82820c01953c882d1a7418a9bbd86)) (.nd 0x522ab1f (.lf 0x512965f 0x1c0eece8184e7dd108247c3c79d103e5d0a1bbcf6182925c8c0fe202b38a0a4b1b8a07c20ade4102ab2c1a278e0816a881244da4f18) (.lf 0x522ab1f 0x41c8d7e90a534403feb882c170a258adec4838a8c01807bf8e01813071e8a0e4c060f482a22474fcfdd820fb9828150ed8b6045425c6a04b568e8a)))) (.nd 0x5c6daff (.nd 0x55fd47f (.nd 0x54e3fc3 (.lf 0x542ea65 0x103f4b842f2d9a073f90343aa2f041ee9061a4dae08b1f493004d061c3818196fe048a06c1ce6097e811db8761495b099a0e8b901bf90c) (.lf 0x54e3fc3 0x11f561901d859269089170beda00492a19841c9abbd082bbb861398120b8b7806080195e0a13c282089e2ea06074aa8180d5a0b0295d2ad8884cabbee82)) (.nd 0x5934523 (.lf 0x55fd47f 0x82439218062e9c12065ea4088ca6f864841a4d3c0662bbe8182175696bd906d0efe90e161dba384b6c093fba206c21e08079b06332bfe064) (.lf 0x5934523 0x406bb20716d33e84424d70119379b32181a81145fa6e90227b843c2f3cf06120f38409d74d06138f7e0431ffff606081d3e9c920eddae682c82819))) (.nd 0x63e71e7 (.nd 0x62e6e37 (.lf 0x5c6daff 0x6135e740888a6082ff2d8280f0b3fa42200670e058c99c4a8d76181e66086966a81443e2dd900f2e71806221f3e1150e9d340a45c7ffe4209018d6d73b88) (.lf 0x62e6e37 0x184d338101f4d8881f277a3a162646bffd8180f069a0180d0e98b80a0658b12061e7c06081946e9880b1fa6045576c011c8f3a107079e262304c49e004707ce0a)) (.nd 0x653bd8d (.lf 0x63e71e7 0x2141ba4f0606dda60851379f6489ba8f8c068ca8084965f04486134fee28917dc0606a8ec20deee1838e0c82066c6c06085923ab7c31bc8c) (.lf 0x653bd8d 0x78cd720a0747f38403afde1e27ed6c10abf5d8e075d20419062b7e599cba0491f4d88176d1643c111572ab01848bb88e0ac96a193806))))) (.nd 0x7b4a2b7 (.nd 0x6bfd11b (.nd 0x695dc3d (.nd 0x687b0ef (.lf 0x66fff31 0x41b0a8581362da105c1e61e121eafe24208019cd8e806207ff300a06c3dee0a16d6f081aa9f8401a2a9814d240d226a38420548e76f81981ff806081d13a9ae220075) (.lf 0x687b0ef 0x301c7c80e0f788885b0ae412fb3f0a129a0a0748b6183c8c4ea9888550e4bb6081b26c040631a820f33c89134ce8c1a60a08191a2f8c)) (.nd 0x6ae6d4f (.lf 0x695dc3d 0x403f985fa386b34b903c3eb6b820b4182fe810c83eb1836ba84756c261868f0d842c1eb7c821fb9ec10d1fe88c12ade8783e3ca98) (.lf 0x6ae6d4f 0x183bab0263e10d63e103ae2185d61e1c0b2ca242091f7a04078abf0a0e7bbc3018e9a9044a8b0c860688e8391df82019f0a8191cd7020d))) (.nd 0x7544dcd (.nd 0x6d58eed (.lf 0x6bfd11b 0x80f2d6004b1ae92239a890065c0c63dd053c49ba8044f288a5a3d04759a240600739a0501f36910544ff2f8a064e2e06034fc33f088418418e2e0a) (.lf 0x6d58eed 0x404a3380a0b8d8c0688eeb0856ea76392bb438ac060bccb041b12e9640430fbdee40d1e19ea288de6b040a4be00623c4ae3b1044186cb123f090c)) (.nd 0x796a96b (.lf 0x7544dcd 0x28ff2410717fd3e083f70d0437c1110e3b7c29e9edf9034ee70b8272ad662868f3a8477bba404f4a698a1bdba610b4b2085cbc081c38109) (.lf 0x796a96b 0x41f69921f9d22681bbc9906c3f915d0df5881352405bf9f88177aee1110f1d640a07cf9740a05c1c62a88822801fd6df6705e2ec01c07c38689fadd84)))) (.nd 0x84edc49 (.nd 0x805fbfd (.nd 0x7e55e7f (.lf 0x7b4a2b7 0x102aa21070bfa12376b0e268a0862e862220065070303f881e7bf8043060861a020fdb620b05c29a7e04541e77a16066a2618ae60c821b78b20a4820063) (.lf 0x7e55e7f 0x1027eb220605cad78d0a139bf2183caea08820c41bc2d2be90747ae7f940bf928101c6af81820063376c9607dc0183006506e8224099249913469a08145c1efdc840a4aa8064)) (.nd 0x81c6a81 (.lf 0x805fbfd 0x6828be78297f91e07a8f410bbf7c180f8ae80453fc914441cf4b81820065236b86168832581bbc301838a902c58248041219ea410e720431b0920411) (.lf 0x81c6a81 0x2237b0c065b72082c22094d6418e970c018206c58feb861e4b3e68fcf64089b010bc7db8e060a0832bb62086fb39043fc8340510f9f14))) (.nd 0x8a61831 (.nd 0x873ffdf (.lf 0x84edc49 0x2305d0b2241d4f3af00873a4b06226a7460b9b8d018240a343ea01830756d35d041c2cb99860a1bea39189406bc061769e206807f8018206cff8483006152ee0c) (.lf 0x873ffdf 0x4073c3c28db63e183afd32081d63d043be904168e043438a7b8e069d2031caf0e8a0a68fe2869ebb064299ec7919b0508b908200671eea74066)) (.nd 0x8d9fb93 (.lf 0x8a61831 0x16062df891816da18164da65938eca9c4a0b0a0a483c2099e1e021e19825b9f2419a9603969b4419e660a14c68b5e043be8903c5b8e) (.lf 0x8d9fb93 0x8682fc0a66de2820b5b6390f2c285ff2230742c7bd041a6a2c301f200a07dadf7c047f8e9081d065f30117064059170caa04f3f8293b0e))))))
private noncomputable def ct7 : List ℕ := [0x7bc593916583f,0xaced5abec3c29,0x3c29570d48869134dc397cec9def136841b74ec1de4e4fee7,0x22f86d123ed7e731a2b479630e6ef90e2b3c941b77843831271fc8c6b6f5833163faf,0x1adc44ca10e5fe10fbfc3f61,0xbc231b3322ed7cf30ead569f9274bccd6d,0xc8216edc439e5,0x3e28c49e8d48eb10f8ad5bed,0x2864a42abbec1cbce4cf74f498eb,0x13cac7942aa5842ea6c44fa30facc5c2f,0x121f568bd3f2849ebf3ecc43e65,0x4ab1768c1821fcfce5,0x139dcaf37,0xd8e90e7,0x2db5ac8bc397b733fc1db0bc397932d,0x1fb7756ac4393d620c47f6f,0x3fef462cdb8b522f22f,0x27bcc3cb7,0x11bef47906dca70bfd44b65,0x138f9426eccb3f0bebc1a74c4beab1b9dd0d2312a9e3,0x17297512b,0x1ffccdcb9,0xed262d2133e857e31173bd79ed0bbe6d,0xfde7273ec5df7069bf7,0x3e2cc78c3f6107d8ff,0x172d47e2f,0x2689c3ab506c835,0x4b3b1a2b52ef70f8b459771a6e438a1,0xec231b9c46a357f6fc8ec2fa36a5aab,0x1886326fdccf6d129,0]
private def ok7 : PLift ((checkTree gt7 ct7).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt8 : ChunkTree := (.nd 0xb5bdfd5 (.nd 0x9fffad3 (.nd 0x95ec33f (.nd 0x92479d5 (.lf 0x8ffb97b 0x4663d0e0ecf6e113078c78382aec307eb0301d779861f8d260576e5dec44f2ee98406ef32183c75c0a163d8a321c7604b2edb68096f06) (.nd 0x951ab7f (.lf 0x92479d5 0x306df2884352ff8e96064f8281122e409cb39043ccbb4b0c47a04d467d0175e3819b7b01555eb98927ea306de3c01244f20290d24047) (.lf 0x951ab7f 0x180f22316c7974a825e0f867a6d84069922485b73d101bbe065ba90e0e8a0154be6e281de98861fcc8a6f1a14346b34a08853614))) (.nd 0x9a44697 (.nd 0x9718eef (.lf 0x95ec33f 0x101faef84461e81141c38087cf8181d740a0442e21f914428aaa84724f96279c043c68ed901152fa618affe41907af200681ea8202205cbb2a810) (.lf 0x9718eef 0xc066c34801342c6cf820f1e84453ff9c0e5ffe81441c2c0470eebfc201e23f108207cea1a23d8106cc81a1fe8be10b0e69be607fefd0e23bce0087)) (.nd 0x9dfb013 (.lf 0x9a44697 0xa17c6cf3c905ff9e8060c1f4ea982632387be5c8e275c921f2cee689e02c5b525c846c1d34d81820061430f847aac3238682ac02801842a21d8e7a1e7210b) (.lf 0x9dfb013 0x7159b7a1016dafe099932214e7a0432ea8ac3018fc0603539e020b669c8e4fba7c1098fa089060c76303be6181aa7f1a4ea9888171ac060)))) (.nd 0xa9bba43 (.nd 0xa694e9f (.nd 0xa4127d9 (.lf 0x9fffad3 0x18065a6238182829ca3c082bfff9c4efb8a1eca046c1ca5b148a0067236b62418ceaf8216586a3998ee2818b8ee058aa82071a66d1c7ec08f) (.lf 0xa4127d9 0x426be66309eeb88a060f7848da60a8e539e8534286fa810d8a3a61ec30c84264e060a59080a220bf2e14f1b6fa20608573ae301a27e06)) (.nd 0xa87c5f5 (.lf 0xa694e9f 0x40b1a8dba30dd62a100a38940604205c38bf80c13daae06045fb9e4f69881a79ba313a3c23482406f2a787638eaf268486dc0c17afe4081ae1b16) (.lf 0xa87c5f5 0x60629011c5df2220759996062297fb01093bca013d6aac107a3ad840a19ee084db2282872c0280f3aaef0301820f01349b7c504932d0a))) (.nd 0xad38f63 (.nd 0xaa7feab (.lf 0xa9bba43 0x1081b534213fea19886460812a6d4e6606812de2e198ae618af608829110fade62206dfee20a044790417620b47ac0a06a12081b7e9e82) (.lf 0xaa7feab 0xa775a843edf0627bba8182b36b0e6e3b103c6a37c840a7e2a04d0e796a08190424cee4f1a32b86e406b7588a170f3a2206d3d60a94120ab608b)) (.nd 0xb376c53 (.lf 0xad38f63 0x10ff33e1416ad02813723a08c1d1bbae2214af7d10351ffae826aebba185a26c841e0eb209f57d808860801c41aeb8ea388c6ec8273c82c0431eceb830fc96) (.lf 0xb376c53 0x106d3ffe51afe7a021e2fa804d16298181ca3c203dfd8060a0c0237ba900bce8212c804173ffa087eb888281f5afa0e42bd903d1fa1b84))))) (.nd 0xd5b6029 (.nd 0xcade29d (.nd 0xc6752db (.nd 0xc2c84fb (.lf 0xb5bdfd5 0x13c9cb2e160fe08cd3a2088bd9b20a181b479a018152fce0281927cee23018f3caa68c9f9d04a152b3cea581ab8c7e0470b1eec695e36c02163c0a801fc9c39b16) (.lf 0xc2c84fb 0x283ea0d841b6d82127b2c0470738a240f0f1f282204c1bf2f38381ef8d81a88ffd80c0a0baa40b3388017c399034f8f80a05418f7d280829bc04533a89c)) (.nd 0xc8c6e39 (.lf 0xc6752db 0x160e3c221091aad3c04b067ae2201862d1134fe71a8c07d86039e10d0b3ba00a0546e63a0435cefa303f749846f858fc31b085cd878f0827ff88) (.lf 0xc8c6e39 0x617c88a432c0c33006207eb36182a20304c3209ff6ed887b0a98065d3020787db8413c8f80430e0302b74b86364a88579c0a))) (.nd 0xd0a612b (.nd 0xcdf2583 (.lf 0xcade29d 0x503fab88189392fc888174f0287fb2d840612b010cd60b010cb8b810b17cd0a0b7c2a0a0755c30384e3a0594abd0e1a5aa2703f82819068e6790a) (.lf 0xcdf2583 0x23c5bfed043a9ab0101944866c846dfeb0501f0c3609bc201878082fe4c02174ff404b12eabe505bea80180fb61c8a0e0974609e28b9045cca8066)) (.nd 0xd2811c9 (.lf 0xd0a612b 0x603b6a1019e2d0c63fefa11906b9a208df04344dbab88788135c78284b26e12671d0a16a28a975e1e0afd8217a411160f14) (.lf 0xd2811c9 0x22b2cb6064066302b1a1288a440f0ae92a3029ee201aaad8c169a905f2ce628fd60f8a625d7610dd2d8181ea1039779882fd818)))) (.nd 0xef0c0b9 (.nd 0xdb0fd01 (.nd 0xd80c7b7 (.lf 0xd5b6029 0x12081b0a88e604b0a7df81089a480a0e6288afcc0e3afd2c204daf9011419b5a815dfff8782ebe043077be81969a880a0e3820402cb8a020b1d28420c1f) (.lf 0xd80c7b7 0x1819062bee20b07fd320a03c28b9d90353dacb080a78913c8ceae94454d3e201ee4e813c398806bf2c102ef049182aa080a9d2811829efa0f94)) (.nd 0xde3e1f7 (.lf 0xdb0fd01 0x4706b9a0b020bbbf80a0643eba04d3ada1154eb7a301e39d10745c79f0a42430b822c0823410b5389048216cdb75f8c338f964a9d7a303862906) (.lf 0xde3e1f7 0x40d327a681473f7f7e220641af0f6e10b37dd913c1f143bf9e820cabc089dedbf02205c183590424e8b6f060a8c81353b3a681865cb240a8b6d845e2d22415))) (.nd 0xf6d2493 (.nd 0xf3df861 (.lf 0xef0c0b9 0x28a8b88900613f4e828019cfdf405f779a0281d4eddf4103d60d018110b7902537c9e4678846e8a022b9c7a0435b5a012d6dede018205c18e0c7c2204c1ba3a2c149) (.lf 0xf3df861 0x59fcfe54d471b2069ff200b0a2006313ed2059abecd140a1a7038ace2d0a0efb0c4a5e7a614ee40418c1f20441841f02815064c6240b0b9c2205907cf96)) (.nd 0xfd4eef1 (.lf 0xf6d2493 0x51be20108ab8f102c2ef8d142cfe20508da7b812c1a78abe184ce605706eabe582d28ea0060061801a307c283f80281b1bdf7e3178399811419e6105d3d888) (.lf 0xfd4eef1 0x27229018a06465819b1f841ceebce06666c3e04d179f7e3959821bff380608175e9d81548839c8c2e7b7a281ff2c843c7f2eb940fff028208418d5924c8c))))))
private noncomputable def ct8 : List ℕ := [0xe8ef23fe4dd6d,0x170e44cbf0fee43b77,0x461fce8b32a1c47e79562d4cb39,0x424c46d33177e44933778ab9,0x1f2bd1a31,0x5eea7f063c6526dc4af3923ac47ae30ecf61238acfc6f,0x67c847af132bfc7da11f0dc48e9061d39,0x2e13bae539335e6c45a7746a84a833,0x12684bf231a0f4493d,0x2eda58a290e2844bef167,0x1a3fc28a7d43865062caf,0xa83c8cbea5,0x3ae9164fc6a35,0xe5cdce61,0x6348b71afb52be5,0x17bdc1e61c4cf61321ecacb57b2acbfa312ec41f2cfbf,0x6ff8cbfe707daa7232ac3ae9,0x1add69064fa713af43fb1133c5bf6f,0xb8f70e88cbcff,0x56dc46c25,0x17fcc68ae948afd4f89c8e6f,0x177959d79,0x4ac8b5,0x236ec38bf0e0ab11a3f448f3063bb3,0x89c792b069cbd0eb062945fe9,0x3ebea717bec3af19c2cf0cc38eebd1b2f07093106ad7f,0x3ae91e48448fb07293533de42c61d41cfad4382b,0xacf2cd4e20e41a25fbf0e9acbeb1e54b791e484bc39,0x6dff4e8bc5c35068b275a3ccdfbf,0x1b2de41da2d43f75,0xe984693d172c33]
private def ok8 : PLift ((checkTree gt8 ct8).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt9 : ChunkTree := (.nd 0x144967e7 (.nd 0x11df2975 (.nd 0x10bdf7a1 (.nd 0x10508fad (.lf 0x100b7b9d 0x101af48f4202863a90341a63d812c2cb79018216c28be2a15c2cf4e026abe38116df2b923e029fdac40d536de068cc6580291507da815deb32315f88) (.nd 0x1083a1ad (.lf 0x10508fad 0x101a6ca82322b3608fde204916bf8a3769815488f790c676082daee8812abf040f9905c1b62aa26049e6603ebac88438c3a306c62e02) (.lf 0x1083a1ad 0x8472f740451a3ca610fc843a2f840fd93410f066e3630abac89a0fe0a15c1b7cd74084ebc1028f5b81742e7bc102c1ce6082fb6602abdc88))) (.nd 0x114715c3 (.nd 0x10ef5881 (.lf 0x10bdf7a1 0x15c18bbe8a8190679a3b8806ed2830b86f9048316c3a7ef820e0d2229da32201ef4307cb5a9082006707f80e0fe50caa2904a200657eaf961fff940b8ce0220820067) (.lf 0x10ef5881 0x40b1279827fffa0059377902570a8c3faa1182006117fb2c30dfb998206be23e0c0628a21072a3e3e606db08080fc081864aa660186b88e1f7c08817)) (.nd 0x11776db3 (.lf 0x114715c3 0x101b73dea04b326503c74504c2bb8e16bf88915462c882b9de20a075b810065525816234b86062684b78381a98276b2e0a0641870f16) (.lf 0x11776db3 0x8733e020e3af04205c8ebef0e3e60a05c192ac06077ba3f024779840f9d6c0a054b864d180a6eeb88c3e4d8e062705b62281c30ce00a05c1920f9a)))) (.nd 0x12d9f693 (.nd 0x12628ce7 (.nd 0x1237a341 (.lf 0x11df2975 0x826cdee08ebbb98236ea7a515066aae10fea4a0e121e26286da9a01141f68f04541b6bd3a18ace88015c3c6ff04070e34b848206c29e86818e6c02426a8a) (.lf 0x1237a341 0x40c8a0d8281b063c66516ebdd8434ba0217428dbfcb84278e0e0e0f24086d7e11ad7c381da2e862afe362244d0ab8502a22a0c434eb610b)) (.nd 0x12980b73 (.lf 0x12628ce7 0x23489ba081860bf2504e7ef844e6bb8184ee211137980c629be6315b102c18e23123818aed94067ae804b0a7a08817063fa4307aae888) (.lf 0x12980b73 0xa37ecb016091f0f5db0204f3ec9a0618f8f8e3abb28085cbde941a69822fa86a095fa0181ca3f02122af030abfd80c0f2c36596c72c0206ba90815))) (.nd 0x139f6129 (.nd 0x131c0dd9 (.lf 0x12d9f693 0x40d171ee60819b3ef848183af12072eac387ffe064170cf4703a7fa921ffb0164ffffb02955078aa211b3fff0c1be9a011b062d39c8e2ecef40a0544e73a98) (.lf 0x131c0dd9 0x628170fe401cc19ee8843f98722215c9e04066c2e0451f69940b3aa80a0541b27fe251777dcb82819ba981241fe9a220a0542aafef4282da2184c73c8124a829d8a)) (.nd 0x13e37297 (.lf 0x139f6129 0x4194a0eee1019e6904077c821ccebdc146dd831806078a7a1819e699626df02072d7c0a0441ee812081d0ae455079c3019f97c42080194d96bf01441c678e004b) (.lf 0x13e37297 0x142c2fac902344968102ba8e82077c619980fbc30701935f7c202a6fe045c9db0801443b6ea8c6fe8ae22064793e5818fae040bc92e688ebaa064eca0c))))) (.nd 0x184c80af (.nd 0x1538ff4d (.nd 0x14da1b51 (.nd 0x148a4cc1 (.lf 0x144967e7 0x457173b851c4e69b0817a201eb698412bcae582c340608170aaf6610ddf9c98063fffd08167efc218cbbc8c07bfaa4130ede282245d082cf04341efdc98) (.lf 0x148a4cc1 0x20a0dea0a0820063120fe805913adf81205cbf72213478b3e04536e9e621ca3c417ea004756487e10e872c0c1e792a11507ae35f04734b0e5b0f043aec81061)) (.nd 0x150f8bdf (.lf 0x14da1b51 0x202e62a1613cdfe199fbed8c277dee4205d4d02241a6af8453db8e16ffb40952328ee1284c1a6788e135e72381fe888424186dc6c2829eb904160f0c) (.lf 0x150f8bdf 0x603b36c0a4818206cbabfe842d2c8412ca060a5e761978be603f883f1eb21091389a0481aa9804060cacc88729e8c0afdb8086b2ac81811))) (.nd 0x16330817 (.nd 0x15901fb1 (.lf 0x1538ff4d 0x281f7edb41071e3af231192ae8a16d9e80473e5f6c18da28a9a0659f82028a3f84244e6df8a2aa20b32c581a72a882c18bfdf810b166d810c9c28c04) (.lf 0x15901fb1 0x806d8ec0819e08ec101ea610996ea843ed9b01206c1fe5a01820a01842d7dff6682df4501aa98143fdd360a0642e7ea8c076e62f0c46bc7a44d6b5ebc210e3fa16)) (.nd 0x168fda83 (.lf 0x16330817 0x30abb69848206c4e78110bb9b01642ea00436fc98c064eb204d07beecc0845cfa210bc76c0a3f8ef016285b07dc32504f6a20dc7dc102c2ff5f060718f0d82) (.lf 0x168fda83 0x10321ea6060558d63981801841baf88a0ebfb3f8c0b9fbee042bbc122f231fe04162de008286682248d82240b074defe824279f6382a21f018205c5f32c02)))) (.nd 0x19c88a8b (.nd 0x192143e3 (.nd 0x18bfdde1 (.lf 0x184c80af 0x12131dfc085c2ef8c7eed8a0a7df28025faae81058b488a0e610b23adb01079ef8160e88ea459070cf02829f3bac105d6ed8e4e5c6a04f068b34115) (.lf 0x18bfdde1 0x102ee8d0a061db2414a74a0a13797028196596408df64c8406ccef912067a6d91e304a206d8b0a32ba0280f07d9ec484977f101f5b361028e1814)) (.nd 0x1970c16d (.lf 0x192143e3 0x20beedb0613cdf4187dea4828e7c811c5eacc920b0108c26492d2aa05442916062e860a1cb61018f7eec201c378828130f5d60390be0f0a) (.lf 0x1970c16d 0x144259a8609d638020a897a384826d81b81d61b9c066a288883fee3e29fc0807be86667b32106e3581e06baa0053071d8c3fff18074ce0806))) (.nd 0x1a2f5397 (.nd 0x1a124235 (.lf 0x19c88a8b 0x50292811b3140aad380601e7cb2594d2c0430b18f2093d78c16121b042a8cf40683cac21e88072d6db01241c7f8020ae832202a2ba06479a18) (.lf 0x1a124235 0x182e2a20bf7e04322241923fa7c1128a5a028207c1d3ba0207bb013c5c601029e0c141af9be1018280432f1d28083de260297ff012c3833c04)) (.nd 0x1ab9b51d (.lf 0x1a2f5397 0x41c5feeb046eda6268590636cc383038f4a01981b73aa0302d7cf3c0590b69600594fdc70304eb60514b6efa681c2c80a16cc2011337ee8406ec34b92) (.lf 0x1ab9b51d 0x101cb6e821aaae440d0e190c1ab93a18ab2b80c32c80c061bfe2305458778142cbf78986067ca5b8191aa060b99b0501bed9ee30aa39e040b4c8a))))))
private noncomputable def ct9 : List ℕ := [0x1c6ac41d6b9599a7,0x1b5b44dc3923,0x3a332a09c4cf9,0x4bef45c3b3f9ec2df9f43d2f,0xff372bc5ded,0x221a47d29,0x5aeb1a7d5af3f,0x135ccfde1,0x139c6d0e4a49ef30efcc6877,0x1087f7f9f5ab75578843c29,0x3f671a3c43f75,0x14f7943fe4796fb43b2d,0x2ab94593f4b5c48ba1,0x6dca70e8fc396fa53d35,0x32e9cc9b1,0x7f752a98c39effc7ca9,0x3f35127c5eff1,0x5368c2a2fdc8df7179cc692f5b0b41e69842fe1,0x89a50729e32ef2feec6c23,0x4dad2e5cd2fbf,0x4b912b8c2c2395cbf543edbf52de43efefd1e2f,0x574a4aa31,0xf89695abd44cfd,0xfaef069daf,0x15ead0bc8750bda67076beb06dbb5,0x88690ab8a70eff41a6aec3d79,0x3e7571cc3a6d2b5921166ac19f7ec49f31fffcbf21,0x6d935125953faf678fc9fa1,0x562845e2f0a38bb,0x330a49be15af0678e532cc43a22fc597d,0x3f0946e7b]
private def ok9 : PLift ((checkTree gt9 ct9).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt10 : ChunkTree := (.nd 0x242dee5d (.nd 0x1fdd3fdf (.nd 0x1c09a7f7 (.nd 0x1b418501 (.lf 0x1b0b350f 0x47419ac912065a3028c83b80c0f2cb8081e24b82635e028150b6b7a206abc483b25d06061ca6b0c07c2205c1bb183a44d334a044c8b961fe888) (.nd 0x1b775fff (.lf 0x1b418501 0x1e12fd0a072b7a10b0698a588a0abb087edb01344ba6f0214bbbde8c22de0416299006cc0a1a28e848ba0a0f21133b2d3c0536bad2810b) (.lf 0x1b775fff 0x390a72b8425e9a098a66ed7a182be6de640d0e1e68087169eb620f072f961a2b8a73ac04343a2e40d0f2f681818bea8a060c3190267cd661150e7f38517))) (.nd 0x1ed18e01 (.nd 0x1e5665ed (.lf 0x1c09a7f7 0x65b8caa58f9eca0182064f9f00a03c7fa3d84459da8e8c0a7ff78040b9ea3f810c3dfdb70281c69ea0059064cfc182dbae64483b6ce815daffd9812d4b70a321070a3c70107) (.lf 0x1e5665ed 0x53121d66181fa6b3409be39f0c065eebb0885906bd960aca940b7d7e70fffc062134c2606007eefc0495a2c76230741efdc9c0ac9108207c1c2cd2211a966043)) (.nd 0x1f882b1f (.lf 0x1ed18e01 0x42c4ea08888150a4b71e1627e11b065eb01018c1fec8010c5a6ff781170ff8220609190fbf813448a3a028111faff8481ffbf8281106dfe5c040bcd26089bfdd0c42ff7804b) (.lf 0x1f882b1f 0x45506edbe28f82c220547ffe212b7c98a070045065fae81e07c93c120c1f0779fe301a2baa6198efa898422f205039748014d4f6ff811ddcb0181ce0c82911)))) (.nd 0x2182f513 (.nd 0x20a7563d (.nd 0x20264e03 (.lf 0x1fdd3fdf 0x49bf3fc0a0e1910641f32981242cbc28a9a78811c1e3a09a9b2888272a220a08200713299f6207ba4084966b8115d8bb9886a2109cb2e0a37ff30060) (.lf 0x20264e03 0x119c26c81a828399ac201fba107d7f88807ee620a03c2962882915125f16135f22401ca882c0437208ea518fa0e083bec023fc8b62128024e2e28051)) (.nd 0x213907ff (.lf 0x20a7563d 0x11c6825d08468c86072868e011dd9a8c020628b631bb7a9123ef80878a07292818ef33a144b4cee181ff88122edaa81093a2f84061f2d802) (.lf 0x213907ff 0x1820641c3f9121b0ca2681b3cf34081978184ab8103faef86665bfa288961a884b783c297aabe088151f6581e2be1206ea7a0608176318820ecd7e059))) (.nd 0x2254212d (.nd 0x21f7fbc1 (.lf 0x2182f513 0x600a4c6c1070718b0041c5caedf84550f180a2ca6507be22207c1e33a01902b2a8e8381cb24838ee119826d0a061cf040ba3ee0280f46aab4392eb3b88) (.lf 0x21f7fbc1 0x1e0fe092c8a33fb6e1019ea9060fde6c10b0e5a32460801b53e6ab0e0b7a3fb01342939d90061b7a0491eae261072fadaa214fea10d9b9f84651e72d82)) (.nd 0x23212f99 (.lf 0x2254212d 0x102c2b2f96c382e3610f0a282c281ba9eb8082c20d820b8dfb88c1a1b6c0a03daab98902c1dfef084e6d24083d38a860ecaffd822c5fbbf8c2b9b088172abf04) (.lf 0x23212f99 0x8aa6580a0b0b26a88341cb5f300470ab8e3f8a0bdb860a3bba2818e5e143fff081e4e2e220a01855875988122e66184abcc0a127c3591481706389812dcbfe86))))) (.nd 0x2959eb53 (.nd 0x260ccd01 (.nd 0x255c375d (.nd 0x248ee1ff (.lf 0x242dee5d 0x2c110afa7421b80a735d02c110f1c2240a8a4f860aae841c29b698a2b0d6660186ae66503ba0a8c0a79edd054468aab826edebc1470b6e84256bf3886) (.lf 0x248ee1ff 0x202971ebe48cb26f8c06ba79d88076ea1e0617bf380819b28aa081c77da63019e61090a6d85242960e0a4ac181b29aea581bfc8fc0536f48302088f9f98)) (.nd 0x25e7fb43 (.lf 0x255c375d 0x46c2bedc68301a6ee047aba0852082e4829b9c815c29ee319caa8820a682fa843fcaec509f0125fce3f8c232836481837e0c474cf0062342eae988) (.lf 0x25e7fb43 0x420801c42b7ff0c3afdbc04d0ffda00838eba01903da4582a6ed8281b063d320a0559b34147160cba496d65f8a4be69e9e4601b2ef84373c62062065f08815))) (.nd 0x27d2b1eb (.nd 0x273ffb17 (.lf 0x260ccd01 0x682aabc88075bf00a065beb38945bc982761cfa0a0542a67981344924d844c3eb4b01815c2a082c60f828130f5af1f8c2eee14722a7a483f8e329b38808) (.lf 0x273ffb17 0x40b2e7e31097c201b28d2e481ef008d0ae92a0870778a2302ca1ce608527ca7e0600fe282aad894367afa1130aae810d0a20e966738765029acfa4053)) (.nd 0x2892cde7 (.lf 0x27d2b1eb 0x40afbfc081975c200490acc34b881e79747018bfe2c2247419adb3610b0aaeac153437f7c21ffe0603f62f9a0ffffe119122ebc21fd2fa10457be3e90743a22f88) (.lf 0x2892cde7 0x60effba88826caaa05306fe68220820073160b22795eec981241ca8496a65c920b4b3e18da2ce888170b8b2a88206383be840e89f41048bcf811c7a8407fde1a08c13)))) (.nd 0x2afffa75 (.nd 0x2a15640f (.nd 0x29d06fdf (.lf 0x2959eb53 0x827dbb429daac8840f7d76081bebe018205c5868503efdd020bbaf04172baaf218182d82219dce9a84a207cdab3c0e2b1d82073b06737ae449ccf6a86) (.lf 0x29d06fdf 0x24e18ec0a04c1caba0413bd2411306ed79a1407af66182cb2888349e3bb080b0afe1918a7f0a4b62216c2ce59828117ec38c9bf8822bee36411169c7c119)) (.nd 0x2a9d29d3 (.lf 0x2a15640f 0x601aa050ddaba90120af0081be4ba008eebbe022a5be2182f329103b1f841d7bf3d082459943aab85441b61b600470b7e2cb0a3e3a28083ee6f82) (.lf 0x2a9d29d3 0x701b35d818a07c1b3d92a59fbee045274faa281875cea04d52d88a37f9be188ea611e81c06dc72f024a9ea80514fdc2e282ce2c8a0bfcb4581902811))) (.nd 0x2d20b081 (.nd 0x2c9a28f9 (.lf 0x2afffa75 0x450b0eaef020718e2c01801b6c060122f9a16fefba8c0b68aa04b0ff8083c19f2b0a3c5d2fc6c2204c197ea02073c2db041c18b0ff6782b3dc0a1eec0207dce4a8881b) (.lf 0x2c9a28f9 0x1090a1dae113764482dead821d3829b90120e3c19cf35f815c2f3af814c1aa6c844c9abe888166c22b81341f102c2ce22888f60627e8df6485e88)) (.nd 0x30998ef9 (.lf 0x2d20b081 0x27f2864a1a6ad960382f3c081cbbb221204c7828d2c205aa6d6e3138f02952a7c2e0a04c2cf096c501ab5c6e41512ca6404f5b4910343a68bf61818339fa10eaa4b84) (.lf 0x30998ef9 0x8fce0d0822eb781849359b0081ce6081cb9b981f7f2670192bea010d1a1904244f63e8806eb6ff845deb779018200710f3ae2d842faaaa1819aaff4301b6cb08))))))
private noncomputable def ct10 : List ℕ := [0x658af2358c9d3f42dfc5aa10e5cc3f6d,0x7feb0e7c4482f0719a90629439fb,0x987d1b3f49975,0x62a630f5cef0e9ad1d2b,0x171cc3df9239bc28f09c5daff56bff,0x4b2f48eb30b8e73,0x127c4db7d268cde86b,0x687b0f8b48e69,0xfd7d728d45d3585b93b,0x328e49d73163d45d6f5b0b44c7137b,0x1fbab0a9d2926eb56bc7ea9,0xbc6d0ae83d6a6957aa7520f5896d6a8b46e6f,0x14a27,0x76f6f,0x3abe41b26ac48f3131ac3f76b51e370f6b6b06b867063b31,0x5e4a489ed,0x5af,0x13abc4ebd2e1bddb670e6e2d,0xb49e31acdd1ef10f19c4d73,0x56ddc3928ac9d2f070877,0xe78d98a9,0,0x5939,0x26cdc4834cc5d67845939,0x7efb0e8af713efc1b2a8458ad,0x48fba41c64e5db790a2f73,0xbe3106fae7,0x16f63066a697faecaf65ed7a2b,0x13ffd06cd7d073e7b06cce9,0xe3b44d7f,0]
private def ok10 : PLift ((checkTree gt10 ct10).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt11 : ChunkTree := (.nd 0x404c9c05 (.nd 0x35d77137 (.nd 0x3397ffff (.nd 0x322828b1 (.lf 0x317f7de1 0xa0a1defc041c18f7b2c6029f1e021eb8604170afdff802073fe7d0a6b4c3a40f57e0450fde8a0bdd34045062a6e060817677938281d39801143de2201ab5f84) (.nd 0x330787b7 (.lf 0x322828b1 0x277f9aa19fca5e104d8f88815071f14061a7e185c39e8a2b6da44039f62019368fa4110abdb9f822abc7041707e9ffd081f9fa8409aafc821a8ff4043) (.lf 0x330787b7 0x203aad985241bb8d0807faaef051c3fa0e041ff924583968c9a0af825c820b2a39f9c335d60181bfbf018205c1ce381e2f98f0083ce1990427b08338b6440b))) (.nd 0x34a9d7b1 (.nd 0x34294fff (.lf 0x3397ffff 0x301932214ab2b02820641d69b94079922c106c4f2c0a074fee3c840650eb97e519878185c3e9013c1834f2630192380c36cbf4043233dec084b3cc040fa8e3c8a) (.lf 0x34294fff 0x1806bff4a040f9ba79810df9016c1a914c1a3fd7e1170acd8c128c8a0e1e3a20d6ac0a04c48e8481fe9f9017eff2092bbea863abebc40196fb0a)) (.nd 0x3513e54b (.lf 0x34a9d7b1 0x415563f81881a902c2a32319964094c65d840618e48884811cc40b46e0490e9ea8202aa7c6c301933ca21208018c693c1059a5916062f6ab04) (.lf 0x3513e54b 0xc27ac60582bf04849269852c2d709f240aae0f82532f0606de64413863f822f7a3a44b072e388842d59b20490f4fee51ae65e0a1a797c1130bb9b4816)))) (.nd 0x3cfff85f (.nd 0x378e5a11 (.nd 0x36697e01 (.lf 0x35d77137 0x4064e2010b2a798e6e8a76181a68f3210c9bd80c0b086f90a061efe2019f4966108cf7b0c67790a4bbc812419af916066ba3e02061a79901743ce5c02) (.lf 0x36697e01 0x289c6b80856af011418baf8180d12b9bba0416dfbc484c6180606ef7c202c2edfc28b870e945baffc2204c9a6a9040b3db3e98062d7780182006b43ec28502b28d88)) (.nd 0x3b195431 (.lf 0x378e5a11 0x281dfa901241efedb84514a0982061cea208eea08ed200819e1b2280207182e988801844ba8d2a09da88064bb9b0257fbb019aa728818345c8b7590c069eaaf02) (.lf 0x3b195431 0x583f7890281532297e503f77f8e06fef0e0406d0e09e8d880ada71f0e0b48f840f5668a210b26eb6e081e782019aee64086aeaf3408ae61aac211e880efe3fa9e))) (.nd 0x3f8d7ff3 (.nd 0x3df9e103 (.lf 0x3cfff85f 0x123fff10378fe8483cbd8f6405eb7e846ecfa61130a3f2cb01543ce441e203801243ffc8081f6b760a5545bb78a0081c3fca204d72bb2e2b0741e3a113) (.lf 0x3df9e103 0x10122c68c01442b7cb887ffc7a2205c492cf8606c931e041cce70204ff58010c6933fa6060817078d7040adf7bfa405ca0a023fef905c5d7b8881248180f8f92)) (.nd 0x3ffde001 (.lf 0x3f8d7ff3 0x8ece805f06ecbfe842cdaa380447cc3c0857a690813bcaa781873c061a7c0e67bd383018248828157b6f102c3d37c842d1b75c088192b6bae201e64b7e060919) (.lf 0x3ffde001 0x1820659d811418e3a8280f0e0db229dbf40a05c4f32101cb9b74402cbc147162f81243e68f065319a011abfe884060d3098e27d8e2102d25d108200730ffdbe05d))))) (.nd 0x4ad2b0c1 (.nd 0x45211fe1 (.nd 0x42f7ffff (.nd 0x414eac4f (.lf 0x404c9c05 0x202afdafe20497be88124da41018a8f021a7b66285f2b98847ff3404f0f3a3ad842c1e31e1046d9f4287ffe08cd63e020f2302e21efe107063e37f02915) (.lf 0x414eac4f 0x704aa3f96168b6bd841c2beedea10923a8f20453b5c021aaf64220820067171fadf0a273f7004d0728f01074b6c0e07bb21c905519b09810c1cfdeac486cf8c60107074e3af84)) (.nd 0x43bfdd11 (.lf 0x42f7ffff 0x581f3dcbc496b660a04c1ef4808170caa484d30cfc483ef5f815c29b9eae204f388012418afef6401ee3906074db82204c1a728280700a2e01b8288881d3fdebe0a006b) (.lf 0x43bfdd11 0x42c3aa4283becca6183fac9623059ee281ee6d92077bf43819e1aa0105ab88167a3a921b68f9e8e230c0a0ffeba201ba19ea099fbde84120826f88817))) (.nd 0x485c6539 (.nd 0x46e6133f (.lf 0x45211fe1 0x781a78f26182afd8940a79121e3b30081962b2c11b125bb0287ae09220531a8ff9e914c2df8188c6ed040af932b02220927f0a12ab040a4d3219f935806) (.lf 0x46e6133f 0x117b7a21ac7ec8a160d22d8406a9efe863a8de81849e621183f982171f6fe084c3b24104b37d021589fbe041c18e882610d1e4d3ea88c15177938289be2f92)) (.nd 0x498cfd8d (.lf 0x485c6539 0x1820642e60e280608170e9c358921329bc0a044c9fda862389ba084df4d84247b34801146afd9fc401b3438c8eaa820eee68181cecf74183fa1b0c36dafe21adbfa08) (.lf 0x498cfd8d 0x263bf74508aedf0207fc6fc02363aa8201c2018196d804074f62a860bc826b813c4aa49a8405faedb841113cb1012fc22411e811ce9a780155396db0a)))) (.nd 0x50457c91 (.nd 0x4dbe939d (.nd 0x4bdc8109 (.lf 0x4ad2b0c1 0x181348aa06081f065f044c59f0d200474a8882060eac8020aca6e504e69b014429ee50292bb1a074dfaa887a0e104b9f2c394b2f8820ffd71f960a6ff9f84895) (.lf 0x4bdc8109 0x11c2aa9aac087b6d92c081eb2a0406ba3fc843d7a79e060a250b13ba31a8188d136a6421d8f6e042cf9be18ddb99161e4c8885b130a2e301ee69e0706ff7d98)) (.nd 0x4f0758df (.lf 0x4dbe939d 0x18cbb8908813127ab02207d9fa48902c1978a100aea61906132af598e33fb6c0a0441be7f72387c6b90807c9e9e901f4a94139e2068afb3b941f1d26a06064bb4413) (.lf 0x4f0758df 0x11c2eb5b642205419fe581ae19fc105939e8e1fdbe206e0a2f68f86072d68c8a06b874f82237a66202e70eea120801844a39e01356da2301cb1c2e403d3aba2284f6780c))) (.nd 0x52b163d5 (.nd 0x51e95b01 (.lf 0x50457c91 0x283dfcca41129e8d820abfe418b8ac80881306fd38f8216e8320818b1c32501bbc0a04d5a398810c1fffe22287ce0e16177bfcc84520ff8287b67cbe507bbbb86) (.lf 0x51e95b01 0x220546ffdcec513ba0b960aa97e204f3e101cb2d8c22ba34581ff48be098d7d89206a202c3441316987e482829e842a0d0406986e514aa898a)) (.nd 0x53a1fc3f (.lf 0x52b163d5 0x41c2aa4a01242cbda6e213badf88263bf2101e66cb2102eb4888062d688020a3efdf84078f72f81442b329e2185bf09840e4aa0101e3dcb8203ef598444183fa10) (.lf 0x53a1fc3f 0xa06ba8c6e7e2c0490e28fbd0a07ae33d826ac111165e6a0a0543da8b742039e0d6210f273e1613cdb620d6259280890b2e28112a35b84273f260b1444ff822106b))))))
private noncomputable def ct11 : List ℕ := [0xeafff27dbc3ea7,0x3638c29f2dc1f2084dbbd,0x7ae9520f46b75174cc9aa2bc2c34ac1825adabf7,0x1db9ec78fbf439f106cd7d068afd,0x2a4fc486dbc7f2ee419228c19b5,0x1b2b4ce6f0e9fc8aaf,0x168dc4b61233e67,0xcdf922c944931,0x4a2ec182712afc7efb076e652338c8fb5,0x1dafac3eb30beb79,0x3af90e5d50be19c4c63,0,0x1b60cdcc39129c3b63895fdfb0ec97363bdcd965,0,0xebce75e9f49aa3367c43df9,0x2abbd9e3f,0x883b0bfedddbf066eef,0xb7a3b2e8ffb225c57bfd073b3f0b3eb716093927ec23,0x1709c39fb,0x6283f,0x18f7dc5ce9,0x1fcf5cf25173bc49a9,0xeba4efa3273bdb9730fa96d,0x39f4a44c31b4dfb5467e5bfe9,0x699ef0f9c459e30e69cab233bf8c4cf9,0xc97f063f392f1b41e61ed5d67dd5fb3,0x18678c69ebbcdc63731eef7a4dc3d350e1c4dea5,0x7867761fc1a3eec7f6f0a3fb9,0x11d71,0x5a65,0x7f9671a18ff06b9b9]
private def ok11 : PLift ((checkTree gt11 ct11).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt12 : ChunkTree := (.nd 0x6cd9c993 (.nd 0x62fd193f (.nd 0x57fff4ff (.nd 0x553fd40b (.lf 0x54bb4df1 0x532e492e062817071c0e069c39e811489fa049539eb23828a5f2229ed79f060a7bfcb100ab83e2048e8101b3c19cf3c384c3bd0a27db2819ad0a) (.nd 0x55f93aa1 (.lf 0x553fd40b 0x40a1cbad8281106baa5e85251a011c88b2808064a2bc8c068eee206eeb8983e48ee182f279f4301aa286241106a4018459698060ae82c0600609a0e901bee86) (.lf 0x55f93aa1 0x100b692df8c231a60e060a3ca20451f3ff0201c67b020e58f8d01146cf010b0efcfc604eee12095b0a39ebb843c5b738900fbf3fc81907dbbf9606a06891916fa7411b))) (.nd 0x5a3e9d11 (.nd 0x5953ef37 (.lf 0x57fff4ff 0x481aaad88169a821b9f64303f8616880281533dba0047227da2301871cea498e36d88344cacaac093179caff82161e37f0233204506a86ce860789b5b9e) (.lf 0x5953ef37 0x51daa4201a66db6304ca8b041c1ea2c64602e7a603f2688e0f0d9807796a1130ba8180b1cbe301a8806e9ec394873a102aa9a5a0e0a210d)) (.nd 0x5cfbfe95 (.lf 0x5a3e9d11 0x102e2934508af2abc04913baf7f0224bc7bd60485ca818783fa84369b3a385975c2a302efccf6083c6090e069a704111b5ebab8e07e83be02060ceae84071d64087) (.lf 0x5cfbfe95 0x8a8fb8fa410be2b1616ee3dd103c2823d76107879f2c082cffe84241ce1904442d38e7030d8bac180e2ae618283682af82544a37b9a076d6c217c0e0b1f69f06)))) (.nd 0x67b7c85b (.nd 0x653bffed (.nd 0x64504f7b (.lf 0x62fd193f 0x84d7eab60491baaae18cc29d06074a2e9020f1bb818c8a81551a8e360a03c4f2aa24201f141609e7a814499a4d863fe80e42d9304019f5864503fa4c04) (.lf 0x64504f7b 0x868f7e88547933a041c69789862bc8f6402ae3c820b8df6207ceb9e810d4f19e0481eead040a1be9b9413cf880a59aee82139fe4110e368903b29e604d)) (.nd 0x66902599 (.lf 0x653bffed 0x181beb98807eaa4a142fcb840eb9e2183e37a38041c4ce38183cb7a0482075fe36e841f998a06a088aeaa8a736ee606627bba8c8406dd3020b0e687cd82) (.lf 0x66902599 0x189faea08815279a620430adc33a8188f06bd63d10443ee5dba18897e112cbfa904e6a20381e7d8a6304a71e01802a64802817060aefb040fdbac1096f19ee06a1399ae886))) (.nd 0x697bfdff (.nd 0x687cb56d (.lf 0x67b7c85b 0x18387f8084449202091a5d241111b7bbe2828e2fe60452319e41152f19302200611328e9881909e3878693c818672efc1088fc413833e920abda4b108a07d1aa5988) (.lf 0x687cb56d 0x381cb4ee61949f6a08063a31a100eccb806807eff8d844f893c20b5aff78184fafb7048b93ae165b1d866e0c62101eaa582d0c0b2925e841c6b76886)) (.nd 0x6afc36c3 (.lf 0x697bfdff 0x8a8bdc860fbc6fa84a113a3e8807d8348060a1bf0085e33db61071b2b265112329021fcd3a20393c930191b821b3932489ca5b8412af69a860a99a9c18) (.lf 0x6afc36c3 0x81adefa04313b934b04169aa0b140aeff3f8626a87e08bb208840a7ee41839b08b0581a68820681872117079cfc208e2db02162d3d9858310611b5b76045178d3c982))))) (.nd 0x80dd58f5 (.nd 0x7a7e4f55 (.nd 0x76a27425 (.nd 0x6e59a17f (.lf 0x6cd9c993 0x201ab4d081e9cf3d1236ac82332a22485ae4bee103eae9824a5c2e2829ffc7e201e7248586de74193e3a80e07ccf39904c1ee9f0e22bafa0a04429bda82) (.lf 0x6e59a17f 0x124eea2ca418dd6fd818a15c3aa7f7a384afe8840adea09f6188ae4f060f69a7a022fe9a4884138ebee022a8af8d025ea8a6581e6c111c36a012d1a2d9028110f797e051)) (.nd 0x79ec1081 (.lf 0x76a27425 0x50f981643ff0e18171ffd901243fa3c2a181c71d301818f1982631e811c1fe490281f0afd24703ab0f8206defdd102e5bf5e085a09bc11ad06661f34f02) (.lf 0x79ec1081 0x1153972a040ac9ba10f279970081affe041c2f69aaa0a03c1e36c2e58486050be24305ba7f0617083c314df58060a99108200611279f64039b1a061a3806))) (.nd 0x7ea7d043 (.nd 0x7bf7bf7f (.lf 0x7a7e4f55 0x60120ae0503ef88141ebdf7c04061fefb81144828f90079f7fa0164492ede0304abe483f901ee9103edaf6593a923a8f810c7c27c10547eeff7c40f) (.lf 0x7bf7bf7f 0x28131efd10074e66382ae5928602afebec282c3fd105a3bac202d6da34053272ca39840f3ef1c8114fd308f6102aaea720a00631e7f828111f0be0107223f20060328881820063)) (.nd 0x7f91c9a1 (.lf 0x7ea7d043 0xa00651fef660a04459eeb067bc82e4111e5fec19fda8b880b3a68d8807e9b640b278e08265c3a20fffc201df6daa0621bcdb80660698ea704a738a609ebbed88) (.lf 0x7f91c9a1 0x403c24e3e187f77a88622a26110fe5e940f6924a864fefa4043137dea0761a0810820069229ffe0a00690ffffe05906aaa0b9c3e49020b8dbdd01141aee87e047060feef84)))) (.nd 0x89221b37 (.nd 0x8543330b (.nd 0x82e1b091 (.lf 0x80dd58f5 0x40e5f71a120688eb8010c6ee6aa44556fb864181a63970189face12072f3bc0c177aa4c8e6b49be08ff241018e8eae420801842e6993e40c97df90125a81247f71906) (.lf 0x82e1b091 0x10c8ba0b020bffe80a0454b25f06226e66182cebae8181bba90e1b2b3e41fbfc8904caef597c393978884450de98820fb96b981246decd7a7039a2dae11f1a4ae4802)) (.nd 0x866c4d87 (.lf 0x8543330b 0x42b3be60a03d4fb8d0e0f2a6610d311342974ca408fefe1090b6bb8b1c2a2d3c401fa2b0a8174f49ba6089f6898268ff0b84436a340a044f935e811c8ab9e86) (.lf 0x866c4d87 0x16044c9bbaf8101c0c43882e91a43df12374a7a281fafc016c8dbcb81809a3ea2a183faaa840f7e7a2204c4c75a067e6824481cb8bb0486b6ca147f3c84))) (.nd 0x8fc313e5 (.nd 0x8a67ffff (.lf 0x89221b37 0x15c4a62486bb428592ab844439a2d143339180b4a62e8e071ce6106b7f9ac084c642079eebfc1159738860e0c861ec96e205a6da840b5b29a9c) (.lf 0x8a67ffff 0x8cb68b8236b878592d3e80a0b48319883e78b79012c2e2b822684c72b81443866d3e38ec62e7a0a03c2deedba409ca892e045228e2c4018a5a30391aadc7e302eb2b38113)) (.nd 0x920b5c6d (.lf 0x8fc313e5 0x28192af0e5a3aa805723a9f0504e3bf083628f1b0c062a68186f63a2c282beeb841cce67f8281f16bf842eaf6380c0b8f2ee92136f842b0e104d7d62902) (.lf 0x920b5c6d 0x22f4e64197be2a8e26dbe1a040efbe9990464301fa4e78112cf3b32188cf1c9272fef01111339a6043138f2788e1ff8020a2b6d98a22fae4e060b48b1f88))))))
private noncomputable def ct12 : List ℕ := [0xfbac2cb5cd8cb3,0x68f70fdb46bbb131acb921,0x6383d137931178faf52bc4ef65cdd86d078df3,0x8b374259f1,0x1bf3bc2fbd0ef9eb,0x1ebf48fe306ae31,0x6cf275bfac5c6f84c967d54d33,0x2a88c883b0678bf0b2afb1e3,0xab8213b7946b6b0b4aaf06fd752a5f48e29,0x4f3f068ba30e5e4b9aa949f6743ebc38a0a439237eaa3b,0x629b3076bf106ecff135fc1a6acd4a27135,0xd83906ab60cc29b1965,0x14f68e5b8e5,0x7f97506bab316497f071d610a3da1,0x3d27,0x17873063e35,0xf5f61,0x2f3ffced69062a29162d610e69c483f,0xa8710e1951869,0x1a8b94328ad076c2b0a59eb0f9c3f,0x37fdd3dad72985db7b,0x56cdc4dbf069d330faec4f27,0x1ef3b231f6706896b365ec98394bf8c4b2d,0x170e5dd75070fe936b94a9a1,0x5ba50fdd49df50f4bc5ebd,0x5db5ecff3117ad7907ec61,0x189250798a707ff3d0e8fc19218c6d6d0f6c39,0x2a2ec193e9cbaa92b5ec1a26a42fa3,0x2974d5fbfb1b6d458f12b4f43bff063e35,0x71a3b3f2dc38f3,0xedd6f0a2ebf46395bbf7]
private def ok12 : PLift ((checkTree gt12 ct12).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt13 : ChunkTree := (.nd 0xc5d4b973 (.nd 0xa3eac081 (.nd 0x98ca3757 (.nd 0x96c9d4ef (.lf 0x95691c79 0x10a8bda96066efea047798a058deeaa0c0a4ee9b848207c5da5a6c203c2c960081bbf8f2389b0e36df9216cb3439d874b123e0409da781207a9e8a06) (.nd 0x97b8e2f7 (.lf 0x96c9d4ef 0x117076ef2c8885517dc920f6c7c884125ba4902667bf8311e64081832eec10fffba011cec25f904438ae80262eea0109d638080f78851dca23a0424c8f6a84) (.lf 0x97b8e2f7 0x89d26ee2587928389af3e8a0e0a321018f7a2218fd2e9840f6d6811cf7589623faba702ef080c0f3dbbe0c3a7a124be0490ffb60289d29a98))) (.nd 0x9f1bc8fb (.nd 0x9de0924d (.lf 0x98ca3757 0x103ccba3d84075ab68822ffc3798180fffb8844ca8f7f960beae0d0e070207aacf8e07ec28104faadae481cb4f36101923f79a014c1ab99e608ea7ae721858248fe107) (.lf 0x9de0924d 0x470fbf36205cbfda40621e5908360d8a26ce2c486aa84039bc9ba0571e7d6bf0e2a1a8c6b5df620ca23f124ed9963a5d28203af8c0281306cd72d04)) (.nd 0xa07d5bed (.lf 0x9f1bc8fb 0xe16ae7b910744c7ff8416fe22502da3df610ff708842a9c72207861bb6415164309fafc8c623a3811707dc63d02364084f32b12070408b76888) (.lf 0xa07d5bed 0x101c2bde0182873978381ae8976387d35d6a39fb6ee820ecc64a010d2c68f8c0b4b60a100669b2e8e3e5c2840d12082de0188baa68f6104e7b9884b992444f439f2ce88)))) (.nd 0xab6aae13 (.nd 0xa86ff38b (.nd 0xa6eec5ff (.lf 0xa3eac081 0x87139f65d841c9be9e7c30787eb113449adf2214b12e9f99062bfdaa38cbe9992066ce21198a088444fb7793e206c31c2c182a3204512ce7a105cee98a1fe882) (.lf 0xa6eec5ff 0x96bfbb860a2195b042a58b4906361e9053408527cc7a2018a2e3c0603c2f7cd6808f065cf3c062b1cb20431f6a0607ce6cb0c27fc1016ab33f9e)) (.nd 0xaa45aab7 (.lf 0xa86ff38b 0x103dbaa2a182d619fc185838d822bbeea103aebc0a063884121d6df0e4ac184dbe501d7bb78190e30e888150b3d90076c3c80e23edb7e0280f060a02) (.lf 0xaa45aab7 0x40fd3a50ff7ab0826a925d02801ac19b448afffa818305c4eb6b0424282082020f222a840e8d824cab2bf0e168e022f982c085166602f7f8bc081f0e))) (.nd 0xb32d3167 (.nd 0xae97c09f (.lf 0xab6aae13 0x5170f5933c821e0e64b811ccd72084fecc880aa82a404c69faa0451f7e66f9c3eabb60a006316bf81c0b8b5f9006ca65c02169c66a0206beb7c021b7af2106ffed88) (.lf 0xae97c09f 0x1a2b2d020b4107375eea601ab2fbe101fe04828e483e097d37d882f2e22a902aaba3c8232c9a9802120dfbc0281956fc3080281d2ed9fa284fa5c81343f74051)) (.nd 0xb879254f (.lf 0xb32d3167 0x2978bfda430b96009fe02733fbe0892ffe7220fdffaf2194e62417425de4193eb7e66306bffb78307b648120f2d20282dfe110d63f0a369cf2f02) (.lf 0xb879254f 0x20629a288e5afbefc8477bf2c384bf3f6c2819edaa0396d6240d134bee303b6fd320a074c9ed801254a7c9a6184872b64a10268c9437acf4083caaa0473bdf7d0c))))) (.nd 0xd80ba97f (.nd 0xcf7d5801 (.nd 0xca645943 (.nd 0xc7ce43f9 (.lf 0xc5d4b973 0x40b396bd042c7dfce123229e2086abbb902a59a788e2a0a27f043c69624514a6f9862c10fb34b817418f9ea610f0aad38b041e0aa80604a4e3441907edf8e08) (.lf 0xc7ce43f9 0x863683a10b13cf2a18dcf1e8216bcbaf01a0f326f62089ba6ee641dbe6e901f8e31f0416cc010d5bb3d04261c32099b3a2858e296a481937f6641123baeea8280f)) (.nd 0xcce08f99 (.lf 0xca645943 0x2207d9d36503ffce02c0f066cb0120c019c6e35810441f21c7020c9a5b841c292e80e3e39bf9081aee74c820b98a8286b21d3a09af7d882c0f13808cabec842cce84) (.lf 0xcce08f99 0x101972c8c2e79ee202d31a70182b3bfe2402df5aea408a61f3410d46ec68301ba0fbc203b7ff3c712beea104cff36401bbb8818206c3af1d7860a874c721110fcb60f86))) (.nd 0xd443fdab (.nd 0xd16e0b31 (.lf 0xcf7d5801 0x100748f6a0c068d319060fbc64c018110608e1f0406533bae230492196a082d64e043f6c3a28962d9f6401e6ee3e08d1eae308818307d3c2059aa0e1e8e34c846f6c64045) (.lf 0xd16e0b31 0x203922d81144abfbfa10185abb2081eb3ae228ea38e2008dce3f826ef8a22204c2bf4ff20471aaa6e281d75c70106ba2b7c303fbe48bdf4e300868e0118faad82)) (.nd 0xd5f716d1 (.lf 0xd443fdab 0x41c1c37ae0101fb9888067876b010c18f0e2a082966c822a49f1d863fc9fe085824981241cbbd810cbbb2832388ca405d33ee200839f60a0642eb69081f9fac10d) (.lf 0xd5f716d1 0x406cae6c8c523fa2081c7ec284570b2f36f041b5c814cbe648900a3d68053079ce4b028150ac823f021bdfe4a020beb22c9042e82206080184682c81a1f19a21072f3e37a88)))) (.nd 0xf48fc8b9 (.nd 0xdcd9c4b5 (.nd 0xdb0fdc4f (.lf 0xd80ba97f 0xc13dd2ca86272f7be8c0e2e240534309ac0a06c4c2deee101964fa638eea69841d1eeb90222fde8901241c359e4308b882a3c3ef1c0a1f2e3048678720686b8b7810f) (.lf 0xdb0fdc4f 0x95064db880a07e8828110e980407bc22085b6ff1030e1b2684cff872184831eec08687fd220a04c6ef8319e64c0134def5d90223facd840a4bbaf04)) (.nd 0xf2565979 (.lf 0xdcd9c4b5 0x40acbb2f28081c71aa0284e72b3e50b1f48a0d0457fee5f826eb966506db897e084a6bf86376962e0212ea38dfe081929ae2e0a662ae1c8281106df62f82074d240a0446d6aa8e) (.lf 0xf2565979 0x4b0fffa222154aa708901fff901ec922581a63f2041d3edbbc087fa581012388280f1e7e10445a68b7811d1e2cf20608173f497e38ceaef7a104a75926417beca06))) (.nd 0xfbe51e3d (.nd 0xf69456fd (.lf 0xf48fc8b9 0x87e64834303de2104bbc2204cfdf68843f0da048ae2210fc3cf960fe8144509aa824403f34ab8301ae28a6293ba3b061bbb040b38be18cb6cb82) (.lf 0xf69456fd 0xc1e2ca8384f01142afcf1006aefaba0517fe838fa20f081f08200a0448a20b122f3d0852c901a0f9f7f029193ffa7a582838f2810f3abfbdb8412aaecd90)) (.nd 0xfec75821 (.lf 0xfbe51e3d 0x481fab9be08eb6be013468f2b64183ae09e606c060ef606084194efe3a941fa93e5068b48022a4e7f8081a5b708980e9db004d0a0f74c0e0e5975e0416be30c0a178bb5e8c) (.lf 0xfec75821 0x12c2b7ffe2381c70101974c024a48bc087b27afe290fe0982070da8c01808dfff1054cafacf00979b4f180f0fb3b914c3a63b01808affd8e120ef6181d34932417))))))
private noncomputable def ct13 : List ℕ := [0x7a5fc1b350e78c6db1ec1ba8f43d3506aca71a392b0ffa6d,0x7be10658c1fe9c4db61,0x1a09634a58448e9,0x6c610e3dc68f1,0x19ab3,0x7bc2f070ea727dbc18e18310fd8f1138e4fce3,0xaaef06ae2d3fba23,0x1a24e4af63,0xc8630a0a7b168dc587b167d712f6b45ba1,0x6ac75126ebd,0x1d31d58c61,0x159731e9b6ca4ac33,0xed319daf3c8d0e3f0e1c7d,0x234fc18edb41d6ae41ceccc19fa8cfebf,0xdeff577cdb9fd176cdfcf9,0x262b5cabd76cc458c7cf1078837269ff7,0xa83307cd21,0x23683d0a9ef9074eb50e0c4bfaf,0x174fc2f67acb879,0x1a3dd1f64f43831060da7071bb726ff3d,0x12dac58f1,0xefb11b1b46cfd,0x128789c9a2713e86f0fccf14ebaceea5,0x183fa4e97bc41b7ad418a7da9,0x4bb10ebe4ca39132fc6c23062861,0x1a62e44b2d,0x3bab95ef3b17acf10f2c23,0x786b07987b4baa46875,0x4b21472959fe5133ae967ba39,0x6cff936f9c3ca0943ffd0a99270eafe11adc250e09c4d751aedaf2e1d43a7f07ebe9,0x173b47d2912fbc2dedbc2bfbcf30e78c59710a4deb]
private def ok13 : PLift ((checkTree gt13 ct13).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt14 : ChunkTree := (.nd 0x148ab94d1 (.nd 0x121620133 (.nd 0x10bfd7a01 (.nd 0x1053d1527 (.lf 0x100bfdfdb 0x8cdbbe74303bb7eb4291a7c402fbe97e6828a610f066c3290e0b2df2e842d68e6e6021fdac1068b0d08472db809dffab1022ddb8e0a3faaba2091b0874c84) (.nd 0x108647221 (.lf 0x1053d1527 0x6065831f8a065979e041ee9e608683eae214b234b65a9612180c42c8842458eebfa0878fba2a209c3c11526e9bbe902db8a8804079b61c842cbf63802226d77802) (.lf 0x108647221 0x16335da4117073aa1e1034897391252bef3f04262de1a84068ca0d88079da40570acfe030cf78d861f186c381f043fbf8607eff49813d4ab297c04b0648fe804))) (.nd 0x1146cca4b (.nd 0x10eff787f (.lf 0x10bfd7a01 0x4d1fb9b2e9a66ca02c5306096006081d3ebf6022054eca780281f22ab98127992434b720574b2bbce8e0b3f0a179bbfd0a23cdb0b8281b438c3a084db0f6a483ffdf12) (.lf 0x10eff787f 0x4062f01341eeee32083dfcb3c201877b30096924f100edfae1096b8b3a88a1240603c1a06671df8209139afd982167eb820d0e9da4f1242eb3d98281d664c98)) (.nd 0x119092831 (.lf 0x1146cca4b 0x956288acd9806a05b473af80570baef9a84067cf0f2a062233b9082006312989043ce204849e6108aa1d100a9cb410effe9120fdb3098280f134c3e0a04d9abbe04) (.lf 0x119092831 0xe078926f0653bebf9811c19a7d0212fc021e1ae4c8217493bb824b8ba4d0c5f88600a05c2ea3b98220babb841c4df49044ddbea9fc0451aaf79c88136835b8677db63c84)))) (.nd 0x1305167d7 (.nd 0x12cd32571 (.nd 0x125061655 (.lf 0x121620133 0xc063facd0222debfa810c49adea02019ae876281bae8bc2819ba40f229faad06421aabc042c2d21822283fa611322cce4f010dab6dd0422c920081876b6c10912aa65884) (.lf 0x125061655 0x55736c8e6e6ca8060447ffbdb44019a8c68110928a3820bc73e6e082f3a085061eeae3230df7ebfc313ce0111fa0d02534b2c30ab7edb009af338822e3e63984)) (.nd 0x12dff3e19 (.lf 0x12cd32571 0x8492098280194fee980a4eed7a09dcebb0280f066ae5d153c1e29be8413635c6218ba014c69f3fa608f9fdc043ae9624048a98860778f4b020a3ea1c9035cdb4b8281b) (.lf 0x12dff3e19 0x81d6b8fe0a4542e6ce22106d72f844e6b2440197f9888151edc7a06281b1ecbff8144b1f7e19cca2483938cbc511fb0c8e56aa81a91a7d8b21049048190a3e2ae04))) (.nd 0x13d761381 (.nd 0x13987ffff (.lf 0x1305167d7 0x113b6bb821fccb48903c9e1213d86639c8fba94067d60e0280f5b29bf8061e9a7da8c0b0a3209d93f8841bdb71990066d60c28101ee9c23c964e3cea209fa5804) (.lf 0x13987ffff 0x610fa2aee61ddae28f8a9c1a0f49221195f48183fff7c682c3aefe1089b0f84341a75c3209ae629f650f67d914725c380660e0ca0213aa288617c9e7894)) (.nd 0x1427e1f7d (.lf 0x13d761381 0x11713d8fde06179ae680e273ae5b044b6ce44819ffc8a1ab9bfc0280f138fbc10ef25c900613a6dedf901a6b6f88246a9f4097cffa04061e38b0e067e2c0512a6cebc82) (.lf 0x1427e1f7d 0x285fa0efc104960a7c10f52cc7c08ac26802077b7c91406a0a04c9830eaa090cf9f7808cfe7db4413da4f04276f2aa8a817661fb490180f128389928dea088da5988))))) (.nd 0x18dba5a3f (.nd 0x15d2fa0a5 (.nd 0x153011a0b (.nd 0x14effc12f (.lf 0x148ab94d1 0x40b8e68b0206aa7f9103fe8260475b6db7c020b5ee8c8c0ee8e43888e29e648ae67ca208eae7aea381cad8f6081c3efe409eee9e3e304dfd9100edfa8101bf2910) (.lf 0x14effc12f 0x122f5c37a041c59b60512adb1256a9389940a0c0207692ae0456dc6a087c31fe204f1e7e31e81144f2d9ec0496a28847a4c6a08783bfba20aa8213d88a)) (.nd 0x155a7f201 (.lf 0x153011a0b 0x304c6dbf2194eb88013459b628aba1b08815564c2031e9f1a851c2b60faa301824828081871824418877b063eb9f1d82364313fe630cef5a6641c9b1882) (.lf 0x155a7f201 0x10f1f4b2cf040649bdbac185fb6b0e5b9dfae041c1ae1c81154b729011d0bb7b7806053fe2406c16bf922eee3be02851170fbbd8c135e2ea103dfeb6c8a0f7876d0426e875902))) (.nd 0x173efba43 (.nd 0x16630456f (.lf 0x15d2fa0a5 0x682d358047239b64028840b5920f8280f17d80613ca77a84665dea20d4fd93a80c5e6e2bb0a526ca29810ccaa5bfc0a08197f48ae11706aff0aaa045730e887eaea604d) (.lf 0x16630456f 0x193bb3e02341e2ac70d028155f7d7421506ae2dd34045061ffc8a2601b22f84068832f22185aa58022aa09ce2a802333f3cd943efa6c087defd100e0a61d926e7fb8c08)) (.nd 0x18933618d (.lf 0x173efba43 0x87be2d60086ea2f81820648a2c80206c8e7982179e3dd842459aefe62247c6838319877d0c2fff28281c21f6ac8a222f3b86440bd2a58fffff845c8839e0c2a893fc8c) (.lf 0x18933618d 0x81bac92c04b0bcb8446cdf9804459a8a070e2009eeb9a0a1a698e132f781028bac3a0a0644d318b008fae4a0c463df009fea4c8c0e8dead903419f3da4f04)))) (.nd 0x1a217e69b (.nd 0x19a40188b (.nd 0x194b6d4f1 (.lf 0x18dba5a3f 0x1148d39ff2091f36d76102cba9f2119fab98423ad72b861ea9f5f8446ad2e406c022ade60d020a1febb06060a041c4de5e04525af8884166ae9e885aabb988e) (.lf 0x194b6d4f1 0x40aa868e043ccd3a38bce7a104c1ce3818364e6a187ce69900ffaf6383e74860296ee0d8c5b1e2ec8252ee68c10352d34057078a88371aa8b820b983c902)) (.nd 0x19fff2f8b (.lf 0x19a40188b 0x16068ce6284b3be3a084fe2c3c086eac8fe301d20f0242aa64b843ede20d900abfabe84071b2dd10343f8c222cefa183b9a3849ac75f8291d6b4879986670c86) (.lf 0x19fff2f8b 0x60cf64062341a33b0180f0fe966281871fb208512fe34081bb7ca83089a68320950a2c3a28bbb20451febe02059608200603cd834199da2f82065f6030edab8b844d))) (.nd 0x1af4fc9d3 (.nd 0x1a892b575 (.lf 0x1a217e69b 0x110d6810187df28104f3788236397219faf9cf608ab24df8389d77faa04533bc74395964881142f3ef3e286d20c2c10b0bdd7be0663a93f88413782be021f1ae3a02) (.lf 0x1a892b575 0x487c6ee66319ff7a0e360bf9c821f8bb89846238328014c3c2f9bc201ca3a64103fa2a020bde6ed02819065f3e08ddb1b26208825bfe20893d984356e33c60219fb6884)) (.nd 0x1b367ffff (.lf 0x1af4fc9d3 0x10d72283a485870bb8205a22928108c29ebc0471afc2608386b930393eecf3830bd64f842ca822d34102ae8d7c081e38d621072fa838302d3ff764059a6e3c482884) (.lf 0x1b367ffff 0x3848eca842fea74705cadaa4083d34af031496896a206eec14d062efa081cffbb640da60be418ae7b86e385dee92e117a3fb6650a9e08a2181834ae208faf2f10))))))
private noncomputable def ct14 : List ℕ := [0x74a6f0e19eb,0x4bbfc438a1323e47c3722a84aeed,0x1aa8ccfce3,0x64f67060b3b0e3ef33f6945e73,0x38650f7a25121f44a2b,0x43d94d833061c6f0e2aa1077d611adacbbeeedfc6f,0x98ad3e39b3,0x5f1b43c7b,0xa2973,0x98e70b4f670abc2517eb6d06b9f7079def,0x397b,0x4a39791f2a46d79,0x260ac59e36b8c4bf23064a730f1d3d,0x1db98c1b2f95e8f71fcc42fafd4ed27,0x2f6b43c370639e90baffb,0x5db30a78f7129076aef,0xb29b53359d5bb9,0x3a2f06fbad,0x7f4ed4933130c2907a821068a75,0x76d7d,0x3fff44e2d,0x6a9756f1e7b0ede2d,0x4e686d178cb33f3957b35,0xe48c49250e5bbf,0x6a8fd567ad087f2febab262844861dd7d65,0x1a30cdbde37ad8c1af5ef50bcfb56bf843ead,0xcaf3,0x6996d26abc3f6d0729e7,0x7f6a2912a9c6a27a43cadac5939,0x7e60c5be370f2d65,0xe2cfb]
private def ok14 : PLift ((checkTree gt14 ct14).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt15 : ChunkTree := (.nd 0x2730fefa1 (.nd 0x213ccf619 (.nd 0x1efff7bdf (.nd 0x1e433c9c3 (.lf 0x1b98279a1 0x8ffe49889597e6caa38eba6daa2859adfaaa8207b8baa2628a9edfa188e061972c3a0873b3e7bb810c497c086ca8a6a401e30c7de880a1aacf82065e70611baf80134e963f88) (.nd 0x1e92f0b39 (.lf 0x1e433c9c3 0x1892fadc70501b78e1a1fffbe0a055dc6f810443a60e3879ca902effe38048200613e6460c01a4fff0e0280f3aa9aa7118a5d165b9d26f01141bac87a512ca9e2c1093a7f7e10d) (.lf 0x1e92f0b39 0x699a7c88e4388f60a03c1c37a205059b7c0e669b36388881820641877d6d80280f767b841ea8ecb0881343f8e6f887f69ac201fb9ef6404fb396638197da2ca0e066c37802))) (.nd 0x20247e839 (.nd 0x1fe3ef8e7 (.lf 0x1efff7bdf 0x4117bbe6a284c2cbec410fb88e830c40b1b9fecb120fe4828f0783e7eaf811eebbdfc309a6097a04327ddbc8902cddea9b81819b3fa3a020acf25ae6408f20bbc159) (.lf 0x1fe3ef8e7 0x602830f8165ea3d808072e9436af738866e4a92164a28b94641b38fe029383c08f27fb9012297dd9c3fff1e3f8820068536c7298e122cf8c86078b2e904)) (.nd 0x20b4875c9 (.lf 0x20247e839 0x3188f5a28094d2382010d2bba37b8812fffef087b7aeaa920eb8ffb0412fd73b082b7efae02326101f7282a412833ff2789fe8d81820641829caa08b2208e6407d61a04) (.lf 0x20b4875c9 0x4061168f2a98280f06af7af3011352b96e103ee8f28298de390a1a2a1a32fe67c8446a8e5d9062fd6cc82270f014c19effb2297a25cb019acb99820e3da7b0207bd06)))) (.nd 0x242c48029 (.nd 0x228da47ff (.nd 0x21a7c7ffb (.lf 0x213ccf619 0xa07408ff219842e38a4e047f0870207a77a2e287cb8a74183bf6ee820a937c34082df3ce0060917066925aa4085bb1c2e187fbe82e0472ecfe0e0c0eb8ac781faf906) (.lf 0x21a7c7ffb 0x606678a090a73f9f9f8881d0b5f739823bace4405ca3d05341cb6922205ea6f2c1108338080eca6183a04f070d24a0c3adde5b860eeca46028f3f980bc8b9d8a065939cb0093)) (.nd 0x235be2e23 (.lf 0x228da47ff 0x89c3bb36383f8e0669b8bb840d47de101b8b2dd842c1fe3875e812c3837f2204b364ce1812526fe068dba7982577a0e436f6e08896787e082865fe4110d23896) (.lf 0x235be2e23 0x106f3ce70481972a779044cc055070c7bc080ffba9d181fac12063de9f814c9b338bc3848eb9e428292cd22c12064c2af92071baa309aa786010196fc92061d2ed04))) (.nd 0x25b3ec8f3 (.nd 0x24ff95bc9 (.lf 0x242c48029 0x103d8f23a70085a6acbe111fe9c32397fbbf721829fca76082d014d0ef9db409eaece34303f8426cf248026fd9218902d6a9478c0fe9e780a677c7bb82) (.lf 0x24ff95bc9 0xc2f5b340a06cf98632f9efd0213ecf388e07892fa840e3cfea088190618a082a210d103c1aef896476cb088234db60bfc202fb78a439feeaef6089cb9ee8301bfeba8d8e)) (.nd 0x260bec61d (.lf 0x25b3ec8f3 0x406ed29d0222e864f812558f69140a6d90076c7480444e9f3c7e08ffed8040678fbf841eebf4b0e0688b9c2a301dfcaa41878ee80135e86a986129b27c88c190f382ef8a) (.lf 0x260bec61d 0x52c19b0dec30ed32820066066c3c8860ffff598281506c9fccfa38fffc40f423a68904251e39cbe101efebf0a010d2cb7888067dabf0e321ffdb8206bbf6e820f6d63df8282afe08d))))) (.nd 0x2e090dac1 (.nd 0x29effa981 (.nd 0x2894af139 (.nd 0x27c201e5f (.lf 0x2730fefa1 0xa4bff7380433bceba8a1fdf6a0a16dee33c3e101b6aa923e8c2e183ce59e63019bc92240f378eb2e0a339aa7c08063a2ff7a304f040e59fa8041cbe2dc240a4543f88) (.lf 0x27c201e5f 0x2475fbe20282dd29f042f7e64e08639db2a127a08084cfd7fe8c5f4820060801a429fff0a3a6da5b0c6fce7ae8a3a7aa1b841abc34209bfc9080b5aa2d1c065a3c98281f)) (.nd 0x29501677f (.lf 0x2894af139 0x2038a1ebc04d07e8ecb8e23fcb6c8e5ffb982e4ce9f120b0d20305a6e86010d424d2d890560fbe40d564dfc4819f78b840d27b802722ab3e02065da9c7220dbb4b7e220069) (.lf 0x29501677f 0x401a678a00a044ab7240d3769a0b012d1defcf629a839f74119cbb92c44d3a7aedc02063b63be840b7e0888060c6ea0a22a9ee04b075d7dc020fde78c1206296cb8e07dda9b02))) (.nd 0x2ae775a81 (.nd 0x2a9ff4a53 (.lf 0x29effa981 0x4889a7e7e0603419bc8659044c3f2096c060225cf08860a1db080c0aacaa9845e0b32c14063d821419f1dab90e17b8efa8a173b2ef0c22cc35e0c0e0c7fd1c3afbfe802278c6eb10) (.lf 0x2a9ff4a53 0x11349ab5f3429a8a6b06769d3e2098a5c0a4b08f19840b683aa824a1aa1c080abf2a10ab3b8782958b08828171a081847bf0a069f6490a562c22041a4687df6a11d)) (.nd 0x2c69a93e9 (.lf 0x2ae775a81 0x1006bf3ca8c0b6ca99202148f2cb62029bdfa2e026b1ca1f04068fbb90e43af71a82125d810c2cacb86068eab904651882060f3ed62501abfc6441aefc113564fb4986) (.lf 0x2c69a93e9 0x102d6edecc81442921e3eb880789209ee4818b7dafc0213ec78090c70eec2818f1a3a287fecf8e26af7c097bfb8880bfc75f820b4fabaa808786cce4081ce6933b04176930a82)))) (.nd 0x33d5df441 (.nd 0x31e0ae0c7 (.nd 0x30fc3cfdf (.lf 0x2e090dac1 0xc3e6cf08140b2e2e83e081c2be823faaa29241028bdeb8289ee4eb6381f3be8c220cfc0a45d68a7e10666ebed02143a788a6d8416fffda0c1ffd848a07cf8340623c1b72a6a50b) (.lf 0x30fc3cfdf 0x397830e0e066964866082ab2d20081976baef042c2e8e5faf821a9ca60908f9c3428cf33b0a139a209042c5a66dfe04d5fedfc0a05d9bfce90743decc6ba8284f12180e)) (.nd 0x33183fdff (.lf 0x31e0ae0c7 0x102d1ff9e90445eeab0206b8e2109064e38f810c5f22a6040b0b88aac6851b8e0838283ae2a34182da9d74101820b2e099de8ba0213063ba58aa302867868c8c068a28f6410e86886404d) (.lf 0x33183fdff 0x8130e75a1016182780e3efb33d8881d4b6a2404d7ffefe14f36cf78e10830065072cefa8280f1fff88820801a41da7e69e042df977c0115aff6d7c06081b0e6b7eb8198cd3a30fce79901e6fb0051))) (.nd 0x35736f6f7 (.nd 0x345ea7de3 (.lf 0x33d5df441 0x10c5c30cb60496be9080addfa095f37a7a282b3d932106ea8f1822dbf5908072f39b8c360d0476eeb8b84641c67eb4288ba9b20411626eb79841a6a70c0807487aa06) (.lf 0x345ea7de3 0x85db9f60081b21da4a0e06dcea8200a0442afb974068066c38f0413db2e109fb8e0646ca25f0406e9a7a3e10186cd6380223ad28982471ab790a1b4e79c042b9bb8081bbbdedc02)) (.nd 0x36452ec03 (.lf 0x35736f6f7 0x41c2b3eaa228187a8b230fd65d7604306eafbe8a3e9f2de1a077a33b086a0be080181143183ce02568fe8081baad278846c28ac808128f6441adaef8417e8abd860f2821a82) (.lf 0x36452ec03 0x40e488c064bf9d8c0f69f9f1607bc68bb82839b6eaa053070a64af044b2fbfa9c0c06e8bdcae31affa411aa186e303963e7e10b170c70a827eeb2e182823c780818aa86de02))))))
private noncomputable def ct15 : List ℕ := [0x7cd7f126a41d6aa46bb6bc7d7b,0x6e9e41aedf250e7949dab4fc842d25e4786723ea5bb71,0x13f7b0aacbb2e9f65,0x3f6caf27ee71060ebd,0x99257f3ac6e633ffe2f,0x6f3d,0xbdf6ab7,0xc969,0x12fd44865,0xd8a513d,0x1876c47c27123c3b,0x9b37170d428f9fd08ed06dbed0e5ed886f,0x6ca3950e270fb9bd,0x1870bcda7b069abb,0x1782913dd23,0xb966fcfd7f,0x3f754349469f6fc1879bc8f712bed21,0x3af942d228cf825a6f,0x3c610aaafd4fc942aa9bc4b3b,0x173a419e2fd4db6841cfcf5fd7912e86b0b1cb12ecf43c75068c2713b9c8c65,0x99e6bc2df4e43cf16e4c469b7,0x6ad2d,0x32fd35,0x11ef1077f75234f44eb706ca3f421c48c3b1eddc3a3f,0x1863841dad8af,0x120e2933be53827131e29,0xe3b569f1327ae30f08b1070e2112f9b72ebb75127a2122aec48e9,0x3da3136b43cab,0x8d3d0abc6f33ead79ed,0x1de4fc386f,0x5c2f170a5ffaf]
private def ok15 : PLift ((checkTree gt15 ct15).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt16 : ChunkTree := (.nd 0x4fffd6bff (.nd 0x434c7da65 (.nd 0x3f29c5fff (.nd 0x3c85f7f83 (.lf 0x373c450db 0x123e490c07bae7c161e4986162ffbe8a820801bd7ef9d3a082e2bb28204f2e9a2904225cb1bb809edfa962113d6edaac840bba6e962210aefcf41848b0fbfd8c076b2888125fda398a) (.nd 0x3d257f8d1 (.lf 0x3c85f7f83 0xc7ac8103fe8fe581fbcf7e04d1709329013c28248167edce422006307c82cc903d58ffc6a402c2bf8482006b76fcfe481ef69e2402a60e6d882369b6cf0a4b583818782da08) (.lf 0x3d257f8d1 0x13d18aaf32187fea9a8c9807a9b4202921da8101f21f20203eb6d385099b6c0c571d76302833bffc0207fd30e823afb349888130628feef4181e328faf86063835a6608f0b9a79a94))) (.nd 0x40e7fffbd (.nd 0x3ff3787c3 (.lf 0x3f29c5fff 0x84efdb4f86370ff6e0a3a7d2c397fb0181cb7bae2819f5a27a0a0e9834d081eaef8d04224b29c8482006b7e096068c9b9d96328fe8109068cbbca804566392aa010d0e70ab2113) (.lf 0x3ff3787c3 0x21a7ab8e0124296ff7de062efdfac0a52eebdf847f6b0253ad6cf904ca8acd76089da2a76202e77f2e5198e4ce208f9e3ef620eb2f9f4208f6493208cbf7d3806081926fba2988)) (.nd 0x4277e5f49 (.lf 0x40e7fffbd 0xe13996880c4e1b022649a58060e9934aa6202928802815072e888019c8b8837f8a0d8c0a1e25984068ee18ee10282a8b4988236a6ea8c7e182c30e9aa988076d2b9f0043) (.lf 0x4277e5f49 0xe236b60d813c5c7c82e10946ee6ea881229e6183ffc808630ee9f0164fffff920a49ade020b1decf3e1071fdc3788280f37ab6bb8816386ff84275abc0515aedac8140a3a21e0a)))) (.nd 0x4a602a6ad (.nd 0x475ca75c5 (.nd 0x44e8d9699 (.lf 0x434c7da65 0x11343979922083fe1e2d908127ea8181d7ceb5c820708e4df0051130812335cf022106b0a5ef5f827698ae91812c82438bee7e080b59e980c7bcf6a282b6a9a48040a1dfad0c) (.lf 0x44e8d9699 0x703b22f61f067e5c2de02537ffae8a1b9e66ffc1090bc9bc101b7e8e490a0bdd6ccb2219d24220549a34d661178e08a60819ef82828ee3beb6085b28ff24029e8f7a0a0441cecbbbc10)) (.nd 0x4870769ad (.lf 0x475ca75c5 0xa2fcab588c0ecbb7f86462182c2c977b027758ae2304c1963d321110fbd31db0384d8a12eeb02828f782a412d65c90348a73df61828efdac04d4bcd64d020e6bb9a02) (.lf 0x4870769ad 0x29fb7a9080e6f68dba104cf4b820bfb24c7a0819e7b3ae041c19369012c1ab4d0e074b6fa7e181cb18e1a840bbbe3fb409b878a70209e6ffa42189fbe2408186ed0e06ceaed06))) (.nd 0x4da0f5c6b (.nd 0x4bcff63a3 (.lf 0x4a602a6ad 0x8d32def5d120fba60296961ca02818eb8e0109062abcbb004b27a87dc9e0b4ba2181bb7a7dc885bba61e0206d8efdaa093dbcc640471eec36f0a73ff22c041c1a6d9fec080f9afdf06) (.lf 0x4bcff63a3 0x40b22da69b3620597be70043062ee5cea04d0ada2b93c1204429e6c3c081962ca2408e33fb84192f7b20801a03debc90342afacfa308d79f30194e6e924501878f3c182c21da240cbecbfe10f)) (.nd 0x4f5f76141 (.lf 0x4da0f5c6b 0x4829a6a7df160a0d6bf946f597dc810c38f0d36c8c2ef9f8383eb498667ce619810c2b6edee489c3ed0a0bc9ecf026a7ee499a0a4a7fe014cfffff8c0bcc33a6a28287fbafb08) (.lf 0x4f5f76141 0x23efaff8922f3f39e9c32396e202cacaae201dfdae1d0226adaa1818f6b94221874e1064deff9aa04f0b7c73a0a0ebefbe821a48ffb880b28ad990063f7dcac1119f5e8a))))) (.nd 0x62de3f9c3 (.nd 0x55a29ba75 (.nd 0x5343ba61f (.nd 0x51c6a3b67 (.lf 0x4fffd6bff 0x8179e84073e72c7230dbbfe08271c7ca8816ad04163fadd047b58eff8c0e0bb3924203fafd61e861a29a7e1007da37a843ddb845e7be8a92067ba7b62605960818) (.lf 0x51c6a3b67 0x2204c1fe596df080a6f7dfa8082e27b2c203970cfa084eafd760430a1f23d8216f935ce4285868804244aeaa7e0869f1e22581829f679880aff38804453fe61839a9b0c0f5f39802)) (.nd 0x54bf49de1 (.lf 0x5343ba61f 0x1019a7e62082d30bb0109067b29930206d29f641090b3d840af8eb86e283facb3e082a22f2228daea306e26ab61018e983890806df7ad74403a3de7ad04441b2e9a6b021bcdadd96) (.lf 0x54bf49de1 0x40dabe83e181afed010c5d25b38060342ce58f62207c1aa08140b5ef5f8e068ba8b8643d827e810c1aefea790a0febb78045739efb011d9c65be8201a27e6c102ff9da0296daed12))) (.nd 0x5adac4a81 (.nd 0x57ffffff5 (.lf 0x55a29ba75 0xe0b5f7fd8c16fff4281afffea285af7f61d820b9ffed82065b7abb61090ee9acfe8282cfebaed880659eae2e38282ffb7d960b3a73f8c06ceeaf8e3329a4904076be8cee1095a5c69e8a) (.lf 0x57ffffff5 0x6a3bf867b8c06adad80a0bfe76082de8872101cfddfca81543bfecb2d040a4e79c6a1090efaf29081afca9f8c0a2f8a4f383cc060e2b37c6c081e2ad249080e9ee0c24101c639bba14)) (.nd 0x5d237e21b (.lf 0x5adac4a81 0x102799f2102ce98f41849e780212a92bf6e182a70a31d021249ffe041b5e698013c2961f880bad32d8a7e810b16aae5ba6084a39b6d9820b9bbdd025a688a06beb980c) (.lf 0x5d237e21b 0x27b1b76d040e58f7d842e8e2f98a1b0ce7c058300653f0f016c183fb8a072affd84641bba8b610d0fafb628a9b7b18130eb4e2008187c9b9966187cf4e84122fe2884343ba3910)))) (.nd 0x692274d21 (.nd 0x66307ffff (.nd 0x646e6273d (.lf 0x62de3f9c3 0x21fe8b4f02243860cb00603c1bbaaa5c81142c688aee942d4e6da70386c65a6c04d0e1b6bb9013eaa386c101d2d8011c4ce2aec088bb19f42948a1a3604927d83f80c2b297880c323c71e82) (.lf 0x646e6273d 0x5838fe481bbf80c0b5b32c0a4ffd7230afb4f8c072ee088a077e60c82126929d3c483ab0b2080e3ad8b6d88071c35bb62090a8bb2c240472aeee280c137876f042c1cbc9e298c)) (.nd 0x672ff2b2d (.lf 0x66307ffff 0x28f9a6e020b6ae2e8e0fabf2e84341827ff7f9413daf080434cefe29afaecf20a0061133d7aa183e698c0ab8679a6216c28b94366c6ad863648020b1a3cdec30dcebb88819) (.lf 0x672ff2b2d 0x2165ee4906129e65e060bfeaf9be0838ea9fcc8a664feae0c075a6e201eb2eb6f018205c1d20d0e67fb0c16087eb041cafe5d263039b0b603019e8ffe8080b88628ac301f6fb66a0c))) (.nd 0x6c8a644ab (.nd 0x6aa4027fb (.lf 0x692274d21 0x83fbf828182f6fd72b01442bebd36314e66a88720afe0819b996dc0a074dac04d3b9a65b082c79288b00450eeab19be502a3bb7644d1298ece8a066869e7210b0638a7f6a40b1b2935d0c) (.lf 0x6aa4027fb 0x83f35b76982276b2cc010c3ef5a78082932f3e101e3186a0430fdca7e088157be9a6e163bde70f8e0a792ba3c19b92dda2104ea4c6820f962103cf9ee1f060a2f624110a38a686a20b)) (.nd 0x6fa3b537d (.lf 0x6c8a644ab 0x1007297f93204f1eaa62960303c72fa8310a22c060ac8feabe281c2fef0d8e1bc92c183f78fa2a0436286bf842c18319bff0c06fbadda610b075fe687e40f1a0db58907f6969d842c18bbda0f82) (.lf 0x6fa3b537d 0xa0643eb5a3c181efe9e0602b789bab0a470b22a81342aadd7dc040749a7e867b1b6218fefc860105ab5938181b29ab7a0a07ebb8b029110f69e6e0812ddb8b7a097ca0de68043c1b61b65c6610b))))))
private noncomputable def ct16 : List ℕ := [0x17eb7125961b5cabf1aeec2c708cbe311b1aaf,0xfa39437b330ef9310b7eb3,0x6aed8c5be0a43f7b07aa23,0x4ae912db2b0e6bf912ad292ebfaac45e73063bf5,0x162b390fd8d9cbb,0x3ab51bbfc6cfb3aab44a7bf489b884aa25,0x1b3f41e21b5efbfedfe33,0xfa9c19ed9449e7,0x3a2f0e3cfd06cb79,0x7eb1077c7d162f2f0e7877,0xe4f4cffd,0x466ebd1eddc4d30c41fb8bc1a3e92d,0x4862a45824cccbff4b9ecbda36fcbce9e1,0x1b3a43c671a3f41f37fd89bf078d27,0x1e52f6842a66ab9,0x6ee7d07d8653aeaa3,0x3be78cbc21,0x12c8fb371c41c28d4af7d,0x16e392ab82f,0xaed211729a713ba4383fbbb0e9f478b5,0x63de717af45aeb120b372faead0a6867,0,0xafd2b33de4ef3f0e2ec2ae5843f350bcaaf07cc7b068c33,0x1e0da1264aa1261a79,0x4ecbe3378843a31c44de3b4fda5,0x15973237f6cac4c3d,0x229d4bcb5d4cc69261fb9,0x3acc5cb3542cb7f0e0e7d6a9db3,0x4c3f,0x2a4a2707ce254b2f47ec4fb5a44db59d0f6ca4db21,0x1beda795fca73a9d25167fe1]
private def ok16 : PLift ((checkTree gt16 ct16).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt17 : ChunkTree := (.nd 0xa68814a89 (.nd 0x8aa8727ff (.nd 0x7f90fd749 (.nd 0x7bda31421 (.lf 0x79bfc1387 0x284badb33c0416eab5a0e07ea7eeea2848bf8042f9f35a8c16ed74ee4102b6cbf3d161f0aa440d6e6fb8583f3bafe30b829928381fbbf04275820281bfc823a121e4c92) (.nd 0x7e4f8fdff (.lf 0x7bda31421 0x806cfe2936055460e3e9a20608191308043c3f27f880f7a202069a08041f68a48960f9f7ba1417cfb6204dbe189faaa84068c30d8e0b7a7be043f6a23882171eb0a08) (.lf 0x7e4f8fdff 0xa060b62387fbd9880b9dffc086b7cbe284fecb0a06597d976201aa487aa020fff7e8813c2cf4c3028586ab840629f9b7810d2209b18080fbaef9ae281cfdcfa2818fece2894))) (.nd 0x84f39d861 (.nd 0x81cfffee9 (.lf 0x7f90fd749 0x401f7ef6010b12c97e188a22cfa220547ee4a123ee9f7808122b6eafe081f6282ec820f4b821f2822a841fdc64082ca6d7398a133970cee583e2080c0aad62ab809ffe7f2040d) (.lf 0x81cfffee9 0x83d2dfaa414d6e9104c1f37e68189922ae42304c8a798042c5a71f79e024fcf7dc8c2ad8bc8812c3da7af68820fdf2faac084a67f2390207ca3a183869ba4f0a0b28f0a7c0496e59a1988)) (.nd 0x873fbc3e3 (.lf 0x84f39d861 0x183eefa2204d13cbad93404f06f8f7fec510be5a2e0550bfce5df411b1a9cb849adfd8812499efe920fad6ca018306c29aeb66588d35a3a0591f1eedae008a9adce2484ca6f020f7da2049) (.lf 0x873fbc3e3 0x141bed319940648b3830204a22c26386b34d2c106fe7afed940f2b65c041c4db7a32201a33dfbd842c6daca74e080abdefa620848628f7b8e061efe18496c9222818b6a22481e7d9e0f08)))) (.nd 0x97bfb3fa1 (.nd 0x92e2da17f (.nd 0x8ef94bff3 (.lf 0x8aa8727ff 0x401aaceeff841f38f0a901329aaf88133964b82230eb3c2c704da1c20413ff8d0c064fe2be8085fe1d6dc061f4decdfe206ca4904139c70b8206ddaec06231875d201072f444f) (.lf 0x8ef94bff3 0x612e8f38840be96dc840b8be8d340431edd62d0207bdafb66282824d75c860a2bf4c6c084d6c8a5f103a7d60e84241af2aec303de4f69f84231ae5cbe084c20e2bc046ad9f210b173938c02)) (.nd 0x95e558ead (.lf 0x92e2da17f 0x1142a38ce1c8a3a58a8101da8f28f811c2972f7a14d433a6b888070fe3f6c107a78ebc202f39cb3e080bdfb1db0385d73ef5c080eac3ceb6047573afba06427df89040778a9d64202b3ff8e) (.lf 0x95e558ead 0x2670a68a012c6e75a382849a9eb38041b99b8e0a325cf7a902fdce1f8467ece2282a28c28281836bea9902c4eeebe6082a69ce09106c1ab0d681108ecfe604f1268ab8fc504f64ab208d))) (.nd 0x9f1dffbe1 (.nd 0x9c6febd59 (.lf 0x97bfb3fa1 0x1147e7af7db841c2b7586028beb5bfcc0c0699e090213dae5a3c202da29fc062817135e61b8e32bce280891b5fb879a8e0f282004b1658a8b080a4ef5a042bcc7a0513fca62d02068d3ac2a40f) (.lf 0x9c6febd59 0x43329b21904228a73a7a504829938195aa5a84542b7fff40a18a00656209b0d825b3aeb80a2a8ea89061fca32a30284b24fee386af0e30181d28aa49010c5c678f4104ea1d2220a939d68047)) (.nd 0xa18a4dcdf (.lf 0x9f1dffbe1 0x105972f2a10297bef3f040acb699ba202bffb046ffffdb083beeb080426196de04244f68ff22a14c2fe086ea08436fa6e047ecb8477cda240d06bea0cb0306d64efa11567f83e50b) (.lf 0xa18a4dcdf 0x101fb8dfdf0812ac74fe409bab3c7a308929a2198c0b887d8ea302b2af8816987e808426f7fa841c5a3f96a082829ff0a041c4ae2aaee820eac7bba0101de79e3a0a1b4a3aa6410726cc3cd08))))) (.nd 0xd07bd89cf (.nd 0xc26912101 (.nd 0xb1a6a3ebd (.nd 0xaa6f0ac85 (.lf 0xa68814a89 0x855a8c76e0813096fae820acf1ce5c842ca9b496e483a3baf00858aebb6c080b6bfc215f69bb210893cc720819e2cf09840a1ebc8b0082aa5977b042c59b3fe4102d2abf4f8c364dfbd8a) (.lf 0xaa6f0ac85 0x30afb280a2b7b608a20603cba70c860a4febee410d32fc7d9fc083bb28e21070ee8699841a4c7e926604d3ab2be0c13ece3cf2281b278fcb01805ab48200b1742d628221188e9f70310efcfa8049)) (.nd 0xb49e1337f (.lf 0xb1a6a3ebd 0x866ab33f040ed8adda450c80e0b9da8202e36285db9e7a40b3f6a6cc0c0b9faa186b65fbaf84125ae7a6c195d688813c8ffe92018bd66e3c049067972db21869378ead08) (.lf 0xb49e1337f 0x828348bcb34185ffdf140b4d2a203de8c2e482e7cefac8c160a2d80188f17bab7886367933fb6395ffffa0485e2d9fc20af69eac882174a38b20382eacefcf042f1c7a108e7a975a88))) (.nd 0xcc63969c7 (.nd 0xc776722ab (.lf 0xc26912101 0x623d8e2960109236ab0b8e0bee72af440397a82c10b0fecaaa841c4faf9ba309ca486f9820a28abfbe082e74eb68841ccfbceaa49fc262207c28ae884070c2a201f63d2eb8424aab5c2af86) (.lf 0xc776722ab 0x4245a7fcf01077e6aae084922e62190bf7814071c34ae60603a9afb8a650cb2be7fd023b593e98e33fc78211bb0c68085ab48b8d8807bc2eee00450a5a3dba804d27cfe8e8c0abe3ad08)) (.nd 0xce4dfffff (.lf 0xcc63969c7 0x81a7e258041c1e76c6781a275b3e0a05c482bfa0302be5920382e328624818b4be806673febab04635b6088280f13fae6932284ef4f8406bcbde1c07e9a8eb6303baff6688a3aebb0886) (.lf 0xce4dfffff 0x21c6936e7a1888ede82243d72df8b8c277ffdf8c5a8bade0626ab68a063abf8433cf2af0a0abc25e66083de4d27b06075c38d7a203c659bfa042cdae7f86268a2ba0622ab2cb90820061)))) (.nd 0xf37b82741 (.nd 0xd7f4ba3af (.nd 0xd44a35dab (.lf 0xd07bd89cf 0x20e9b35c6e286c74ea5c8677ab72e81349c36cfc084dfdb35c021bbc6dd6a083e35936203cbdb71d0a0bedbb8024c6a7bb2419aa2fef8101c3792d90e4bccf3d02461a045a4e3ca86) (.lf 0xd44a35dab 0x182fb2e68202838bf2a104c2862df1e061b483dd880fac2be080e4b7dc3a1191b7fbfe82077bb0d702345468bfa3ee06638e7398e371de4e8667ac79f0a1628f6e781868bda61a8e16bf65f8e)) (.nd 0xdcc12b7d5 (.lf 0xd7f4ba3af 0x205866cfba84360863c0280f4ec9e82078b386a205af4fe3d8237f935e842c1dfec71b8816fde9eea1130a5b2fe382149eed7e18dc64da418cfe58e88104f0b041d4e6ff700430a4b64d0c) (.lf 0xdcc12b7d5 0x84974af5884123c37b1054bea7f0e6e8b62e120e793da3840b526f28afe1818fdda1b26202f2a9fc8a610392beef91a0bfe65efe10787e38a8b1efd808065aebeee10ce30cba208a2dea440b))) (.nd 0xfc450cd99 (.nd 0xf5d06145f (.lf 0xf37b82741 0x10c5daeee6f8c0f0eba82411050b1b0a66904137e39a1c0b19a0b0412def88ba2818b6205ff88601092678a18025b8f74e920fffa28100f0e28103c28920282f2c9ab802) (.lf 0xf5d06145f 0x47facbecf204557af2e1029a28318062289ea2204ddc77d0a3be97b8823fc920187ff5efe292a22e081b4ae288465fd7bc022259a6e38206aa3f688845f8a338103419f7cee802)) (.nd 0xffff60001 (.lf 0xfc450cd99 0x180f4bff8101b3ffeba8081d6fca4881820a2406d073fbfa841adf6cb8433fa68081affa6c101aae92990a0fad75f6c221541ef19efd121b0f6d8066239618843c7d36d319920ac93c926202ebef2c886) (.lf 0xffff60001 0x4b7bbd7880c12a8fe508ea3826e12134e3ad60202fb9d2818c96a9b6202a37f6da912d0cf69fe081e70928d840f7fe1b3a203ae7970c02068e359ec68b9abe2a1199b3bee683ffff88813))))))
private noncomputable def ct17 : List ℕ := [0xf4ec3ffebc39730b18f7,0xed36bc78f3,0x2adbf33aa843975134dc3eff178d25,0x7bb4ec48febc58a5,0x471e438ed5b29a3168be52fb9ad,0x3cb72e7fc1ae38419308c3dbb0a1c2113dbc3d3b3fd92f,0x69a6b0f586ba49baf,0x3975ec1a7edc58b9,0,0xebe43de68cda7b,0x2bacbf1a3dd08ed064d6d0e6c3b,0x69251a0dbd322d714bebaf3f7a711e0d6b,0x4f3d133be1,0x135fc4bb1139eb3,0,0x12ef2d178eff,0x4d79fc5ae50af9a9,0x75cfb373f31,0xf0f4da3d,0x123b7b,0x15ae3325b67,0x19f9ec2cffbcbbfee49abfdc5fff8c6cfb,0xfd7d37eeb717cebd,0x13bbbf135,0x26d8a506b96b06bdf5,0x4b6707ee37077a63,0x1a39d6a2347bf4ec35325e42fbd3e6fd2da3,0x4df6944927172aab,0x4cee8cedfd,0x1a684dc6eec48f3066caf170c2f,0x129b49c27cc4da167df5a823]
private def ok17 : PLift ((checkTree gt17 ct17).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt18 : ChunkTree := (.nd 0x173cdd4afd (.nd 0x1366da42c7 (.nd 0x1177272ee9 (.nd 0x10bdf755a9 (.lf 0x1047c54a81 0x881717befdcfc286d30ba999223086e102f38ebee941bacfbd92478be8043162af8f0247aab0f8c2b38f9cf840d428f6d80c5efeebc86127d23a7404927dbecb30306ab2ae2b8c2a0eaaca2047) (.nd 0x10d3e3ffbd (.lf 0x10bdf755a9 0x202e27d7b80626dd7180416592b910820063068cadf2e082a2186ce0114df3cf043f8caed0607afa9a74117e6487458d93d884349f79aba28d9eee908a0061567fada1433eafa10b0a2f90) (.lf 0x10d3e3ffbd 0x45461b7d8ec48193fb3bf080bccb0e2010b13abbed040edde4b020ad8b0a62399ea4bba7018e2ce482c0492fee62b3604537cb20087f2ca22103974bfe0550ee8eea81249c73d3390e60c))) (.nd 0x1297cada5d (.nd 0x121a725fd5 (.lf 0x1177272ee9 0x23a7d77fe008ca6bcbf8060abde880e122df0f7a091bfbb3dc04477c2608b2fef30183d31d7208a9a7ff0091cf1a76f0214bf7ada9a0182064d928a0253d9b230bffffbc08b8b5f86) (.lf 0x121a725fd5 0x64f88b7c081a7ba686020cd668ee8813c4f759b6f8436fae6e121a49edcf8204932a3388217ece1d8114fc820ea86ddea30496cdb78040e1c7c20df2eba4f023b18025a9dafa84)) (.nd 0x12de59f4a3 (.lf 0x1297cada5d 0x813bd2618ed39f04263c69a8612dbb3b840e4aee93228592bb20187cb7fe41019b4b7af06634c2e8041c4daa9011568eaa104c8a289a8802348c64d3bb0c131e2dcb0105e3a9bef08) (.lf 0x12de59f4a3 0x189db0fbe80a0abcfe189a689a2201ea9cebe0c065eb892e184e24d014c7d6cda60430f39358f8081979e0e07bfa7fa6188fbbf32b0606897fa76108c2092008fee980a277afbf84)))) (.nd 0x1530c5c5ff (.nd 0x1451106cf7 (.nd 0x13e19ff7a1 (.lf 0x1366da42c7 0x30b876938a0253d8aa88e17b87fa300452a4f67ea618fc6cbfa20eca088c0e7b6bf28512decd811c3fb196fc86537e2fb040b0ebb9be08d9bfa35e080f8c6fa24215bf8ee0113ba6884) (.lf 0x13e19ff7a1 0x63fdf65f66113eeeef7e8212ee7e9e404f1ff8018208b00714ac820283ffffbe185b748380839a2f39881889eb59e61078a48f8b08065b33888060a33b2218296dfb7f821a2b39e0673de39e90)) (.nd 0x14ce39ab61 (.lf 0x1451106cf7 0xe071f39b7808dfa5bfe10192c8083ffbfc8240a03c5c34821a862ba8f9d0e060c349ac404869dad801154b6210923feb3b34213f2fefe11e1491a1a25ae4181b67bb69860eaca240d) (.lf 0x14ce39ab61 0x6363da6f04123af8da41829b6c7fd042b59f48a8107075ce3ee808da6cc70088f76aeeb10129ea0ebe103d21875d848200633f4dafd8217d87a8fc104abf8bde842bb93ac810c1dbd972b0212ed6ad84))) (.nd 0x15d3f5108b (.nd 0x1564ec2701 (.lf 0x1530c5c5ff 0x246ea77f8c4fad2a309f27b2008fdff88c06a114ea1ff8181c2bfeba0a060d34d36287ff4f082caff187e087dad8e8b020a3fbba84378ee9e8a0bcdbad2e30392c977a0c) (.lf 0x1564ec2701 0x63f5e3de024a9ca5d6441106a417126e7e938181c6adbc1069efdf1e823369adf2806006a0a06488a080280f3fdbe9d0454ffb188182464ab668a858aeafe77f863fdc25e0206bdf6b20051)) (.nd 0x1680f1dcbf (.lf 0x15d3f5108b 0x43bd92088433aa63e36108ab6bb4a0406baac9922a4de5c8606febd9aa18faa38a2e885a0be8f780870ea8bfef02200612baba0a8816ffb4105b68820215beac258061748b41909f5884) (.lf 0x1680f1dcbf 0x20ac75d22b862eacaae01448ca4f8e56bef3a7a40c9fcdb7d01544e63a3a802522ae205137fea7ce2383b79e26c820b0e29ce8081cfe8e8082df7bf2e04123d22bac04d424f2fe820b7f82))))) (.nd 0x1efef8207f (.nd 0x1a83014029 (.nd 0x19a3ce3441 (.nd 0x18f0570631 (.lf 0x173cdd4afd 0x293ca9a31d828112f7c34c0a1318eaaa20451e2a738861f2cf9d0e0729f8af0104ff6da040d4b9dbf9f81069a987b8841c3eaaeace0891d166c3892a084d7caa5efe110e66ce6105d66e60b9034bbf3ab0047) (.lf 0x18f0570631 0x49065d3dc161218122b8f2ef811c29318640a0541e6ebe4101cbb8b0c820a4a6cd70114822d60c0e0769be20eaf89b8988436cea81223dfb9efa0898ae8a5c8646cb24d6a103b6aa67f0c)) (.nd 0x19fbf2fb81 (.lf 0x19a3ce3441 0x5107eda8a60193baa9a610d8ed9f4107976ff0e884e6a329021e3aedfb4109063ffcbe440b322a2fe0e3b9cb8884369b328860f3db397c0a04449e2a103cd934ef630dc7acabe080e9db4a82) (.lf 0x19fbf2fb81 0x494b6bde2401a279b218dce196a04b17fd3bf81444af1e63c821b283bef2081eab9fb98446fce087210ca22966088c67cfe105c78ce89040a0f79b3e287dfccf8884553c73804541ffffeff84))) (.nd 0x1be048e417 (.nd 0x1af1c7f7a1 (.lf 0x1a83014029 0x10641fbce3018bd3d9e8086c67efdb0633fea2d020e38ea97010fa3d82c0432a9ea3c810caa37eaac8232df2cfb8183f25873902135e6e0620b0c3ba8832ac21dfc082d34c28102bb8e22c02) (.lf 0x1af1c7f7a1 0x12081d568bb2181d35a2ee8806f8a3cf0381eb9ea58020fec3e8a60474f4e2ae6e119aaef2fa8222cf68e7e0432f9bfcd7228486786dc046b8b74a060668ec83c11df70eaa105db9be6e8407fe04)) (.nd 0x1e9267ed79 (.lf 0x1be048e417 0x88ef7966e862b8abba8843a91134af65f0613482d8902a9a70f84341c6eefc8943f6ff5f826ffc7d97c088b68ab6c8e4688faa2019c9fbc840bf835c6bd042458f7ae0cfa494f64dedf82) (.lf 0x1e9267ed79 0x81ff8047a9ee01068b6960111267cb6e822f1a660473bcaf88062249e21070f3fe00453e7e60116a67ae6194fefd7ba81147e648e6c065e9df4cae44b2a8ea7c8616fd79a0a)))) (.nd 0x217ee34043 (.nd 0x2036d54af9 (.nd 0x1fdc2d234b (.lf 0x1efef8207f 0x2072a25b3004d0ab83eb3e10d17d860836110c6def21112e3b6bd060ec8239e422074eee496261fdfc8011d583ea24a141a9862af6219a72be880806af22fbc8901e7bfe18effffe2097ffd804) (.lf 0x1fdc2d234b 0x2072baef7e120801b4affff0434ee2082411d127fbe50fe2080144bffd8060bcca4b20385ca9efa9020a3c38820086a679bb901147f39f047f9c90342ae2ebe08cca492c1019f4d76045)) (.nd 0x20d0fbc50f (.lf 0x2036d54af9 0x188eadc769824a7fbba30181a2fa0433682dba6083be8f3a9841c1f7fff5d045f9d799885399ffc2241316cb71c7e40d92011fa688020e7fb68926a7f77a0e36bcaef862b9db2888) (.lf 0x20d0fbc50f 0x8069fbcdbc060817061c6ef8a77efa6ca8181c20a3ec014c8a3da04225f863f7da24134a1de8d8206cd7efaa208a758826358ecf8a56eeacf68191c76d3980114feb8c3e08bdef9eab02))) (.nd 0x2299ee174b (.nd 0x21cdee80e1 (.lf 0x217ee34043 0x42d2eeea68f02168a3dd2e21c8beff42078a6faea82430b27d823bcdb6d060fbe38103d78cb4d0606fa7c8fe48cca080281357fb7e303d7abf648a96fa018205cbe74c6231da7df02) (.lf 0x21cdee80e1 0x4712798616be2dd7422055cbace33f821e6b39b1246fb35f080efc368a840b062afbb72982074d7886c112926c33992120feee013cfee9d60287baeba7e023f6d3c9861a996bf8c1f6bf990e)) (.nd 0x2437ae6b1f (.lf 0x2299ee174b 0x319ff58e6081cf6860f7a102d22ef38041eae78bf6119d65fe8a860e7f2f82e184fe4f68e8e2e4b6fe083fafe0e810c5fa0888135fe2bf21818eb9afe321138f4fedb084ece7ac8c06ab6ea39e0c) (.lf 0x2437ae6b1f 0xc1339a61928f2bf204313998115be76b62f1c07da2bc640451fdbf6cbc04b376820288af1c789863eeea00436a5b2ac010c2aaa882479fb4d2a088b23ffbf051d2d7682e109174b6db06))))))
private noncomputable def ct18 : List ℕ := [0xbc7f4f39c58a4bc1aa1a46865bc8ba1,0x2ebc42c3ea45b3eb41a36aaf5bfac5861,0xa9f38c1a60de3,0x6a23d5e8ed,0x3aa8d43bf3,0x22dbd1a251a297143693112d9d18a3ac3bb3,0x6bcfc1ab09b306ed7f,0x1fa3d0a0c69,0x12894d8e30e5ec1923b45effc4bae14aec7d,0xe8bcadeb,0x59b4c45f79,0x29b7952e7b231c44ee72b8f3b,0x2b69bc1cbedc6be0850faf0e0e31,0x179b3d,0xfaec7f31,0x234f41af2e4c969060c35,0x74aeac5797f476bc3b3dcc1837e47b35d4496f,0x1aa943fb9,0xcb3f2f6ea506dfb32289b9,0x1f9c37233e371a686f,0x8978ac1b22c4393eec682e9cdfbf,0xb6d314309c3def,0x48f9130a7d,0x32a941c27bc4b78e48ba1225aa9,0x6ab107db7712cec39e5,0x172bdfc25d49d7da44eed2f6923,0x1d8ef9c1fead43fb1,0x7f258caa31,0x196adc38bf26c8a923512486b1e7bfd074d730b792b,0x370945a2b,0x8fa9e4192bec7e2d]
private def ok18 : PLift ((checkTree gt18 ct18).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt19 : ChunkTree := (.nd 0x3f7ff417ff (.nd 0x2d03e8b36d (.nd 0x2892ccf199 (.nd 0x25ef68e31b (.lf 0x24ced7296d 0xa561d2dcf03038f6835d841c4ff8f218025eeffaa84236f77aa8302ba5d39d944ecca2a81144c76875a02069a103cbafda7e906736fec80606fb3c87a90a067d28bec0432f28248ac199830f21d06) (.nd 0x277efae8a1 (.lf 0x25ef68e31b 0x87be1be0d010d0e62d7008a823ffe98c227beaf8145cba4c8277db2fd22107c32d27b902cfff9f8206afefab409ea27ba4c020a2d668e0d0a1b29e0aea047138a7c582d6e86cd0214582d972b8a) (.lf 0x277efae8a1 0x101fb18fee0453e9e980806bc74e2818a8389045368e79863f4cfbeaa3849659bbf080bffff9e810eebdcfa40f3a2efca62283eae87c04526587abe02818608f7bf030eea080c3fbaf8c0c))) (.nd 0x2a9ff4a51f (.nd 0x29bb476fbf (.lf 0x2892ccf199 0x284e69a23c0a223875c74114fff9b2186dfaa779841c4ba786290436aa3cef6103faafacd867feea7ff206081d56dd64a042acf32cba302d65e25b10223aa5dba20fa6a93ab860fe921f2440b5b2b77930109) (.lf 0x29bb476fbf 0x109ea5bee10f8f9c7bb0c3388aada40859a8101aa7c38049060da3df618cd6eff0e81255ab4dbfd880eaf3e088d3aebbb0437bbfb96c0829eddff804168926878091dacf71f0e56082e882)) (.nd 0x2afbfc0281 (.lf 0x2a9ff4a51f 0x102c6b20d71b8a136baab7a183debb20e122b79ea87e043166a69ba404f06a401b259b25148f9bae082f68d02562d20045278937d862b5a06062b2c9120fad20083ff087780e) (.lf 0x2afbfc0281 0x84608e0c0c0b69fbee811bcabe7b9025b1eb5d0233feb0b76182e35972203cffa62d02175beea60184875cae934282e3e882063870835d0237cd62f7e099d68ffbb922f1e258918210657bbbe8a16)))) (.nd 0x35d9243bfb (.nd 0x329c6af001 (.nd 0x310f89d66f (.lf 0x2d03e8b36d 0x888a8cb2e6818afffff7f08070921b0206c869de2195f26f2209fef4e04077d64c60b06574c21a0c2f48020aceefae0e82811566b33d824e3c39d0125adeba7cf842ffd3182c08ddeecb9f8a) (.lf 0x310f89d66f 0x2818fbfb8e34301ae69fab02130ce89760818a3aa3fe0081cb5bb9e02073e63a08068abcf619820a593697a1818f4c6e9821749a5eb210906caf4caa202e31cb6d0e5fad33886064e71a26e863748beeb840f)) (.nd 0x339114d603 (.lf 0x329c6af001 0x21ffa2e8e01134ea82031fffcd8a3b9fbb882c131f1aa59602949388fbd821f79f69ae38fffdba1f920acf3e103dfffe21948b5bfe287ca8afef040688238fab041fba2a8bc205da4c73f06) (.lf 0x339114d603 0x10e9bfe260495f4b29e2011ddf8d75c8a5f2e66dfa381860ab9bfe190db88b0e810ce964b28c810c1aeacf8b7a0a04c8fabd67f0e067924c2a187d68aec094e7b8ba902326aecfb0081a3ed69ab8181861930c0a))) (.nd 0x3cdff495ff (.nd 0x372a35e221 (.lf 0x35d9243bfb 0x6531f31bf8101e35db81819ee9e4d0114186fa75fbe294863eebf8114eb2bceda824e9ab9f7e0457bed66876084aece21b0267ca2208b82fdfe21baa997840f1e19ab8a618397cb38b881668eaaba049) (.lf 0x372a35e221 0x60423ef380406be3eb27a0a065c2b97e383bf093ae8134cb78d318810cce6adbc18187edbc10b1b183cab09841e3d0442ad39efc209e2bc2eea8204828b76f30082cedd689880b0f35d022f2ba7f84)) (.nd 0x3df8f7f183 (.lf 0x3cdff495ff 0xc06e9f9da628fcb98a4b02777d258060a2b67c2411de3cbe008186ecfa96210ae6c93aa824b7c7587020386fe2089e076ef3f0a3b8eeae843f0e2810bbe0e298828133f69e02204c792980e) (.lf 0x3df8f7f183 0x30183fd788841fc802061da5ee1a02773fb3a60603ff5939f7841512480e5a3efc188a208012dda28862087ffd88842ff7e08fc67f78081caed65b86333fe080407bff4e06))))) (.nd 0x52fae52107 (.nd 0x46cc4eca05 (.nd 0x427618c4e3 (.nd 0x3ffde80041 (.lf 0x3f7ff417ff 0x161fff3c2088218088170a7e7a40d27882620e930960485b38a678026f3dabe6210883b9e2501876fec19e87da621868fe9e4313ca8e79f84167cb1c0422aa2193e797e7c88e) (.lf 0x3ffde80041 0x101b2f8e0afc384bee97a9847b2a7cc2648183f932e28081b30b6ba6c10bfe1873d0c7aedb9fa4181b629318e018a9fee3580207cfe4a66193ceff69f018217c1827efe868483f9206ce6fde410492ab61f0e)) (.nd 0x439da301ff (.lf 0x427618c4e3 0x67f6a28e04073f38b3c8023f8866d2c089a6cbafd9227987f90606defec84060ca8bb8e825b6a32f7c1819ba8ffa822a5b7abac08296c111078eefb842fcaa808182b8f7e906fec3ff82) (.lf 0x439da301ff 0x81eefbfdca0045128e288a8191a6dc842428f2bbbe7c0908fadb6185cfce7410762cff1f021b4bf58f218fc30c60203bbc8b2c860e8eb4ffbc041ffde6c12070d32e7e10eaed96f8847f2af1890))) (.nd 0x4bfd9fe001 (.nd 0x491dc11dd9 (.lf 0x46cc4eca05 0x406a963ce61029efdfbaae08cef5d6cf86065aec83c1073fa9f0b6818196392e8020a1bee92eb8e065ca9de69023418f89fbc044a2c6aca808293be23f7608ec31d722019319fde0c3fcd8617eb6ff84) (.lf 0x491dc11dd9 0x8127bf7c3a083965f25d945f6aad9e204706a829d27a06061cb7fa180407efe686cb860afa7fb6c101b6e831de411e8fde62e020659e3cb8292c7fe38a020a6aa2e84061afcea0118de2ca288242087bbee109)) (.nd 0x4f83fecb39 (.lf 0x4bfd9fe001 0x140aeff3e04070f6497e2868fe106aade32f82076ea9f7288876e8200493bf8b1f720431238300918acf67e86070a2ce329023fed7492818e829db48040addfbce0e811448edee9f7e101dac9ec88c) (.lf 0x4f83fecb39 0x206aaa29f2b0407cfb2cfcc846a4debcaa201aa7bfa0434e8e2e4108bf932d0a16b8e9bec194b62201a3787fd810c6934c7e9b610cf6e87c804525a2f866081abdd2ae7e0453b6f3fba0183ebcbbfa84)))) (.nd 0x63c2f1af81 (.nd 0x56405497b1 (.nd 0x55512d60c3 (.lf 0x52fae52107 0x4946bef8103fb0a81882affc200a04c1a66ae1802236dfacb01070a3c2f820181a7e974a81141b77f70a24082cf0ae1fa240d069aadaeed821def2cc73a06530c33dfe08182286ec7c1097e08e0da8111067e02) (.lf 0x55512d60c3 0xa63bc6adfe207b2abff80856feb4413ff8a220600b6937f8a0bbaf00601e3ee8cae294da5860e841c7ba0d79801141c359a0b2c04d4308fe494eaff88070966d840badb0081aacf68e02)) (.nd 0x5cf36f95e7 (.lf 0x56405497b1 0x2049bebacf6a284874ef3cb8182e22bf3faa48592e86a281e25ffce0114bef6fa6410a77afcd02437e0406eae7cb0a020eaa2a9f6f8253ee2898e065ff7e861abf7dc2de90476f33830382db6e2a047) (.lf 0x5cf36f95e7 0x6422af1a823fa86da7c10f97ba6e08297c8f79840b4ebe8e8e08067f6dbfc80213ca2882018eae4da888e071a7bb60092df0b6dfee2018a9920f063a3c64c841d4bbc87b8060b98e7db0081bfdca9b0a))) (.nd 0x66f92be481 (.nd 0x662cb8f3df (.lf 0x63c2f1af81 0x381efdba20858b5868a86070ae1b24201d79eebbaa181a7ceefcfa20edba9b7884236ce390280f22e8e79ae045078920ef9e841f3da0aba081a2fae0dbc101d32ef7ff20859e38eee022ebcfed20181c28dec804) (.lf 0x662cb8f3df 0x15c2b32c2e101ca2ab7c0c066a2aca391034ff7baaed041e4ef8107073b70e086fd8a2978083974860a0643aabfa841e5d3dc122becbc8010c3ce4801150b76f26119ba78f8287bff862045)) (.nd 0x6942098e09 (.lf 0x66f92be481 0xb0441df8a31884165f7aff0081e62e7ef760490aec639a209286ad67c822a7978d0e06a83a86e094af8832b010c3a30b76202abfebfa041348b29e0a84162cbf9e030fbfd86cc064b8da4990341de4f64892) (.lf 0x6942098e09 0x407daefaf0f06074f768ba09a863be8c843cfc73f6ac0e07ad33fb7b827eee3182604307a860afa208c33873a041ffff4b6c081a6cfe4cf81878f0a26c820aeaa9d3bc821e3db88b618daffaf9b84364f70c6c045))))))
private noncomputable def ct19 : List ℕ := [0x8a63ec1f7ad4dd2b,0x1e7e42ab49d2c79,0x5cf50ecc3106dc73,0x6fd710ebd2d,0x1f38adef3b,0x9ebf3f6a7922db79,0x1b094c9eb8c4f3d238bf3,0x61ff7576ef3,0x59beb41822844bfb,0x268aed7eaf7b33fac39a7a47af1,0x3b2b,0x49fd1239a3,0x16eb4a4caa31b0f7b,0x7b9dc6ceb070fef,0x7a5b6f431af70a7bb5fc4cf93bec57879,0xeecbcb57ce916ea2f0f2ac1933f49ded8d7bb7,0x3cf153997f,0x3a2fc19788b7,0x5a6bdcac23b4acf2cc1dbcc44e2d,0x6d23bcad3d12cc27,0x16dafd07afbf,0,0x12db52bbbd5f6f,0x39b6d43923276eef,0x14bb3170cc7dbd66ffc5ded520f43a6b43ebcbaad,0xbf7ef44927,0x119bb,0x162bad574ec597d,0x15e25,0x5abf6b22d8fb0759292a08cca63fca8bb,0x98eb]
private def ok19 : PLift ((checkTree gt19 ct19).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt20 : ChunkTree := (.nd 0xd764ffe311 (.nd 0x966992b87f (.nd 0x7f74f0111d (.nd 0x79b84adb21 (.lf 0x6cccf2ec81 0x48af76ae1882066de983fa887e7a229f6103c6ab62201a66b20d75d8a32cfe7ea8043438ab7a66381cbb926f6210907bef1a30e02224cad8a80819a7f26ff210d0b1e3aaa8411ab89fae940f6ff2dfa186b69be5a86) (.nd 0x7bfa0fc183 (.lf 0x79b84adb21 0xc0ad9b3f8a07dc20ca0083dbcf20ea6083f61a31d0a0acdf6b61b0227382fd3c19deb28f20819ad92fbee202ab1870f841a8b76f7209bdf4bae4169289a2a889137fffe8c02737dba88407ad31da6049) (.lf 0x7bfa0fc183 0x51d7ecb823e2caef0a22592ffee082fe8f639061aceacde41496ae82e8ea043421921ff04818b79f09023fbf860699f3bfaf0e6a4929b2804f065bfaf328841c3b31db0a06232d6bb26b027a99fc804))) (.nd 0x8810af977b (.nd 0x84ecc65beb (.lf 0x7f74f0111d 0x81abfdf3b020e2aa8d6bd080fae3fbb6a02572fe4bf8284aa3fa08040a2a37fa6e04065966a60d010deffe832d020b7c6fdff801642c27d200a03cfe29e0c7f4bedb8c0a2afbd32d183e60a07dfdee904) (.lf 0x84ecc65beb 0x3818bdcf250ff2cb823f08f2c027f3a62ebe302c2a8e3fb0081de1db9bf2083dbac788817d5aa2872f84072ba6ce4104920e3c8aa083dabef4401ee897af8807fff3f82363e31c020619eb828047)) (.nd 0x8bbfb7a8f1 (.lf 0x8810af977b 0x1444d37beb9860fcdf6ca0092a3ddba902061e25fb6383c779aff7a203963e269020e8cfc88673f9a080a33de69cae085fb986ab027e18b3c06066cf2090f36d84061e6db0a12992bb7c982) (.lf 0x8bbfb7a8f1 0x8196eb26181a279e782c102831d7a96820fe6eae59e6201bbd97faf408cbb5f39f041b8c76b7e90a0e8cee9a6182d63e6e1018b6ae3d2a084aa2ea8ab6081824d63c82262f65d040f4a3a929a880faba1867a82)))) (.nd 0xaffa5ea10b (.nd 0xa08af91119 (.nd 0x9bc5d2cae3 (.lf 0x966992b87f 0x203fe8d7bb72203db2a70ba8109f63fb9e903a787fafe082c77d77c018215dc9a8eaaa041ceefbbe6b820a6b61e2a886274de8cfa181938b32283f7fff89040e5fa6a120729fd9b280a1edf77b2040da23fa088c) (.lf 0x9bc5d2cae3 0x181ef18e79a810bffffe7a0a07ed71eb038283cbb0a38093ef89a5e0616ceb38161a3db7926081a3e967eaa102ff5bf7c2a389efe2109adefbe821a69fae3a084f79ee00859e9ba6ba60450bd8bab3f904)) (.nd 0xa91aa0ff81 (.lf 0xa08af91119 0x20f6e34e35a0407eea08040b2e788bea043c4e30ea9ae8085aa7866ce60470a9f728881a7868ce8081b23962d3c08adfdaa08020b696c80c0f9f7fbb40419c3ea6cf0a84636bb2f6c186a39cb49083218aaf79b82) (.lf 0xa91aa0ff81 0x20187ba2ad2018292bfb6cae1130ffd28c180a6c30833b8253ada393a182b2fb7d9f630183fffa0a45c3ff9d6080e0b6f3586040b36b8f0ea2082cadb64f02273a36afa182e39c27d3a21cffcc3d884070d20a66a82))) (.nd 0xcce08982fb (.nd 0xc3eae05801 (.lf 0xaffa5ea10b 0x48196fa60979f04121debff0188bb5dff8e6204be58a808d9a0f7feac084d2edbe10d066bafca69840a09ecaebf8612b86ed02078af7f783829fcaeea017c5bfbffffb6196b6092a0a03ce932c388042a7f63870d86) (.lf 0xc3eae05801 0x42e1c72b3e40eb3cf883bffff8820e9b268a219ab70dbdf8124782ecfdfe6097a72fb0e0e2b2ce3b7aa042c6c62965c6808af71fbcb88072ffff3a487a78d73e624088b9f66b8a071fefcb8301baeeb980c)) (.nd 0xcfff7e000d (.lf 0xcce08982fb 0x1018fd8e5d38415160b74f26a810c4d22c7ea02062bfcaa5e0a07be7eb6010186baf7a04073bf39020718e8a72301cbfdae21b971c77e040693acc7c384c72a382255c2bf5b25f2c0437faef9f6020ffe6882) (.lf 0xcfff7e000d 0x4d4b18b81069708fffa008ec25d3fd0e0b8825c368040e082fafb902060f36aba049169a31a3ea04075c6b9e2102ba6b21cba305b22de39f419393bdee04d068be19f6d025759f5e24081fa6bfeeb0045073fff984))))) (.nd 0x1681460f821 (.nd 0x10ef766210f (.nd 0xfaae7ca883 (.nd 0xf37ffffe19 (.lf 0xd764ffe311 0x201ff1c6ce011c59e2ee01039eba779a63029f8fea9a21028a68698b2183e28cb0f8e0fabf2ce81028a08b9ca0c0246493cdb1c020fd96bfa9a0412ac2887bb860f7de1bf6e02173f20eed8820e6a62ea9e06531eaae68059) (.lf 0xf37ffffe19 0x4063df9dba8861a3fa0805447c2e871804121bbfafe384fbe8fa1099209b0193c2e839e040ffdfbf7e103cbd8e9aa2107ab6df6c68101d3682ba64202a7bdbaf74185c68bf3f867a0a3c886079a3f9ffa01820065)) (.nd 0x10687de2769 (.lf 0xfaae7ca883 0x40af969d70318ebe9e9af608ccebdf5c900f982082811507fff7d943ffffe38fffc8011c89ffaa2101ef8bf1f8a0b7be2e7f8862efe6e972049061f22f2cc820f8f60962f080a0bf7c2405b362df79a7e88) (.lf 0x10687de2769 0x45f1f66a88078d37934f8a0e5ba08023e0a628842cdf2c8041afd72a7d88e0f0f2a8a480e1a4c3bbfe188febceae102c6baf879c70081ba0ff4bf8083ba2c3790c3aea2cf042a9b71faeb820e1ff3876a84))) (.nd 0x13bffd08001 (.nd 0x12d0830d831 (.lf 0x10ef766210f 0xa05c8f7ba60de20859a8eeeb2211cd799f4fe228493b934e78043625a3be33c043bdde49b9f84237ea9aa39820a6d6ba32f06230ae0fb6f04241be0de0db4205a20086dad9209f0204862de1c021a8fe587ee0154383b9e3e82) (.lf 0x12d0830d831 0x206cae4d2590e133fa7efa10f27efa4f38385ffffffb2a38de60820a7808887ffffe30110d60faeb3e218f25debf0a0b78bbeb7f0616fba196e8010d0fa38eda0813986cf6c087eff82890406992bbfda020a5dee8edc0a)) (.nd 0x14ddd86e8a1 (.lf 0x13bffd08001 0x40e4d2ece8e881ebea9c6c08e92ae60a813c283a9b68b2107a3ecacd102a4f3dea7c843a09ed869f8a16ecb08ee8021e5c22c2808fea8c218020609e7a20204b3dafe8e2101826e368f01091328ecdb5c013c49f18bbefe45b) (.lf 0x14ddd86e8a1 0x81b3dbb48088134bdcf1b38102ab4dacfb4c0416ace4fbc08ad6bf81147968fa240f16ce29decb880f1e6de2e90437bf24cb8a8207fffffed90434ae6f8203059e5df4804076a7f869f90233f38f3e0430acdf793e808)))) (.nd 0x1ffee3808a3 (.nd 0x1a8929abe7d (.nd 0x198aed61b9f (.lf 0x1681460f821 0x186a3bc74d823a3af3eb5a841d6abef208ac10baa2fadcfe1819fe861e2c093862ab180c5a4f7da6608c82fcfab78091966d7bb100b28a48aef821a1f24db8182b3b9bcd2298806da62a70ca629692c8aae8a12697cdf2e82) (.lf 0x198aed61b9f 0x1858f596e8b20a06cd9699fcfaa317e28c79aee40f279eaea68081da6971db6504eaa820108bf5df82868e1b6ac0213ade5db7a02167ea89b288c1a9a34f7a08cd3e86cf8e0e5e67cbc31dffff66188bbac22f94)) (.nd 0x1e3f000c001 (.lf 0x1a8929abe7d 0x68fd25afa107074c238a48b2182dac9f6f040f1f35efaf7a045139a3fdadb841e38a5b6e10983fffaaba107de8c3f920084cafd680828f3ab0bba411937f78ce6287c24d26b7a40b1e5e39dbef08322b2fe7bc042c6a60fb0d88) (.lf 0x1e3f000c001 0x81d20c35c2c04342ec7f867c820bec378a0c811418a9c2baa89142f087c8a0393a389b3f8a162fa2e8206093cf6998663ed269b9e841769aefe6284f7e8ae9e20450699b1c2ff980b8c3c9648021aefe0c2ed04174ea7afdb82))) (.nd 0x257a8bd0adf (.nd 0x2248c196d31 (.lf 0x1ffee3808a3 0x9a9b7e7a9ee604b7fb60e7010cbf2e2bfe270882dd26e7e10fdeed7d87a30ebabcf798452ddb4bfeb061a48f78a690406adfa8f6a3060aaeaca080626687b820892122ffef8e320820220547d2ffe8e0a4effb3986) (.lf 0x2248c196d31 0x4347aefde25f0417383f82df0473a8a8cec085e6082efb8045064b62caefa6209aa6e2ec2608497ea68c7c2028e0d3a9fdc823ead68b32f8256eca8b7dd0c0b6b3efb0c8232a97fdfa284aa683250e9bf871976182fffc6cdb010d)) (.nd 0x28e3428426b (.lf 0x257a8bd0adf 0x8060837f678f240d264f62a3dc106c3831ee7fbe107530bf582890280f22f8a5df7f0c0ffea382089252ca249f1f04066fe4b628020a3eebe25f6c288c6cfa6d340878ee82008ac2de26e22082befee49a01090feee99af8022acd25f36882) (.lf 0x28e3428426b 0x21e2e22a22c880b8bfd8a28043e5c21b62605ab4820043675c38f32090d65d339fc186efac69bf02059b6820117c63c3fe3e48aa7bd22be244d42ebb0ca4a906a29368a18863bd8359361879a68a3b3c04313aa29839e02))))))
private noncomputable def ct20 : List ℕ := [0xaeed0629fd2aaf37,0x29a0cc9b728479f9c4ae31cc3a3f,0x1ad975,0x272ace87ce5897f473bef,0x4ff31f7fb3,0x10823949dbd22fedec635e7e44aef4338e1,0x6aa1fd58ed,0x4ba3467ec7fe7,0x1fec9598e3d42faf4aeb2f0fefe5,0x762b6523784ab36bc6a3fefcf4de3787d0ae8e7f43c75,0x7aa2f,0x69d3ad43a2f0bead78318c29ffced6f297f,0x11efabcab79d52a7d138e42f279ca921,0x8cab0bdbeb,0x7c76b4ea7d3ecc45ff3,0x364ea9,0x1f4d47c6f06593747beed0bde7b,0x2a08c3c7b5bed6b37893347cc61,0x239ea10beb65e42faf1f7975,0x636f47ced,0x4ebd0ec9c293affb,0x3bed25065af0e42d7e9cc969,0x3a29b3,0xa82d,0x2a9843a2126fe48c3b175d753edd73,0x165c4fc7f85ef7dc46dfb,0xe3844eed0628e7,0x3ffb27fbc4aa5,0x2dfd85bae1,0x7ab9ff074ee0a43f6d0bef41db3a31,0x7d74833]
private def ok20 : PLift ((checkTree gt20 ct20).1 = true) := ⟨by decide +kernel⟩
private noncomputable def gt21 : ChunkTree := (.nd 0xfee9e01ef1f (.nd 0x5953cf5584b (.nd 0x3fb1b84713f (.nd 0x33169394ec3 (.lf 0x2afea7fffff 0x6339e7afb640b0bd8adb73e8881506c9edbacc68301dedee3ce1f8115fc77ba08e44058288208f79827269a8860e14062c2fee582461afade68afc084961defb6c316cb7eafab8102ce786393ef903d5d79c2aa62381c3db7fb6818a8afffed8a) (.nd 0x3cdfe07d1c7 (.lf 0x33169394ec3 0x222dff6fe8a3a49182bd25d862bac3cbf2c027eb83dca1a8881b1ebd3df62f08122be6e668020becea96ffaa082b23de8fe810bf2df78db030adf8afe410f6aeb8aa010d8e187bd620436318ebca188a079971c3af0833beef806) (.lf 0x3cdfe07d1c7 0x184cece67f62102fefcf8b238013c7bf7fbe10fff897bf841b0a32960109e229f388a16ab6240ffb9df790213ce7be867f5d7df7d906536ff1c659842a2bb5f6ad8207fdfc87d8065fbb7e8081a09f4ef6e94))) (.nd 0x4c159b721e7 (.nd 0x42a964ced8f (.lf 0x3fb1b84713f 0x181c27da080662fe63a04250afde32d8606f83eeb3f6a081dfb8ee86ce01154c33b3dc2012080184fae1a34d201139a8ea9f3e10fae7fe18901fa961e1613ddfba141fb8fe960290ce7ee787a48cc3fc77f88079bb8c3ca82) (.lf 0x42a964ced8f 0x82ab4c62f66c04242c35dad92ff8607fe219eb978186be2b35c72102860a21f30082ee58e0c37d8412d9e8f78834302d60974a76102862bbd8e6988433c70c60190836bef8840678f6db3db841107b9ebdaca0a331ea08084f4bb4a30c86)) (.nd 0x52a62ac6839 (.lf 0x4c159b721e7 0x30eaf79e1d2044d066a62e6acfe20bceee27ee8101de3c6092df8206a92be67aea1979edca3ce2113d359a6a04668d32e8a43d8a28e3a88274cbff24686d7dfaaf84067a62d31d64589cb1b72ea40819aade3ff01849ece7ac63896) (.lf 0x52a62ac6839 0x29130f0a60d2d98c162f3cf26bb8214fef9ba83829a8a7d2bb7e18ad76d7cf90061b73936681a7efb583d80457d868fa0482f6affe09efac8a69013c18b2e2cdf3d820a0e22ea0aac0431aebeaefdd04060ef7b20a90541fbf96e97e982)))) (.nd 0x8a67fffff99 (.nd 0x6afbe38fe37 (.nd 0x66120b2b5a7 (.lf 0x5953cf5584b 0x2909f5c37c02123f6fbf0a68183828cadd72089b3b8ffc3e04d07cbbfc2d9280431f29a38fe88c6268258b811716bee1d862f19bfb70c704848b0e32ebe9041eef2eb6e09a86587c9840b5feec77a011c3a60181a6a865931d84) (.lf 0x66120b2b5a7 0x888b5bf8384abfefdbe8b864f2ea08060b49f9e769f0101db2cee920288c73a7cf22305bf9d35db21070a1a29b7f9828418c196a8ebb6210d6b6efcb3dd023f2c72fa3c0c327aabdfe0450f58f3d2a09aab1c34c061b5860a7e886)) (.nd 0x7ffbbf808a3 (.lf 0x6afbe38fe37 0x62f7dfdf8a527ff9e843bdf2cc2e107d73cfeea4b113caa7c933f2e090bf8c7c8080afff88200437b09fb8e604d0e9cafc65f740490b4b6eebd8b010ce738f2b3e514da2e21b61d8a0e8f39c20bbc202f2e970da1b885f8cf4c30886) (.lf 0x7ffbbf808a3 0xe072f60c3d90e0e79a89a8cbc0623ffffe201aa8cb0bfe110b65ff49ea202ba2962efaf027f3a6082004322c97af14270db4fe2603d7e86d8fe181fa1d69e3ce04125a2bef3b30105aed8f7d2d8823288f2de9e16061a2ff7af0a))) (.nd 0xc5f13173101 (.nd 0xaa6f74bfdff (.lf 0x8a67fffff99 0x503b2cc75cfff02230975cbe92458c82bbe7efe081febc3cffa4150a2828f7392604307182baa5f200879748a2c042fffecafff3008ffb7e28860081c3a87ff3780e729ea080e0a3b61da1c70107ab39e29a6a102cfcebe20fbba880b38bceb9986) (.lf 0xaa6f74bfdff 0x284a24de9925e840aed68b3fd6010f06b9b5df6d6bb841b1cb3eedc0206b8289e78f80859b620883fdfddaa601827ea080a06edaa87e82029a82ddefa6810ba27fb3bb84828b1b7ff600818b6d66e6a40d16af39b7a40ae78a209fe113)) (.nd 0xd5dafc55583 (.lf 0xc5f13173101 0x2909b0cb783a281befd30ebea880b6e78c7fe20102ba8e76e840fbeb2db39321038709fad23a060bf9b6cfcea8191e63fec80e3ae9b892cd028530b9bf4c2492c08da60ff7c22601cf4a789b60a03cbe70af6b7fc043b0a21b3ce820e69b0834f86) (.lf 0xd5dafc55583 0xa078cabd6092021ca3fd22181ef1bf4960185f32d67d3e086b2b8b3932f8413a8e297c8a60a06d5ea7a77b3a103e798218e8188e21dbce68f180b8d3fb3ef24081bbaee2b3bb32081e6ad70fa1c90129cb9865d6e390b7fde2ee81038abd25ef8f88))))) (.nd 0x51c907ab5d9f (.nd 0x1fe9c79c3081 (.nd 0x15fef53fe103 (.nd 0x122542581349 (.lf 0xfee9e01ef1f 0x120fe0452fca69de48e8197825ff7b30088f68c34b26082ca3bed921982068fa7a65afc191c38dede37a020a99a7eedcf0281ebbc28a28481bffea08047f9ee0085cefcba98a67c82baba1070e3ffd93e3028aceecb6290e) (.lf 0x122542581349 0x83eb39a5c6a206878861d7ac063a2e62afbd7010ac32f62ea8f84221920f20daa209972be3a70e91347ffe084ffefa88778080bfc31e22960097fa19afda48043cbf658f793e10d17bf2b8f89e80430f2d20e2a9fa212d2ca30e20090f7bdb7c39e0e)) (.nd 0x19febae05d83 (.lf 0x15fef53fe103 0xc1a79bfeabae0581fffc2cefe0470ad9fa820107069b67e67a02073bf996411ce6782fbbc683bf09ffff6f0207fe63fffc7e401da5a2fffc101c20e6ff220838aaa23f82061d379b3cf0910441be3d71f69dbe40f430ffe8bb9e41109ffafffe9e82) (.lf 0x19febae05d83 0xa0f9a66c26eba2868e3cafc3c117f3783afe8804425dbfb32f20302eeeaa080a0feda49f0c8606bfaeb6ebb6082bb8a34804173fffd2ce2008de71cbbc60403835ea9c6db2011cf66e39e2c1029e9ee48f490a62ff7bdb2eb408bde7abaabce82))) (.nd 0x3318238df3e9 (.nd 0x277ffa10001f (.lf 0x1fe9c79c3081 0x1a074e24e27b3810d477af5a304028e4afae24a3c04306aff6fbc9b2d90555dfb831d72f942fff7cc68878088aebfeee31a024b4ef2d6eaa0114fba879ef0894077bbfbfe083e71bf893e0a14c1f2e838ae0182fffba08027f0820182cb996897c882) (.lf 0x277ffa10001f 0x81ef0fffce488c379d31e2008c8f5a73decb8e074feaabccabc8c0faebdc7aa65a82174965ff1db80432abd7f867a760a05c1d73de4fffda6082d34c32cfe102d7ebfc98e2aff73c2a93e101ab3cb8838b6608dfe3ff4c30c04732a20ae986c28fee1fe08fef90)) (.nd 0x404bfc621cc9 (.lf 0x3318238df3e9 0x68a86382081017fefebfc087c62ff0e7e408b78f31d329901eac2db2bd2030bb328e0bfc08fde2870a6fc810c283da3efe6c32483e7dfeff90546fb0dbdb38f66191cbda35a75e82071822281aaa822ab7c3e09dc6ddeff3988612082cdfbcf6043) (.lf 0x404bfc621cc9 0x501e26da3b3dbe4090fa9833c70f1c0bfc7cf3c938e025fbeba928ae60430eb96adf6cf7f080b7830ffafaca040b98ba8abafe18dc70e2a9a5f82774f7f8b78a0049465b6efe4baa186eb2c60ee5d88437925b6cc20088ca6e3bf7e081cbeae3ab48a2092c20aa9eb9e0a)))) (.nd 0x2004748ebc5ff (.nd 0xdcfb568f1e09 (.nd 0x7ef9ca4754cd (.lf 0x51c907ab5d9f 0x206bb7ce6dae6a0207683887e8b6a8c470862af8ab240fe2b8318e886a110e2eaac92ae880eccec874fa7904243f76a22b61d201078fdc6fdfdd36085da09bc8920769e7fe5d33f8406ae22c398b48913c2d7fc62d61c3e482dadc7b8afa902e4e75aad9020edbf4c73ea5d08813) (.lf 0x7ef9ca4754cd 0x206bb6ebee7ad24301cfab2ee209fe286a3c8b1826836088b36939bf1eea04d1f3f2feb6c26113de6af7af1bfc610bfdf66f08237b799ecd25a020f5c7bf77aff80e06aab0d2a8861b9e33baeba6e0c138c3bc3f822f88471ffabe9fa9a861eebe096ea77e02c19238f398b9c82)) (.nd 0x14e7d291a7be1 (.lf 0xdcfb568f1e09 0x101b0f208fa82af8423ba70bed87d9060e4e7ae60f6ef0a633b22cf6a25e080a58fea3deb48060eaafeceba22b0a0a29b8da7ca8b902cceab979d67936101ce6cf6f26e8e16bcb3ae28fbf011c686efabdff8b20818beb7fb3d872281cacefde31922294fa4d2c8fdaf4194dbeaa0806) (.lf 0x14e7d291a7be1 0x281f3bbf0a2988e1fffbe283f7eff7e2086205307acbacb3ca8e2028dea092c921c3e102f23866fa7f70102e71d24a6b97031496b8b08feda004547bf31d31cfe90134f9f8ff5b6fc927a7ce2bfce34a0a467bfda61dfc91806ece6b2aae4e0280f065ae78ece7998c1baaa4facba3806))) (.nd 0xcdbff7fe64801 (.nd 0x44a991472b021 (.lf 0x2004748ebc5ff 0xe073c20939bffb200849fffb7c2088206dae4ef0ab1c38184eb0cba8fdfae9841c1825a32fba838206b77d64c7afb040f1268a5f69cedeba081ab083fdb3e66d886ffd2dc69822043325c35c65af098a5e2be1b20d278020a3f2d92aa67a38189aa4b3283fab2105b348e0c39e7204323fe2bfaea6c98c) (.lf 0x44a991472b021 0x210e23875fbcdf398216a965f36a34a2010d828b65837f7798213dc3def5c3ed3c4110b79bb9fe8f3f82063bec921bee8224888b7feca778062fff66bf1a298013c6bbf8a0da68b9d821748ae87ba63a011c2ea0e39ba3fa3b84265926bb39b3f321829bf9f99ecbe41819eddbbaa0da39061a7e21f6cab3bf8107)) (.nd 0x1e6f0c7fc321e7 (.lf 0xcdbff7fe64801 0x453e3fa08288860aeb35fe2961e38e0612ea229e4b639f0102af1ef1ea0ff8d810c4cafe2ffa2866a041b4f778ea8aaa02378c3df3fdb782e1818b1b7597da6e8860e4a7592dfffcf8186c7b8e2ea1f24882130f68e64dee08e82a9628ffc3818f862f68ffd88c17fffdfa7bfffe24128f08a387bb7ff04) (.lf 0x1e6f0c7fc321e7 0x2224f38ff5bb1b778e804366bbe2ba4a36badc820adea7e75929967cae08ef27a2cf71aadb3820afb3e7bb628baaa82888389bb931c35c78084ee8da0e78bf3c22205e77b35de0c36f20303c22caff62efcef60818b3f6392bd7ab28101bf8ae2a2fdaee20181ef0966e22df9cfe08abfeaa3879df8f02))))))
private noncomputable def ct21 : List ℕ := [0x5f2941b70c7d0f2f42f64f25,0x689b9,0x128f6f070b2b1f7dc4d6cd4fbaf,0xa9f7277f6716896db4386ec419b0ecd97da235669418ef8e3,0x6d6b060a6f17bec2c7c8c9aaf7a0c3b,0x366ca1f41abe863,0x2a2de1c46967977,0xf7b498f9171cc3ea7,0x1bdb29,0x767eb107796926df2106a86b,0x7defccc7d72c43db1,0x131ac1bad871171834bc6d2d8257efcb1473b6f,0x792b1a9c49bb93bce25,0x5b4cf946acbb63ac29,0x1965b7953ffb7161eb7364da51bec4197bbdcf7d069e6d060b6f,0x1b59c3ead120c6b632fcdafb1f5844fb3b4aea4bbb,0xae968ac3a7d,0x4e9ca9,0x61eff16bf46d334f2cc3a7ffb3,0x5ac9af1fad352eddee9c4d2f9a30bbc270a1db9,0x3d7722aec1cf48e3,0x274f61666851a35c4a8bbc77,0x5ff487b2bff438bb0eaab7,0x29e3bf357ff2bb4cbbbf2d,0x4adee117e9630e7e61,0x6f78c18ef9fd,0x1be941ab08fb0b0cab06187b0e487fff3,0x63d2d430e72b4cd2386b0b0a7d0f3ac1860bf3ec1efdba3,0xf6c42e32af79dc9a0ff9074b71,0x1b0958cae85686717ac62c69,0x5a2483ef53eb2d4bc771b5f29]
private def ok21 : PLift ((checkTree gt21 ct21).1 = true) := ⟨by decide +kernel⟩

private noncomputable def topTree : ChunkTree := (.nd 0x317f7de1 (.nd 0x114c31f (.nd 0x93367 (.nd 0x14ebd gt0 gt1) (.nd 0x25c417 gt2 (.nd 0x6e1727 gt3 gt4))) (.nd 0x8ffb97b (.nd 0x246f469 gt5 (.nd 0x499fdb3 gt6 gt7)) (.nd 0x100b7b9d gt8 (.nd 0x1b0b350f gt9 gt10)))) (.nd 0x373c450db (.nd 0x95691c79 (.nd 0x54bb4df1 gt11 gt12) (.nd 0x100bfdfdb gt13 (.nd 0x1b98279a1 gt14 gt15))) (.nd 0x24ced7296d (.nd 0x79bfc1387 gt16 (.nd 0x1047c54a81 gt17 gt18)) (.nd 0x6cccf2ec81 gt19 (.nd 0x2afea7fffff gt20 gt21)))))

private noncomputable def pool (w : ℕ) : RowData := topTree.seek w

private theorem pool_valid (w : ℕ) : (pool w).valid := (nd_valid (nd_valid (nd_valid (nd_valid (checkTree_sound gt0 ct0 ok0.down) (checkTree_sound gt1 ct1 ok1.down)) (nd_valid (checkTree_sound gt2 ct2 ok2.down) (nd_valid (checkTree_sound gt3 ct3 ok3.down) (checkTree_sound gt4 ct4 ok4.down)))) (nd_valid (nd_valid (checkTree_sound gt5 ct5 ok5.down) (nd_valid (checkTree_sound gt6 ct6 ok6.down) (checkTree_sound gt7 ct7 ok7.down))) (nd_valid (checkTree_sound gt8 ct8 ok8.down) (nd_valid (checkTree_sound gt9 ct9 ok9.down) (checkTree_sound gt10 ct10 ok10.down))))) (nd_valid (nd_valid (nd_valid (checkTree_sound gt11 ct11 ok11.down) (checkTree_sound gt12 ct12 ok12.down)) (nd_valid (checkTree_sound gt13 ct13 ok13.down) (nd_valid (checkTree_sound gt14 ct14 ok14.down) (checkTree_sound gt15 ct15 ok15.down)))) (nd_valid (nd_valid (checkTree_sound gt16 ct16 ok16.down) (nd_valid (checkTree_sound gt17 ct17 ok17.down) (checkTree_sound gt18 ct18 ok18.down))) (nd_valid (checkTree_sound gt19 ct19 ok19.down) (nd_valid (checkTree_sound gt20 ct20 ok20.down) (checkTree_sound gt21 ct21 ok21.down)))))) w

private theorem root_implies_leaf (dead : Dead 5 15 [5,11,13,17]) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H2 := by
  intro P primes included ha below near
  obtain ⟨a,ledger⟩ := ha
  let Q := P \ fixed
  obtain ⟨div,strict,close⟩ := cancel_fixed P included a ledger below near
  have absent : ∀ q ∈ fixed, q ∉ Q := fun q hq h => (Finset.mem_sdiff.mp h).2 hq
  have ps : ∀ q ∈ Q, q.Prime ∧ 3 < q := fun q hq => primes q (Finset.mem_sdiff.mp hq).1
  apply dead Q
  refine ⟨ps, ?_, by decide, ?_, absent, ?_, ⟨a,div⟩, strict, ?_⟩
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · intro q h
    apply absent q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · intro q hq
    obtain ⟨hp,gt⟩ := ps q hq
    have ne : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  · change 2^64*36465*(∏ q ∈ Q,q) ≤ (2^64+1)*32768*∏ q ∈ Q,(q+1)
    change 2^256*36465*(∏ q ∈ Q,q) ≤ (2^256+1)*32768*∏ q ∈ Q,(q+1) at close
    change 32768*(∏ q ∈ Q,(q+1)) < 36465*∏ q ∈ Q,q at strict
    omega

private structure Seal where
  N : ℕ
  t : ℕ
  O : List ℕ
  dead : Dead N t O

private def cached (cs : List Seal) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)

private theorem cached_sound (cs : List Seal) (N t : ℕ) (O : List ℕ) :
    cached cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨c, _, h⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn, ht⟩, ho⟩ := h
  simpa only [← hn, ← ht, ← ho] using c.dead

private def mk (N t : ℕ) (O : List ℕ) (cs : List Seal)
    (yes : ordered pool (cached cs) 42 N t O = true := by decide +kernel) : Seal :=
  ⟨N, t, O, ordered_sound pool pool_valid (cached cs) (cached_sound cs) 42 N t O yes⟩

private def s0 := mk 1015424 107 [1015423,34303,5023,103,127,5503,8191,524287] []
private def s1 := mk 63464 75 [63463,5023,103,67,127,5503,8191] []
private def s2 := mk 5504 58 [5503,3967,127,67,103,5023] [s0,s1]
private def s3 := mk 13184 71 [13183,5503,157,31,127,2143,8191] []
private def s4 := mk 7874 52 [7873,2143,103,157,5503] []
private def s5 := mk 131072 83 [131071,3967,157,43,2143,8191,52321] []
private def s6 := mk 638048 106 [638047,131071,2143,43,103,3967,16381,524287] []
private def s7 := mk 524288 101 [524287,16381,3967,157,103,43,127,2143,131071] [s6]
private def s8 := mk 126944 70 [126943,2143,127,43,103,157,16381] []
private def s9 := mk 26162 65 [26161,3967,157,43,2143,8191] [s5]
private def s10 := mk 131072 75 [131071,3967,157,103,127,2143,5503] []
private def s11 := mk 8192 64 [8191,2143,127,43,103,157,3967] [s7,s8,s9]
private def s12 := mk 5024 49 [5023,103,31,43,127,2143] []
private def s13 := mk 3968 51 [3967,157,103,43,127,2143] [s10,s11]
private def s14 := mk 2144 44 [2143,127,43,31,103,157] [s3,s4,s12,s13]
private def s15 := mk 101504 76 [101503,16381,5503,127,541,40063] []
private def s16 := mk 40064 69 [40063,541,127,61,13,5503,16381] [s15]
private def s17 := mk 15494 62 [15493,5503,313,13,541,8191] []
private def s18 := mk 112502 67 [112501,8191,127,43,313,31231] []
private def s19 := mk 20984 60 [20983,4327,313,13,127,8191] []
private def s20 := mk 8192 57 [8191,127,61,13,43,313,4327] [s18,s19]
private def s21 := mk 4431872 100 [4431871,524287,2503,13,61,131071,699007] []
private def s22 := mk 1048574 81 [1048573,131071,541,127,61,13,43,2503] []
private def s23 := mk 699008 87 [699007,131071,541,61,13,2503,524287] [s21]
private def s24 := mk 524288 80 [524287,2503,43,13,61,127,541,131071] [s22,s23]
private def s25 := mk 131072 61 [131071,541,127,61,13,43,2503] [s24]
private def s26 := mk 5504 48 [5503,313,13,61,127,541] [s16,s17]
private def s27 := mk 3302 42 [3301,313,43,61,541] []
private def s28 := mk 318008 86 [318007,131071,43,13,271,15583,262111] []
private def s29 := mk 131072 78 [131071,8191,313,43,13,127,271,15583] [s28]
private def s30 := mk 15584 61 [15583,271,127,13,43,313,8191] [s29]
private def s31 := mk 34688 63 [34687,487,127,13,43,313,8191] []
private def s32 := mk 488 43 [487,271,127,13,43,313] [s30,s31]
private def s33 := mk 262112 82 [262111,4327,43,61,823,5023,131071] []
private def s34 := mk 5024 47 [5023,823,61,43,4327] [s33]
private def s35 := mk 488 38 [487,157,43,103,271] []
private def s36 := mk 314 36 [313,43,61,103,271] []
private def s37 := mk 524288 120 [524287,131071,16381,5503,823,127,79,34687,249727] []
private def s38 := mk 1397762 116 [1397761,131071,15607,823,79,8191,34687,524287] []
private def s39 := mk 524288 115 [524287,34687,8191,79,127,823,5503,15607,131071] [s38]
private def s40 := mk 131072 96 [131071,15607,5503,823,127,79,8191,34687] [s39]
private def s41 := mk 10112 76 [10111,5503,823,127,271,1951,8191] []
private def s42 := mk 4194272 97 [4194271,1951,103,43,127,631,34687,524287] []
private def s43 := mk 34688 56 [34687,631,127,43,103,1951] [s42]
private def s44 := mk 15494 63 [15493,8191,43,79,541,13183] []
private def s45 := mk 16382 63 [16381,61,43,79,127,541,13183] []
private def s46 := mk 262112 92 [262111,69247,10111,43,61,26161,131071] []
private def s47 := mk 131072 81 [131071,8191,61,43,541,10111,52321] []
private def s48 := mk 52322 64 [52321,10111,541,43,61,8191] [s47]
private def s49 := mk 31232 71 [31231,8191,103,43,127,541,10111] []
private def s50 := mk 16382 63 [16381,103,61,43,127,541,10111] []
private def s51 := mk 26162 63 [26161,8191,61,43,541,10111] [s46,s48]
private def s52 := mk 16274 56 [16273,541,127,43,61,8191] []
private def s53 := mk 16382 56 [16381,541,127,79,43,61,103] []
private def s54 := mk 10112 62 [10111,541,127,43,61,103,8191] [s49,s50,s51]
private def s55 := mk 210944 84 [210943,8191,541,127,61,6793,131071] []
private def s56 := mk 131072 73 [131071,6793,103,61,127,541,8191] [s55]
private def s57 := mk 5504 49 [5503,103,61,79,127,541] []
private def s58 := mk 8192 55 [8191,103,61,43,79,127,541] [s44,s45,s52,s53,s54]
private def s59 := mk 6794 43 [6793,103,61,127,541] [s56]
private def s60 := mk 824 44 [823,127,79,43,61,271] [s37,s40,s41]
private def s61 := mk 542 42 [541,127,79,43,61,103] [s57,s58,s59]
private def s62 := mk 128 37 [127,79,43,17,61,103] [s43,s60,s61]
private def s63 := mk 128 34 [127,61,17,13,43,79] [s20,s25,s26,s27,s32]
private def s64 := mk 34304 76 [34303,5503,127,103,487,2557,8191] []
private def s65 := mk 16777184 116 [16777183,40903,127,67,43,103,487,524221,4194271] []
private def s66 := mk 4194272 111 [4194271,524221,487,103,43,67,127,40903,524287] [s65]
private def s67 := mk 524288 105 [524287,131071,487,103,43,67,127,40903,262111] []
private def s68 := mk 210944 92 [210943,40903,127,67,43,487,8191,131071] []
private def s69 := mk 262112 86 [262111,40903,127,67,43,103,487,131071] [s66,s67]
private def s70 := mk 261032 84 [261031,40903,127,43,103,8191,131071] []
private def s71 := mk 131072 81 [131071,8191,487,103,43,67,127,40903] [s68,s69,s70]
private def s72 := mk 1048574 107 [1048573,131071,8191,487,103,43,127,5113,34303] []
private def s73 := mk 1048448 113 [1048447,131071,487,103,43,127,5113,34303,524287] []
private def s74 := mk 131072 87 [131071,8191,487,103,43,127,5113,34303] [s72,s73]
private def s75 := mk 262112 75 [262111,487,103,43,127,5113,34303] []
private def s76 := mk 34304 70 [34303,5113,127,43,103,487,8191] [s74,s75]
private def s77 := mk 65258 62 [65257,5113,127,43,103,8191] []
private def s78 := mk 8192 61 [8191,487,103,43,67,127,5113] [s71,s76,s77]
private def s79 := mk 5504 54 [5503,127,67,103,487,2557] [s64]
private def s80 := mk 8192 64 [8191,1279,127,43,103,487,2143] []
private def s81 := mk 2558 47 [2557,487,103,43,67,127] [s78,s79]
private def s82 := mk 524288 114 [524287,131071,16381,13183,859,127,15583,274423] []
private def s83 := mk 68072 64 [68071,8191,103,6871,15583] []
private def s84 := mk 15584 61 [15583,6871,103,67,127,8191] [s83]
private def s85 := mk 26162 57 [26161,6871,487,67,8191] []
private def s86 := mk 16382 57 [16381,6871,487,103,67,127] []
private def s87 := mk 6872 43 [6871,487,103,67,127] [s84,s85,s86]
private def s88 := mk 131072 83 [131071,19477,8191,43,127,823,34303] []
private def s89 := mk 38954 58 [38953,823,127,67,43,8191] []
private def s90 := mk 19478 57 [19477,8191,43,67,127,823] [s88,s89]
private def s91 := mk 15584 59 [15583,823,127,67,43,5,8191] []
private def s92 := mk 1685504 110 [1685503,1048573,131071,487,5,67,8191,1397761] []
private def s93 := mk 1685504 116 [1685503,1048447,131071,487,5,67,524287,1397761] []
private def s94 := mk 2096894 123 [2096893,131071,5503,487,67,127,823,524287,1310719] []
private def s95 := mk 532610822 112 [532610821,5503,487,5,67,823,1048573,4194271] []
private def s96 := mk 2096894 106 [2096893,131071,5503,487,5,67,127,823,1048573] [s95]
private def s97 := mk 1048574 105 [1048573,823,127,67,5,487,5503,131071,1048447] [s96]
private def s98 := mk 1397762 105 [1397761,524287,823,67,5,487,131071,1048447] [s93]
private def s99 := mk 1048448 104 [1048447,131071,5503,487,5,67,127,823,524287] [s94,s97,s98]
private def s100 := mk 524288 97 [524287,8191,823,127,67,5,487,5503,131071] [s92,s99]
private def s101 := mk 441128 81 [441127,8191,127,5,487,5503,131071] []
private def s102 := mk 262112 83 [262111,823,127,67,5,487,5503,131071] []
private def s103 := mk 261032 64 [261031,5503,5,127,823,8191] []
private def s104 := mk 262112 66 [262111,5503,487,5,67,127,823] []
private def s105 := mk 131072 78 [131071,5503,487,5,67,127,823,8191] [s100,s101,s102]
private def s106 := mk 8192 61 [8191,823,127,67,5,487,5503] [s103,s104,s105]
private def s107 := mk 8192 54 [8191,487,5,43,67,127,823] [s90,s91]
private def s108 := mk 860 40 [859,127,67,103,487] [s82,s87]
private def s109 := mk 824 41 [823,127,67,43,5,487] [s106,s107]
private def s110 := mk 824 38 [823,61,5,43,67,127] []
private def s111 := mk 31232 70 [31231,16381,67,43,10111,26407] []
private def s112 := mk 5504 44 [5503,67,61,79,3301] []
private def s113 := mk 8192 50 [8191,67,43,61,79,3301] [s111]
private def s114 := mk 1048448 98 [1048447,131071,43,13,79,2143,15493,524287] []
private def s115 := mk 524288 91 [524287,15493,2143,79,13,43,8191,131071] [s114]
private def s116 := mk 16382 55 [16381,2143,79,61,13,43,127] []
private def s117 := mk 20984 57 [20983,2143,79,13,127,8191] []
private def s118 := mk 5504 48 [5503,127,13,61,79,2143] []
private def s119 := mk 34304 59 [34303,2053,61,43,127,8191] []
private def s120 := mk 131072 74 [131071,8191,67,43,13,1951,80263] []
private def s121 := mk 249728 85 [249727,71551,79,67,127,8191,131071] []
private def s122 := mk 2096894 108 [2096893,524287,131071,43,13,79,68071,249727] []
private def s123 := mk 1294178 101 [1294177,249727,68071,13,43,131071,524287] []
private def s124 := mk 249728 81 [249727,68071,79,13,43,8191,131071] [s122,s123]
private def s125 := mk 131072 74 [131071,8191,43,13,79,1951,68071] [s124]
private def s126 := mk 71552 61 [71551,1951,79,67,127,8191] [s121]
private def s127 := mk 88322 55 [88321,1951,67,127,8191] []
private def s128 := mk 34304 63 [34303,1951,79,13,43,127,8191] []
private def s129 := mk 8192 54 [8191,127,67,43,13,79,1951] [s120,s125,s126,s127,s128]
private def s130 := mk 1664 43 [1663,79,61,43,67,127] []
private def s131 := mk 5504 43 [5503,79,61,13,67,127] []
private def s132 := mk 2144 41 [2143,79,61,13,43,127] [s115,s116,s117,s118]
private def s133 := mk 2054 37 [2053,61,43,67,127] [s119]
private def s134 := mk 1952 41 [1951,79,13,43,67,127] [s129]
private def s135 := mk 158 30 [157,67,43,13,61] []
private def s136 := mk 80 29 [79,61,13,43,67] [s112,s113,s130,s131,s132,s133,s134,s135]
private def s137 := mk 80 27 [79,43,13,17,61] [s34,s35,s36,s62,s63]
private def s138 := mk 62 23 [61,17,13,5,43] [s80,s81,s108,s109,s110,s136,s137]
private def s139 := mk 62 21 [61,5,11,13,17] []
private def s140 := mk 68 21 [67,19,13,43] []
private def s141 := mk 210944 68 [210943,8191,73,11,541,131071] []
private def s142 := mk 104 22 [103,11,17,73] [s141]
private def s143 := mk 74 19 [73,17,13,11] [s142]
private def s144 := mk 4832 48 [4831,823,11,541,3967] []
private def s145 := mk 4194272 118 [4194271,1213,271,11,52321,253951,524221,1048573] []
private def s146 := mk 253952 93 [253951,131071,1213,8191,52321,190783] []
private def s147 := mk 253952 87 [253951,52321,8191,11,271,1213,131071] [s145]
private def s148 := mk 1048448 106 [1048447,131071,26161,1213,11,31,34687,524287] []
private def s149 := mk 131072 80 [131071,26161,1213,11,31,8191,34687] [s148]
private def s150 := mk 52322 57 [52321,8191,31,11,271,1213] [s146,s147]
private def s151 := mk 8126432 111 [8126431,308101,131071,11,103,271,16381,524287] []
private def s152 := mk 308102 87 [308101,131071,11,103,271,16381,253951] [s151]
private def s153 := mk 210944 84 [210943,16381,1213,271,11,31,127,131071] []
private def s154 := mk 253952 86 [253951,16381,1213,271,103,11,127,131071] [s152]
private def s155 := mk 190784 79 [190783,16381,1213,103,31,127,131071] []
private def s156 := mk 131072 73 [131071,127,31,11,103,271,1213,16381] [s153,s154,s155]
private def s157 := mk 13184 62 [13183,1213,271,11,31,127,8191] []
private def s158 := mk 26162 56 [26161,1213,271,11,31,8191] [s149,s150]
private def s159 := mk 16382 56 [16381,1213,271,103,11,31,127] [s156]
private def s160 := mk 992 46 [991,271,103,11,127,607] []
private def s161 := mk 210944 93 [210943,63463,4327,127,11,19,16381,131071] []
private def s162 := mk 63464 65 [63463,4327,127,11,19,103,16381] [s161]
private def s163 := mk 657704 112 [657703,262111,13183,7933,11,127,131071,524287] []
private def s164 := mk 1048574 111 [1048573,524221,131071,4327,127,11,19,7933,13183] []
private def s165 := mk 524288 110 [524287,13183,7933,19,11,127,4327,131071,524221] [s164]
private def s166 := mk 349052 92 [349051,131071,4327,127,19,13183,262111] []
private def s167 := mk 524288 109 [524287,131071,4327,127,11,19,7933,13183,262111] [s163]
private def s168 := mk 190388 87 [190387,13183,7933,19,127,8191,131071] []
private def s169 := mk 262112 90 [262111,13183,7933,19,11,127,4327,131071] [s165,s166,s167]
private def s170 := mk 131072 85 [131071,8191,4327,127,11,19,7933,13183] [s168,s169]
private def s171 := mk 26162 62 [26161,7933,19,11,4327,8191] []
private def s172 := mk 69248 69 [69247,7933,3343,103,127,8191] []
private def s173 := mk 3968 44 [3967,103,19,11,127,541] [s162,s170,s171]
private def s174 := mk 542 37 [541,127,31,11,19,103] [s172,s173]
private def s175 := mk 272 36 [271,103,19,11,31,127] [s157,s158,s159,s160,s174]
private def s176 := mk 128 32 [127,31,11,17,19,103] [s175]
private def s177 := mk 73064 54 [73063,8191,31,67,4831] []
private def s178 := mk 9134 51 [9133,4831,67,31,8191] [s177]
private def s179 := mk 4832 41 [4831,571,67,3967] []
private def s180 := mk 4568 32 [4567,151,31,67] [s178]
private def s181 := mk 572 29 [571,67,31,151] [s179,s180]
private def s182 := mk 1048448 108 [1048447,131071,26407,2143,19,11,126943,524287] []
private def s183 := mk 1048574 102 [1048573,131071,26407,2143,19,11,8191,126943] []
private def s184 := mk 26408 60 [26407,3967,2143,19,11,8191] [s182,s183]
private def s185 := mk 524288 91 [524287,127,11,19,1663,7933,16381,274423] []
private def s186 := mk 33548288 104 [33548287,131071,1663,19,11,127,34303,1015423] []
private def s187 := mk 34851848 96 [34851847,131071,16381,1663,19,11,1015423] []
private def s188 := mk 1015424 93 [1015423,34303,127,11,19,1663,16381,131071] [s186,s187]
private def s189 := mk 131072 86 [131071,16381,7933,1663,19,11,127,34303] [s188]
private def s190 := mk 34304 69 [34303,127,11,19,1663,7933,16381] [s185,s189]
private def s191 := mk 524288 93 [524287,253951,2143,127,11,19,1663,262111] []
private def s192 := mk 507902 70 [507901,8191,1663,19,11,127,2143] []
private def s193 := mk 1508672 86 [1508671,131071,127,31,19,1663,1048447] []
private def s194 := mk 12069368 101 [12069367,524287,8191,1663,19,31,127,131071] []
private def s195 := mk 1689608 95 [1689607,131071,2143,31,11,19,8191,524287] []
private def s196 := mk 1508672 98 [1508671,131071,127,31,19,1663,8191,524287] [s194]
private def s197 := mk 1170752 98 [1170751,131071,2143,127,31,19,8191,524287] []
private def s198 := mk 3405824 103 [3405823,131071,2143,127,31,11,19,8191,524287] []
private def s199 := mk 524288 92 [524287,8191,1663,19,11,31,127,2143,131071] [s195,s196,s197,s198]
private def s200 := mk 253952 69 [253951,2143,127,11,19,1663,8191] [s191,s192]
private def s201 := mk 131072 73 [131071,2143,127,31,11,19,1663,8191] [s193,s199]
private def s202 := mk 2144 43 [2143,127,31,11,19,1663] [s200,s201]
private def s203 := mk 37658 59 [37657,8191,127,11,13,34303] []
private def s204 := mk 13697024 99 [13697023,2029567,16381,67,13,127,4194271] []
private def s205 := mk 4194272 83 [4194271,127,11,13,19,67,16381,2029567] [s204]
private def s206 := mk 1649024 74 [1649023,16381,67,19,11,127,131071] []
private def s207 := mk 131072 67 [131071,127,11,13,19,67,991,16381] [s205,s206]
private def s208 := mk 16382 50 [16381,991,67,19,13,11,127] [s207]
private def s209 := mk 8192 49 [8191,127,11,13,19,67,991] [s203,s208]
private def s210 := mk 1664 38 [1663,67,19,11,31,127] [s190,s202]
private def s211 := mk 2144 36 [2143,19,13,11,31,127] [s184]
private def s212 := mk 128 31 [127,31,11,13,19,67] [s209,s210,s211]
private def s213 := mk 4568 37 [4567,61,271,607] []
private def s214 := mk 4194272 99 [4194271,8191,11,13,61,4327,155383,1048573] []
private def s215 := mk 4194272 105 [4194271,524287,11,13,61,4327,155383,1048447] []
private def s216 := mk 1048448 100 [1048447,155383,4327,61,13,11,131071,524287] [s215]
private def s217 := mk 524288 93 [524287,131071,8191,11,13,61,4327,155383] [s214,s216]
private def s218 := mk 131072 71 [131071,8191,11,13,61,4327,19423] [s217]
private def s219 := mk 31981568 86 [31981567,16381,4327,13,11,607,131071] []
private def s220 := mk 33548288 78 [33548287,4327,61,13,11,607,131071] []
private def s221 := mk 16382 50 [16381,4327,61,13,11,607] [s219,s220]
private def s222 := mk 4328 36 [4327,61,13,11,607] [s218,s221]
private def s223 := mk 608 33 [607,11,13,61,541] [s222]
private def s224 := mk 262112 82 [262111,34687,487,13,11,19423,131071] []
private def s225 := mk 34688 60 [34687,8191,487,13,11,19423] [s224]
private def s226 := mk 19424 53 [19423,271,11,13,487,8191] [s225]
private def s227 := mk 15584 53 [15583,607,271,11,13,8191] []
private def s228 := mk 8192 48 [8191,487,13,11,271,607] [s226,s227]
private def s229 := mk 15608 58 [15607,8191,11,4831,14143] []
private def s230 := mk 4832 36 [4831,11,13,17,1951] [s229]
private def s231 := mk 152 26 [151,11,13,17,61] [s230]
private def s232 := mk 272 27 [271,11,13,19,61] [s213,s223,s228]
private def s233 := mk 1664 31 [1663,31,17,19,43] []
private def s234 := mk 44 24 [43,19,17,13,31] [s233]
private def s235 := mk 104 25 [103,19,17,11,31] [s144,s176]
private def s236 := mk 68 24 [67,19,13,11,31] [s181,s212]
private def s237 := mk 38 18 [37,11,13,17] [s143]
private def s238 := mk 20 17 [19,17,13,11] [s140,s231,s232,s234,s235,s236,s237]
private def s239 := mk 5 15 [5,11,13,17] [s2,s14,s138,s139,s238]

private theorem no_solution : Dead 5 15 [5,11,13,17] := s239.dead

end SixFactorGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H2 :=
  SixFactorGap.root_implies_leaf SixFactorGap.no_solution
