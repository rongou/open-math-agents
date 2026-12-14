import OMAStatements.S_oeis_a254337

/-!
# A uniform sieve for Hasler's no-prime-consecutive-sum sequence

At each stage, a factorial construction supplies eligible extensions in every
prescribed congruence class. Greedy minimization therefore defines exactly one
sequence. The remaining analysis allows any finite number of odd exceptions.

If every entry from position L onward is even, each missing even number greater
than two must face a prime obstruction starting at one of the first L positions.
In an interval of length B, a fixed starting position can obstruct at most
(B/q+1) times the totient of q candidates when the obstruction is tested late
enough. Euler's divergence theorem for the sum of reciprocal primes gives
moduli with arbitrarily small totient-to-modulus ratio. Missing even values
therefore have upper Banach density zero, uniformly over translated intervals.

The same sieve counts unused even candidates below the current entry. Together
with lower peaks from injectivity, this proves that the upper limit of a(n)/n
is exactly two whenever only finitely many odd terms occur. If 1 is the only
odd term, a permanently missing even m forces every sufficiently late prefix
sum plus m to be prime. The parity and exceptional-shift questions remain open.

Proof: @jh005479-sudo. Sequence and conjecture: M. F. Hasler. Registry statement:
@Dugongue. Earlier desk analysis by @perturbedmuffin identified the single
odd-suffix obstruction when 1 is the only odd entry. Hasler predicted the full
asymptotic slope two; the proof here gives the upper limit under eventual parity.
-/

namespace ParallelA254337

open OMA.S_oeis_a254337 Filter
open scoped BigOperators Classical

theorem hasler_sieve_facts :
    let misses := fun (a : ℕ → ℕ) (A B : ℕ) => (Finset.Ico A (A+B)).filter (fun m : ℕ => 2 < m ∧ Even m ∧ m ∉ Set.range a)
    (∃! a : ℕ → ℕ,IsLexEarliest a) ∧
    (∀ (a : ℕ → ℕ) (n d r B : ℕ), 0 < d → ∃ m > B, m ≡ r [MOD d] ∧
        (∀ k < n,a k ≠ m) ∧ ∀ i ≤ n, ¬((∑ k ∈ Finset.Ico i n,a k)+m).Prime) ∧
    (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ A B q : ℕ, 0 < q → (misses a A B).card ≤ L*((B/q+1)*q.totient)) ∧
    (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ B ≥ N, ∀ A : ℕ, ((misses a A B).card:ℝ) < ε*B) ∧
    (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (a n:ℝ) ≤ (2+ε)*n) ∧
    (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ N : ℕ, ∃ n ≥ N, 2*n ≤ a n+2*L+2) ∧
    (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → limsup (fun n : ℕ => (a n:ℝ)/n) atTop = 2) ∧
    (∀ a : ℕ → ℕ, IsLexEarliest a → (∀ k ≥ 2,Even (a k)) → ∀ m : ℕ,
        (2 < m ∧ Even m ∧ m ∉ Set.range a) → ∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime) ∧
    ((type_of% @OMA.S_oeis_a254337.main) ↔ (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ k ≥ 2, Even (a k)) ∧ (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 2 < m → Even m →
        (∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime) → m ∈ Set.range a)) := by
  intro misses
  classical
  let segment (a : ℕ → ℕ) (i n : ℕ) : ℕ := ∑ k ∈ Finset.Ico i n, a k

  let missing (a : ℕ → ℕ) (m : ℕ) : Prop := 2 < m ∧ Even m ∧ m ∉ Set.range a

  let holes (a : ℕ → ℕ) (A B : ℕ) : Finset ℕ := by
    classical exact (Finset.Ico A (A+B)).filter (missing a)

  have large {a : ℕ → ℕ} (inj : Function.Injective a) (x : ℕ) : ∃ K, ∀ n ≥ K, x < a n := by
    classical
    have f : {k : ℕ | a k ≤ x}.Finite := (Set.finite_Iic x).preimage inj.injOn
    let z := f.toFinset.sup id
    refine ⟨z+1,fun n hn => ?_⟩
    by_contra! e
    have le : n ≤ z := Finset.le_sup (f:=id) (f.mem_toFinset.mpr e)
    omega

  have origin {a : ℕ → ℕ} (h : IsLexEarliest a) : a 0=0 ∧ a 1=1 := by
    have zero : a 0=0 := by
      by_contra! e
      rcases h.2 0 0 (by omega) with ⟨i,hi,_⟩|⟨i,hi,z⟩
      · omega
      · obtain rfl : i=0 := by omega
        exact Nat.not_prime_zero (by simpa using z)
    refine ⟨zero,?_⟩
    have pos : 0 < a 1 := by
      by_contra! e
      have eq : a 1=a 0 := by omega
      have bad := h.1.1 eq
      omega
    by_contra! e
    rcases h.2 1 1 (by omega) with ⟨i,hi,eq⟩|⟨i,hi,z⟩
    · obtain rfl : i=0 := by omega
      omega
    · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> exact Nat.not_prime_one (by simpa [zero] using z)

  have no_prime_entry {a : ℕ → ℕ} (h : IsLexEarliest a) (n : ℕ) : ¬ (a n).Prime := by
    simpa using h.1.2 n n le_rfl

  have late_witness {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k))
      {m n : ℕ} (miss : missing a m) (bound : m < a n) :
      ∃ i < L, i ≤ n ∧ (segment a i n+m).Prime := by
    rcases h.2 n m bound with ⟨j,_,eq⟩|⟨i,hi,prime⟩
    · exact False.elim (miss.2.2 ⟨j,eq⟩)
    · refine ⟨i,?_,hi,prime⟩
      by_contra! z
      have ev : Even (segment a i n) := Finset.even_sum a (fun k hk => tail k (z.trans (Finset.mem_Ico.mp hk).1))
      have eq := prime.even_iff.mp (ev.add miss.2.1)
      have big := miss.1
      change segment a i n + m = 2 at eq
      omega

  have in_units {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L, Even (a k))
      (A B q : ℕ) (hq : 0 < q) :
      ∃ n,∀ m ∈ holes a A B,∃ i < L, q.Coprime (segment a i n+m) := by
    classical
    obtain ⟨J,hJ⟩ := large h.1.1 q
    let t := max L J
    obtain ⟨K,hK⟩ := large h.1.1 (A+B)
    let n := max (t+1) K
    refine ⟨n,?_⟩
    intro m hm
    obtain ⟨range,miss⟩ := Finset.mem_filter.mp hm
    have upper := (Finset.mem_Ico.mp range).2
    obtain ⟨i,hi,_,prime⟩ := late_witness h tail miss (upper.trans (hK n (le_max_right _ _)))
    have incl : t ∈ Finset.Ico i n := Finset.mem_Ico.mpr ⟨hi.le.trans (le_max_left _ _),by dsimp [n];omega⟩
    have lower : a t ≤ segment a i n := Finset.single_le_sum (f:=a) (fun k _ => Nat.zero_le _) incl
    have past := hJ t (le_max_right _ _)
    refine ⟨i,hi,(prime.coprime_iff_not_dvd.mpr (fun d => ?_)).symm⟩
    have z := Nat.le_of_dvd hq d
    omega

  have shifted_unit_bound (A B s q : ℕ) (hq : 0 < q) :
      ((Finset.Ico A (A+B)).filter (fun m => q.Coprime (s+m))).card ≤ (B/q+1)*q.totient := by
    let f := fun m : ℕ => ((m-A)/q,(s+m)%q)
    let U := (Finset.range q).filter (fun z => q.Coprime z)
    have e : U.card = q.totient := (Nat.totient_eq_card_coprime q).symm
    have c := @Finset.card_le_card_of_injOn ℕ (ℕ×ℕ) ((Finset.Ico A (A+B)).filter (fun m => q.Coprime (s+m)))
        ((Finset.range (B/q+1)) ×ˢ U) f
    rw [Finset.card_product,Finset.card_range,e] at c
    apply c
    · intro m hm
      obtain ⟨inc,cop⟩ := Finset.mem_filter.mp hm
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp inc
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : m-A≤B))
      · change Nat.gcd q ((s+m)%q)=1
        rw [Nat.gcd_comm,← Nat.gcd_rec]
        exact cop
    · intro x hx y hy eq
      have dx : A ≤ x := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
      have dy : A ≤ y := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
      have div : (x-A)/q=(y-A)/q := congrArg Prod.fst eq
      have mod : s+x ≡ s+y [MOD q] := congrArg Prod.snd eq
      have rem : x-A ≡ y-A [MOD q] := by
        apply Nat.ModEq.add_left_cancel' A
        simpa only [Nat.add_sub_of_le dx,Nat.add_sub_of_le dy] using mod.add_left_cancel' s
      have xx := Nat.mod_add_div (x-A) q
      have yy := Nat.mod_add_div (y-A) q
      change (x-A)%q = (y-A)%q at rem
      rw [div,rem] at xx
      omega

  have sieve {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k))
      (A B q : ℕ) (hq : 0 < q) :
      (holes a A B).card ≤ L*((B/q+1)*q.totient) := by
    classical
    obtain ⟨n,hn⟩ := in_units h tail A B q hq
    let U := fun i => (Finset.Ico A (A+B)).filter (fun m => q.Coprime (segment a i n +m))
    have subset : holes a A B ⊆ (Finset.range L).biUnion U := by
      intro m hm
      obtain ⟨i,hi,cop⟩ := hn m hm
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,cop⟩⟩
    calc
      _ ≤ _ := Finset.card_le_card subset
      _ ≤ ∑ i ∈ Finset.range L,(U i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range L,(B/q+1)*q.totient := Finset.sum_le_sum fun i _ => shifted_unit_bound A B _ q hq
      _ = _ := by simp

  let modulus (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S,(p:ℕ)

  let weight (S : Finset Nat.Primes) : ℝ := ∑ p ∈ S,1/(p:ℝ)

  have mod_pos (S : Finset Nat.Primes) : 0 < modulus S :=
    Finset.prod_pos (fun p _ => p.prop.pos)

  have totient_weight (S : Finset Nat.Primes) :
      ((modulus S).totient:ℝ)*(1+weight S) ≤ modulus S := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [modulus,weight]
    | insert p S new ih =>
      have cop : (p:ℕ).Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
        p.prop.coprime_iff_not_dvd.mpr (fun d => new ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp d)) ▸ hq)))
      have eqM : modulus (insert p S) = (p:ℕ)*modulus S := Finset.prod_insert new
      have eqW : weight (insert p S) = 1/(p:ℝ)+weight S := Finset.sum_insert new
      have W : 0 ≤ weight S := Finset.sum_nonneg (fun r _ => by positivity)
      have pos : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
      have x : 0 ≤ ((modulus S).totient:ℝ) := by positivity
      have tr : ((p:ℝ)-1)*(1+(1/(p:ℝ)+weight S)) ≤ (p:ℝ)*(1+weight S) := by
        field_simp
        nlinarith [mul_nonneg pos.le W]
      rw [eqW,eqM,Nat.totient_mul cop,Nat.totient_prime p.prop,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub p.prop.pos,Nat.cast_one]
      have b := mul_le_mul_of_nonneg_left tr x
      have c := mul_le_mul_of_nonneg_left ih pos.le
      nlinarith [b,c]

  have cheap (e : ℝ) (he : 0 < e) : ∃ q : ℕ,0 < q ∧ (q.totient:ℝ) < e*q := by
    classical
    have big : ∃ S : Finset Nat.Primes, 1/e < weight S := by
      by_contra! bounded
      exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) bounded)
    obtain ⟨S,hs⟩ := big
    let q := modulus S
    have qp := mod_pos S
    have tp : 0 < (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr qp)
    have z := totient_weight S
    have h1 : 1 < e*(1+weight S) := by
      rw [div_lt_iff₀ he] at hs
      nlinarith
    refine ⟨q,qp,?_⟩
    have bound : (q.totient:ℝ)*(1+weight S) ≤ q := z
    nlinarith [mul_lt_mul_of_pos_left h1 tp,mul_le_mul_of_nonneg_left bound he.le]

  have small_sieve_cost (L : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ q : ℕ, 0 < q ∧ ∀ B ≥ q, (↑(L*((B/q+1)*q.totient)):ℝ) < ε*B := by
    obtain ⟨q,hq,small⟩ := cheap (ε/(2*(L+1:ℝ))) (by positivity)
    have small' : (L:ℝ)*q.totient < ε*q/2 := by
      have hs : (q.totient:ℝ)*(2*((L:ℝ)+1)) < ε*q := by
        have e : ε/(2*((L:ℝ)+1))*(q:ℝ) = (ε*q)/(2*((L:ℝ)+1)) := by ring
        rw [e,lt_div_iff₀ (by positivity)] at small
        exact small
      have pos : 0 ≤ (q.totient:ℝ) := by positivity
      linarith
    have qq : 0 < (q:ℝ) := by exact_mod_cast hq
    refine ⟨q,hq,fun B hb => ?_⟩
    push_cast
    have hdiv : (↑(B/q):ℝ)*q ≤ B := by exact_mod_cast Nat.div_mul_le_self B q
    have qB : (q:ℝ) ≤ B := by exact_mod_cast hb
    have non : 0 ≤ (↑(B/q):ℝ) := by positivity
    have z := mul_lt_mul_of_pos_right small' (by linarith : 0 < (↑(B/q):ℝ)+1)
    have t := mul_le_mul_of_nonneg_left (show (↑(B/q):ℝ)*q+q ≤ 2*B by linarith) he.le
    nlinarith [z,t]

  have uniform_sparse {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k)) :
      ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ B ≥ N,∀ A : ℕ,((holes a A B).card : ℝ) < ε*B := by
    intro ε he
    obtain ⟨q,hq,hb⟩ := small_sieve_cost L ε he
    refine ⟨q,fun B le A => ?_⟩
    exact (show ((holes a A B).card:ℝ) ≤ ↑(L*((B/q+1)*q.totient)) by exact_mod_cast sieve h tail A B q hq).trans_lt (hb B le)

  have permanent_prime_shift {a : ℕ → ℕ} (h : IsLexEarliest a) (tail : ∀ k ≥ 2,Even (a k))
      {m : ℕ} (miss : missing a m) : ∃ N,∀ n ≥ N,(segment a 0 n+m).Prime := by
    obtain ⟨K,hK⟩ := large h.1.1 m
    refine ⟨max K 2,fun n hn => ?_⟩
    obtain ⟨i,hi,_,prime⟩ := late_witness h tail miss (hK n (by omega))
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact prime
    · have eq : segment a 0 n = segment a 1 n := by
        unfold segment
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0<n) a,(origin h).1]
        simp
      rwa [eq]

  have criterion : (type_of% @OMA.S_oeis_a254337.main) ↔
      (∀ a,IsLexEarliest a → ∀ k ≥ 2,Even (a k)) ∧
      (∀ a,IsLexEarliest a → ∀ m : ℕ, 2 < m → Even m →
        (∃ N,∀ n ≥ N,(segment a 0 n+m).Prime) → m ∈ Set.range a) := by
    constructor
    · intro main
      constructor
      · intro a h k hk
        have val : a k ∈ Set.range a := ⟨k,rfl⟩
        rw [main a h] at val
        rcases val with pair|⟨_,ev⟩
        · have e : a k=0 ∨ a k=1 := by simpa using pair
          rcases e with e|e
          · have := h.1.1 (e.trans (origin h).1.symm);omega
          · have := h.1.1 (e.trans (origin h).2.symm);omega
        · exact ev
      · exact fun a h m big even _ => (main a h) ▸ Or.inr ⟨big,even⟩
    · rintro ⟨parity,shifts⟩ a h
      ext m
      constructor
      · rintro ⟨k,rfl⟩
        rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with rfl|rfl|late
        · simp [(origin h).1]
        · simp [(origin h).2]
        · have ev := parity a h k late
          have z : a k ≠ 0 := fun eq => (by omega : k ≠ 0) (h.1.1 (eq.trans (origin h).1.symm))
          have o : a k ≠ 1 := fun eq => (by omega : k ≠ 1) (h.1.1 (eq.trans (origin h).2.symm))
          have t : a k ≠ 2 := fun eq => no_prime_entry h k (eq ▸ Nat.prime_two)
          exact Or.inr ⟨by omega,ev⟩
      · rintro (pair|⟨big,ev⟩)
        · have e : m=0 ∨ m=1 := by simpa using pair
          rcases e with rfl|rfl
          · exact ⟨0,(origin h).1⟩
          · exact ⟨1,(origin h).2⟩
        · by_contra absent
          exact absent (shifts a h m big ev (permanent_prime_shift h (parity a h) ⟨big,ev,absent⟩))

  have frontier_count {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k))
      (q : ℕ) (hq : 0 < q) : ∃ N,∀ n ≥ N, a n / 2 ≤ n+2+L*((a n/q+1)*q.totient) := by
    classical
    obtain ⟨K,hK⟩ := large h.1.1 q
    let t := max K L
    refine ⟨t+1,fun n hn => ?_⟩
    let E := (Finset.range (a n / 2)).image (fun x => 2*x)
    let used := (Finset.range n).image a
    let U := fun i => (Finset.Ico 0 (0+a n)).filter (fun m => q.Coprime (segment a i n +m))
    let r := (Finset.range L).biUnion U
    have esize : E.card = a n/2 := by
      dsimp [E]
      rw [Finset.card_image_of_injective _ (by intro x y e;change 2*x=2*y at e;omega),Finset.card_range]
    have inc : E ⊆ (used ∪ {0,2}) ∪ r := by
      intro m hm
      obtain ⟨x,xx,rfl⟩ := Finset.mem_image.mp hm
      have lean := Finset.mem_range.mp xx
      have lt : 2*x < a n := by omega
      by_cases low : x≤1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> simp))
      rcases h.2 n (2*x) lt with ⟨j,hj,eq⟩|⟨i,hi,pr⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,eq⟩))
      · have evm : Even (2*x) := ⟨x,by omega⟩
        have ie : i<L := by
          by_contra! z
          have ev : Even (segment a i n) := Finset.even_sum a (fun k hk => tail k (z.trans (Finset.mem_Ico.mp hk).1))
          have eq := pr.even_iff.mp (ev.add evm)
          change segment a i n + 2*x = 2 at eq
          omega
        have tk : t ∈ Finset.Ico i n := Finset.mem_Ico.mpr ⟨ie.le.trans (le_max_right _ _),by omega⟩
        have ltq : q < segment a i n := (hK t (le_max_left _ _)).trans_le (Finset.single_le_sum (f:=a) (fun k _ => Nat.zero_le _) tk)
        have cop : q.Coprime (segment a i n+2*x) := (pr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd hq d;change segment a i n+2*x ≤ q at this;omega)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr ie,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,cop⟩⟩)
    have rc : r.card ≤ L*((a n/q+1)*q.totient) := by
      calc
        r.card ≤ ∑ i ∈ Finset.range L,(U i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.range L,(a n/q+1)*q.totient := Finset.sum_le_sum fun i _ => shifted_unit_bound 0 (a n) _ q hq
        _ = _ := by simp
    have uc : used.card ≤ n := by dsimp [used];exact Finset.card_image_le.trans_eq (Finset.card_range _)
    have z := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have y := Finset.card_union_le used ({0,2}:Finset ℕ)
    have one : ({0,2}:Finset ℕ).card=2 := by decide
    rw [esize] at z
    omega

  have upper_slope {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k))
      (ε : ℝ) (he : 0 < ε) : ∃ N,∀ n ≥ N,(a n:ℝ) ≤ (2+ε)*n := by
    let δ := ε/(4*(2+ε))
    have dp : 0 < δ := by dsimp [δ];positivity
    have dt : δ*(2+ε) = ε/4 := by dsimp [δ];field_simp
    have half : δ < 1/2 := by
      dsimp [δ]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨q,hq,cheapq⟩ := small_sieve_cost L δ dp
    obtain ⟨K,hK⟩ := frontier_count h tail q hq
    obtain ⟨J,hJ⟩ := large h.1.1 q
    obtain ⟨T,hT⟩ := exists_nat_gt (12/ε)
    refine ⟨max (max K J) T,fun n hn => ?_⟩
    have b : (↑(a n/2):ℝ) ≤ (n:ℝ)+2+↑(L*((a n/q+1)*q.totient)) := by exact_mod_cast hK n (by omega)
    have c := cheapq (a n) (hJ n (by omega)).le
    have r : (a n:ℝ) < 2*(↑(a n/2):ℝ)+2 := by exact_mod_cast (show a n < 2*(a n/2)+2 by omega)
    have nt : (T:ℝ) ≤ n := by exact_mod_cast (show T≤n by omega)
    have enough : 12 < ε*n := by rw [div_lt_iff₀ he] at hT;nlinarith [mul_le_mul_of_nonneg_left nt he.le]
    by_contra! bad
    have lower := mul_lt_mul_of_pos_left bad (by linarith : 0<(1/2:ℝ)-δ)
    nlinarith [lower,congrArg (·*(n:ℝ)) dt]

  have lower_peaks {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k)) (N : ℕ) :
      ∃ n ≥ N,2*n ≤ a n+2*L+2 := by
    classical
    by_contra! bounded
    let M := (Finset.range N).sup a
    let j := N+L+M+3
    have inc {i : ℕ} (hi : i≤j) : a i<2*(j-L) := by
      by_cases z : i<N
      · have f : a i≤M := Finset.le_sup (Finset.mem_range.mpr z)
        dsimp [j];omega
      · have f := bounded i (by omega)
        dsimp [j] at hi ⊢
        omega
    have count : (Finset.Icc L j).card ≤ (Finset.range (j-L)).card := by
      apply Finset.card_le_card_of_injOn (fun k => a k/2)
      · intro k hk
        obtain ⟨_,lt⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by change a k/2 < j-L;have := inc lt;omega)
      · intro i hi k hk eq
        obtain ⟨x,hx⟩ := tail i (Finset.mem_Icc.mp hi).1
        obtain ⟨y,hy⟩ := tail k (Finset.mem_Icc.mp hk).1
        apply h.1.1
        change a i / 2 = a k / 2 at eq
        omega
    rw [Nat.card_Icc,Finset.card_range] at count
    dsimp [j] at count
    omega

  have congruence_extension (a : ℕ → ℕ) (n d r B : ℕ) (hd : 0 < d) :
      ∃ m > B, m ≡ r [MOD d] ∧ (∀ k < n,a k ≠ m) ∧
        ∀ i ≤ n, ¬(segment a i n+m).Prime := by
    let X := ∑ k ∈ Finset.range n,a k
    let c := r+2*d
    let F := (c+X).factorial
    let b := max B ((Finset.range n).sup a)
    let W := (b+1)*d*F
    have cp : 2 ≤ c := by dsimp [c];omega
    have fp : 0 < F := Nat.factorial_pos _
    have wd : b < W := by
      have a1 : 1 ≤ d*F := Nat.mul_pos hd fp
      have cmp := Nat.mul_le_mul_left (b+1) a1
      change b+1 ≤ (b+1)*d*F
      rw [Nat.mul_assoc]
      exact (Nat.le_mul_of_pos_right _ a1)
    refine ⟨W+c,by dsimp [b] at wd;omega,?_,?_,?_⟩
    · change (W+c)%d = r%d
      have div : d ∣ W := dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,zero_add,Nat.mod_mod,show c=r+2*d from rfl,Nat.add_mul_mod_self_right]
    · intro k hk
      have e : a k ≤ b := (Finset.le_sup (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
      omega
    · intro i hi
      have ub : segment a i n ≤ X := by
        have e := Finset.sum_range_add_sum_Ico a hi
        change (∑ k ∈ Finset.Ico i n,a k) ≤ ∑ k ∈ Finset.range n,a k
        omega
      let k := c+segment a i n
      have kp : 2 ≤ k := by dsimp [k];omega
      have kf : k ∣ F := Nat.dvd_factorial (by omega : 0<k) (by dsimp [k];omega)
      have kw : k ∣ W := dvd_mul_of_dvd_right kf _
      have eq : segment a i n+(W+c) = W+k := by dsimp [k];omega
      rw [eq]
      exact Nat.not_prime_of_dvd_of_lt (dvd_add kw (dvd_refl k)) kp (by omega)

  let eligible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
    (∀ i < n,a i ≠ m) ∧ ∀ i ≤ n,¬(segment a i n+m).Prime

  have eligible_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i<n,a i=b i) (m : ℕ) :
      eligible a n m ↔ eligible b n m := by
    have eq (i : ℕ) : segment a i n = segment b i n :=
      Finset.sum_congr rfl (fun k hk => h k (Finset.mem_Ico.mp hk).2)
    unfold eligible
    simp only [eq]
    exact and_congr (forall_congr' (fun i => imp_congr_right (fun hi => by rw [h i hi]))) Iff.rfl

  have append_sum (a : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) :
      segment a i n+a n = ∑ k ∈ Finset.Icc i n,a k := by
    have e : Finset.Icc i n = insert n (Finset.Ico i n) := by ext k;simp;omega
    rw [e,Finset.sum_insert (by simp)]
    exact Nat.add_comm _ _

  have least_iff (a : ℕ → ℕ) : IsLexEarliest a ↔ ∀ n,IsLeast {m | eligible a n m} (a n) := by
    constructor
    · intro h n
      refine ⟨⟨fun i hi eq => hi.ne (h.1.1 eq),fun i hi => ?_⟩,?_⟩
      · rw [append_sum a hi]
        exact h.1.2 i n hi
      · intro m hm
        by_contra! bad
        rcases h.2 n m bad with ⟨i,hi,eq⟩|⟨i,hi,prime⟩
        · exact hm.1 i hi eq
        · exact hm.2 i hi prime
    · intro h
      refine ⟨⟨?_,fun i n hi => ?_⟩,?_⟩
      · intro i j eq
        rcases lt_trichotomy i j with l|l|l
        · exact False.elim ((h j).1.1 i l eq)
        · exact l
        · exact False.elim ((h i).1.1 j l eq.symm)
      · rw [← append_sum a hi]
        exact (h n).1.2 i hi
      · intro n m lt
        by_contra! none
        exact lt.not_ge ((h n).2 (show eligible a n m from ⟨none.1,none.2⟩))

  have wellposed : ∃! a : ℕ → ℕ, IsLexEarliest a := by
    classical
    let tab : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) (fun n f => Function.update f n (sInf {m | eligible f n m}))
    let a := fun n => tab (n+1) n
    have tab_eq {i n : ℕ} (lt : i<n) : tab n i=a i := by
      induction n with
      | zero => omega
      | succ n ih =>
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with e|rfl
        · change Function.update (tab n) n _ i = a i
          rw [Function.update_of_ne e.ne]
          exact ih e
        · rfl
    have least (n : ℕ) : IsLeast {m | eligible a n m} (a n) := by
      have eq : {m | eligible (tab n) n m} = {m | eligible a n m} := Set.ext (eligible_congr (fun i hi => tab_eq hi))
      have step : a n = sInf {m | eligible a n m} := by
        change Function.update (tab n) n _ n = _
        rw [Function.update_self,eq]
      obtain ⟨m,_,_,fresh,safe⟩ := congruence_extension a n 1 0 0 (by decide)
      have non : {m | eligible a n m}.Nonempty := ⟨m,fresh,safe⟩
      rw [step]
      exact ⟨Nat.sInf_mem non,fun _ hm => Nat.sInf_le hm⟩
    refine ⟨a,(least_iff a).mpr least,?_⟩
    intro b hb
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eql : {m | eligible b n m} = {m | eligible a n m} := Set.ext (eligible_congr (fun i hi => ih i hi))
      have minb := (least_iff b).mp hb n
      rw [eql] at minb
      exact minb.unique (least n)

  have slope_limsup {a : ℕ → ℕ} (h : IsLexEarliest a) {L : ℕ} (tail : ∀ k ≥ L,Even (a k)) :
      limsup (fun n : ℕ => (a n:ℝ)/n) atTop = 2 := by
    let f := fun n : ℕ => (a n:ℝ)/n
    have up (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, f n ≤ 2+ε := by
      obtain ⟨K,hK⟩ := upper_slope h tail ε he
      filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (1:ℕ)] with n hn pos
      exact (div_le_iff₀ (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ))).mpr (hK n hn)
    have bounded : atTop.IsBoundedUnder (· ≤ ·) f := ⟨2+1,up 1 (by norm_num)⟩
    have below : atTop.IsCoboundedUnder (· ≤ ·) f := isCoboundedUnder_le_of_le _ (x:=(0:ℝ)) (fun n => by dsimp [f];positivity)
    change limsup f atTop = 2
    refine le_antisymm ?_ ?_
    · by_contra! high
      have bd := limsup_le_of_le below (up ((limsup f atTop-2)/2) (by linarith))
      linarith
    · by_contra! low
      let ε := (2-limsup f atTop)/2
      have he : 0<ε := by dsimp [ε];linarith
      have freq : ∃ᶠ n in atTop, 2-ε ≤ f n := by
        apply frequently_atTop.mpr
        intro N
        obtain ⟨M,hM⟩ := exists_nat_gt ((2*(L:ℝ)+2)/ε)
        obtain ⟨n,hn,peak⟩ := lower_peaks h tail (max N (max M 1))
        have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
        refine ⟨n,by omega,(le_div_iff₀ pos).mpr ?_⟩
        have p : 2*(n:ℝ) ≤ (a n:ℝ)+2*L+2 := by exact_mod_cast peak
        rw [div_lt_iff₀ he] at hM
        have mn : (M:ℝ) ≤ n := by exact_mod_cast (show M≤n by omega)
        nlinarith [mul_le_mul_of_nonneg_left mn he.le]
      have bd := le_limsup_of_frequently_le freq bounded
      dsimp [ε] at bd
      linarith
  exact ⟨wellposed,
    congruence_extension,
    fun _ h _ tail => sieve h tail,
    fun _ h _ tail => uniform_sparse h tail,
    fun _ h _ tail => upper_slope h tail,
    fun _ h _ tail => lower_peaks h tail,
    fun _ h _ tail => slope_limsup h tail,
    fun _ h tail _ hm => permanent_prime_shift h tail hm,
    criterion⟩

theorem unique_greedy_sequence :
    ∃! a : ℕ → ℕ,IsLexEarliest a :=
  hasler_sieve_facts.1

theorem extensions_in_every_residue :
    ∀ (a : ℕ → ℕ) (n d r B : ℕ), 0 < d → ∃ m > B, m ≡ r [MOD d] ∧
        (∀ k < n,a k ≠ m) ∧ ∀ i ≤ n, ¬((∑ k ∈ Finset.Ico i n,a k)+m).Prime :=
  hasler_sieve_facts.2.1

theorem finite_interval_sieve :
    let misses := fun (a : ℕ → ℕ) (A B : ℕ) => (Finset.Ico A (A+B)).filter (fun m : ℕ => 2 < m ∧ Even m ∧ m ∉ Set.range a)
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ A B q : ℕ, 0 < q → (misses a A B).card ≤ L*((B/q+1)*q.totient) :=
  hasler_sieve_facts.2.2.1

theorem uniform_density_zero :
    let misses := fun (a : ℕ → ℕ) (A B : ℕ) => (Finset.Ico A (A+B)).filter (fun m : ℕ => 2 < m ∧ Even m ∧ m ∉ Set.range a)
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ B ≥ N, ∀ A : ℕ, ((misses a A B).card:ℝ) < ε*B :=
  hasler_sieve_facts.2.2.2.1

theorem pointwise_upper_slope :
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (a n:ℝ) ≤ (2+ε)*n :=
  hasler_sieve_facts.2.2.2.2.1

theorem lower_slope_peaks :
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → ∀ N : ℕ, ∃ n ≥ N, 2*n ≤ a n+2*L+2 :=
  hasler_sieve_facts.2.2.2.2.2.1

theorem exact_upper_limit :
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ L : ℕ, (∀ k ≥ L,Even (a k)) → limsup (fun n : ℕ => (a n:ℝ)/n) atTop = 2 :=
  hasler_sieve_facts.2.2.2.2.2.2.1

theorem prime_shift_obstruction :
    ∀ a : ℕ → ℕ, IsLexEarliest a → (∀ k ≥ 2,Even (a k)) → ∀ m : ℕ,
        (2 < m ∧ Even m ∧ m ∉ Set.range a) → ∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime :=
  hasler_sieve_facts.2.2.2.2.2.2.2.1

theorem range_criterion :
    (type_of% @OMA.S_oeis_a254337.main) ↔ (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ k ≥ 2, Even (a k)) ∧ (∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 2 < m → Even m →
        (∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime) → m ∈ Set.range a) :=
  hasler_sieve_facts.2.2.2.2.2.2.2.2

end ParallelA254337

namespace OMA.R_oeis_a254337_R1

open OMA.S_oeis_a254337 ParallelA254337

/-- Every term from position two onward is even. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ k ≥ 2, Even (a k)

/-- Every even shift greater than two that makes all late prefix sums prime occurs as a term. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 2 < m → Even m →
      (∃ N : ℕ, ∀ n ≥ N, ((∑ k ∈ Finset.Ico 0 n,a k)+m).Prime) → m ∈ Set.range a

theorem necessary (h : type_of% @OMA.S_oeis_a254337.main) : H1 ∧ H2 :=
  range_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254337.main :=
  fun parity prime_shifts => range_criterion.mpr ⟨parity,prime_shifts⟩

end OMA.R_oeis_a254337_R1
