import OMAStatements.S_oeis_a100826

/-!
# Prime-index ranks and coverage in Leroy Quet's greedy sequence

The next term has unused rank gcd(n,a(n)). Counting the unused integers shows
a(n)<2n, and a fixed point at n is immediately followed by 2n. At an odd
prime p either the next rank is one, or a(p)=p and the rank after 2p is two.
Thus the second smallest unused integer advances in every odd prime window.
For 0<x<y, at least one of x,y occurs by the (y+1)st odd prime.

A missing positive value forces density zero and fixes all sufficiently
large prime indices. At a fixed point the preceding gcd also counts how
many previously used values exceed that index, plus one. Positive density
reduces to complete coverage and the density along rank-one event indices.

Credit: @jh005479-sudo. Sequence: Leroy Quet. The density conjecture, initial
numerical evidence, and the equivalence of coverage with infinitely many
rank-one events are due to Franklin T. Adams-Watters. The official statement
is by @Dugongue. Earlier desk calculations by @perturbedmuffin reported
cumulative densities through ten million indices.
-/

namespace ParallelA100826

open OMA.S_oeis_a100826 Filter
open scoped Topology

theorem quet_sequence_facts :
    (∀ n : ℕ, 1 ≤ n → a n < 2*n) ∧
    (∀ n : ℕ, 1 ≤ n → a n = n → a (n+1) = 2*n) ∧
    (∀ p : ℕ, p.Prime → 2 < p → p.gcd (a p) = 1 ∨
        (a p=p ∧ a (p+1)=2*p ∧ (p+1).gcd (a (p+1))=2)) ∧
    (∀ x y : ℕ, 0 < x → x < y → x ∈ prefixList (Nat.nth Nat.Prime (y+1)) ∨ y ∈ prefixList (Nat.nth Nat.Prime (y+1))) ∧
    (∀ m : ℕ, 0 < m → (∀ i, 1 ≤ i → a i ≠ m) → ∃ N, ∀ p ≥ N, p.Prime → a p = p ∧ a (p+1) = 2*p ∧ (p+1).gcd (a (p+1)) = 2) ∧
    (∀ m : ℕ, 0 < m → (∀ i, 1 ≤ i → a i ≠ m) → Tendsto (fun n : ℕ => ((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 1 ≤ n → a (n+1) = n+1 → ((prefixList n).toFinset \ Finset.Ico 1 (n+1)).card = n.gcd (a n)-1) ∧
    (∀ n : ℕ, 1 ≤ n → a (n+1) = n+1 → ∀ S : Finset ℕ,
        (∀ q ∈ S, 1 ≤ q ∧ q<n ∧ n+1<2*q ∧ a q=q) → S.card < n.gcd (a n)) ∧
    ((∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m) ↔ (Set.ofPred (fun n : ℕ => 1 ≤ n ∧ n.gcd (a n)=1)).Infinite) ∧
    ((type_of% @OMA.S_oeis_a100826.main) ↔ (∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m) ∧ (Tendsto (fun k : ℕ => ((k:ℝ)+1) / (Nat.nth (fun n : ℕ => 1 ≤ n ∧ n.gcd (a n) = 1) k)) atTop (𝓝 (6 / Real.pi^2)))) ∧
    ((type_of% @OMA.S_oeis_a100826.main) ↔ (∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m) ∧ (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, (1 ≤ n ∧ n.gcd (a n) = 1) → dist (((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) (6 / Real.pi^2) < ε)) := by
  classical
  let free (l : List ℕ) (m : ℕ) : Prop := 1 ≤ m ∧ m ∉ l

  have abundant (l : List ℕ) : (Set.ofPred (free l)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    let M := l.toFinset.sup id
    refine ⟨max b M+1,⟨by omega,fun h => ?_⟩,by omega⟩
    have e : max b M+1 ≤ M := Finset.le_sup (f:=id) (by simpa using h : max b M+1 ∈ l.toFinset)
    omega

  have step (n : ℕ) (hn : 1 ≤ n) :
      prefixList (n+1) = prefixList n ++ [a (n+1)] ∧
      a (n+1) = Nat.nth (free (prefixList n)) (n.gcd (a n)-1) := by
    obtain ⟨k,rfl⟩ : ∃ k,n = k+1 := ⟨n-1,by omega⟩
    have ne : prefixList (k+1) ≠ [] := by
      cases k with
      | zero => decide
      | succ k => simp [prefixList]
    have same : (prefixList (k+1)).getLastD 1 = a (k+1) := by
      cases k with
      | zero => rfl
      | succ k => simp [a,prefixList]
    have st : prefixList (k+1+1) = prefixList (k+1) ++ [Nat.nth (free (prefixList (k+1))) ((k+1).gcd (a (k+1))-1)] := by
      change _ ++ [_] = _
      rw [same]
    have eq : a (k+1+1) = Nat.nth (free (prefixList (k+1))) ((k+1).gcd (a (k+1))-1) := by
      change (if k+1+1 = 0 then 0 else (prefixList (k+1+1)).getLastD 0) = _
      rw [if_neg (by omega),st]
      simp
    exact ⟨eq ▸ st,eq⟩

  have base_step (n : ℕ) : prefixList (n+1) = prefixList n ++ [a (n+1)] := by
    cases n with
    | zero => rfl
    | succ k => exact (step _ (by omega)).1

  have fresh (n : ℕ) : free (prefixList n) (a (n+1)) := by
    cases n with
    | zero => exact ⟨by decide,by simp [prefixList]⟩
    | succ k =>
      rw [(step (k+1) (by omega)).2]
      exact Nat.nth_mem_of_infinite (abundant _) _

  have history (n : ℕ) : prefixList n = (List.range n).map (fun i => a (i+1)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [base_step,ih,(List.range_succ : List.range (n+1) = _),List.map_append];rfl

  have member {x n : ℕ} : x ∈ prefixList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
    rw [history,List.mem_map]
    simp only [List.mem_range]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨i+1,by omega,by omega,e⟩
    · rintro ⟨i,hi,lt,e⟩
      exact ⟨i-1,by omega,by simpa [Nat.sub_add_cancel hi] using e⟩

  have size (n : ℕ) : (prefixList n).toFinset.card = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [base_step]
      simpa [List.toFinset_append,Finset.card_insert_of_notMem,(fresh n).2] using ih

  have positive {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
    obtain ⟨i,rfl⟩ : ∃ i,n = i+1 := ⟨n-1,by omega⟩
    exact (fresh i).1

  have count_free (l : List ℕ) (x : ℕ) [DecidablePred (free l)] :
      Nat.count (free l) x = (Finset.Ico 1 x \ l.toFinset).card := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext z
    constructor
    · intro h
      obtain ⟨lt,hz⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hz.1,Finset.mem_range.mp lt⟩,fun e => hz.2 (List.mem_toFinset.mp e)⟩
    · intro h
      obtain ⟨hi,hb⟩ := Finset.mem_sdiff.mp h
      obtain ⟨one,lt⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,one,fun e => hb (List.mem_toFinset.mpr e)⟩

  have upper {n : ℕ} (hn : 1 ≤ n) : a (n+1) ≤ n + n.gcd (a n) := by
    let g := n.gcd (a n)
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    classical
    have l : g ≤ Nat.count (free (prefixList n)) (n+g+1) := by
      rw [count_free]
      have z := Finset.le_card_sdiff (prefixList n).toFinset (Finset.Ico 1 (n+g+1))
      rw [size,Nat.card_Ico] at z
      omega
    rw [(step n hn).2]
    have e := Nat.nth_lt_of_lt_count (p:=free (prefixList n)) (k:=g-1) (n:=n+g+1) (by omega)
    exact Nat.le_of_lt_succ e

  have upper_two {n : ℕ} (hn : 1 ≤ n) : a n < 2*n := by
    cases n with
    | zero => omega
    | succ k =>
      by_cases z : k = 0
      · subst k;decide
      · have h := upper (n:=k) (by omega)
        have b := Nat.le_of_dvd (by omega : 0 < k) (Nat.gcd_dvd_left k (a k))
        omega

  have doubles {n : ℕ} (hn : 1 ≤ n) (eq : a n = n) : a (n+1) = 2*n := by
    have subset : (prefixList n).toFinset ⊆ Finset.Ico 1 (2*n) := by
      intro t ht
      obtain ⟨i,hi,le,rfl⟩ := member.mp (List.mem_toFinset.mp ht)
      exact Finset.mem_Ico.mpr ⟨positive hi,by have := upper_two hi;omega⟩
    have avail : free (prefixList n) (2*n) := ⟨by omega,fun h => (Finset.mem_Ico.mp (subset (List.mem_toFinset.mpr h))).2.false⟩
    classical
    have hcnt : Nat.count (free (prefixList n)) (2*n) = n-1 := by
      rw [count_free,Finset.card_sdiff_of_subset subset,Nat.card_Ico,size];omega
    rw [(step n hn).2,eq,Nat.gcd_self,← hcnt]
    exact Nat.nth_count avail

  have prime_pair {p : ℕ} (hp : p.Prime) (odd : 2 < p) :
      p.gcd (a p) = 1 ∨ (a p = p ∧ a (p+1) = 2*p ∧ (p+1).gcd (a (p+1)) = 2) := by
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (a p)) with one|full
    · exact Or.inl one
    · have dvd := Nat.gcd_dvd_right p (a p)
      rw [full] at dvd
      obtain ⟨k,eq⟩ := dvd
      have small := upper_two hp.pos
      have pos := positive hp.pos
      have e : k = 1 := by
        have z : k ≠ 0 := by intro h;simp [h] at eq;omega
        by_contra! h
        have := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
        nlinarith
      have fixed : a p = p := by simpa [e] using eq
      have dbl := doubles hp.pos fixed
      refine Or.inr ⟨fixed,dbl,?_⟩
      rw [dbl]
      have even : 2 ∣ p+1 := by have h := hp.odd_of_ne_two (by omega);exact (by obtain ⟨k,hk⟩ := h;exact ⟨k+1,by omega⟩)
      have d := Nat.dvd_gcd even (dvd_mul_right 2 p)
      have d1 := Nat.gcd_dvd_left (p+1) (2*p)
      have d2 := Nat.gcd_dvd_right (p+1) (2*p)
      have dd : (p+1).gcd (2*p) ∣ 2 := by
        have t := Nat.dvd_sub (dvd_mul_of_dvd_right d1 2) d2
        convert t using 1;omega
      exact Nat.dvd_antisymm dd d


  let cut (n : ℕ) : ℕ := Nat.nth (free (prefixList n)) 1

  have smaller_set {n j : ℕ} (le : n ≤ j) {x : ℕ} (h : free (prefixList j) x) : free (prefixList n) x :=
    ⟨h.1,fun z => h.2 (by obtain ⟨i,hi,lt,e⟩ := member.mp z;exact member.mpr ⟨i,hi,lt.trans le,e⟩)⟩

  have mono_cut : Monotone cut := by
    intro n j le
    apply Nat.nth_le_of_strictMonoOn_of_mapsTo (Nat.nth (free (prefixList j)))
    · exact fun i _ => smaller_set le (Nat.nth_mem_of_infinite (abundant _) i)
    · exact (Nat.nth_strictMono (abundant _)).strictMonoOn _

  have rise {n : ℕ} (hit : a (n+1) ≤ cut n) : cut n < cut (n+1) := by
    classical
    have cnt : Nat.count (free (prefixList n)) (cut n+1) = 2 := Nat.count_nth_succ_of_infinite (abundant _) 1
    have er : Finset.Ico 1 (cut n+1) \ (prefixList (n+1)).toFinset =
        (Finset.Ico 1 (cut n+1) \ (prefixList n).toFinset).erase (a (n+1)) := by
      ext x
      simp [base_step,Finset.mem_sdiff,List.toFinset_append]
      tauto
    have mem : a (n+1) ∈ Finset.Ico 1 (cut n+1) \ (prefixList n).toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨(fresh n).1,by omega⟩,fun h => (fresh n).2 (List.mem_toFinset.mp h)⟩
    apply (Nat.count_le_iff_le_nth (abundant (prefixList (n+1)))).mp
    rw [count_free,er,Finset.card_erase_of_mem mem,← count_free,cnt]

  have odd_rise {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : cut p < cut (p+2) := by
    rcases prime_pair hp h2 with low|⟨_,_,low⟩
    · have hit : a (p+1) ≤ cut p := by
        rw [(step p hp.pos).2,low]
        exact Nat.nth_monotone (abundant _) (by decide : 1-1 ≤ 1)
      exact (rise hit).trans_le (mono_cut (by omega))
    · have hit : a (p+1+1) = cut (p+1) := by rw [(step _ (by omega)).2,low]
      exact (mono_cut (show p ≤ p+1 by omega)).trans_lt (rise hit.le)

  let oddPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k+1)

  have p_prop (k : ℕ) : (oddPrime k).Prime ∧ 2 < oddPrime k := by
    have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
    refine ⟨Nat.nth_mem_of_infinite inf _,?_⟩
    have h := Nat.nth_strictMono inf (show 0 < k+1 by omega)
    simpa [Nat.nth_prime_zero_eq_two,oddPrime] using h

  have p_gap (k : ℕ) : oddPrime k + 2 ≤ oddPrime (k+1) := by
    have h : oddPrime k < oddPrime (k+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show k+1 < k+1+1 by omega)
    obtain ⟨i,hi⟩ := (p_prop k).1.odd_of_ne_two (by have := (p_prop k).2;omega)
    obtain ⟨j,hj⟩ := (p_prop (k+1)).1.odd_of_ne_two (by have := (p_prop (k+1)).2;omega)
    omega

  have cutoff_bound (k : ℕ) : k+1 ≤ cut (oddPrime k) := by
    induction k with
    | zero => exact (Nat.nth_mem_of_infinite (abundant _) 1).1
    | succ k ih =>
      have z := (odd_rise (p_prop k).1 (p_prop k).2).trans_le (mono_cut (p_gap k))
      omega

  have cut_limits {x y n : ℕ} (lt : x < y) (hx : free (prefixList n) x) (hy : free (prefixList n) y) : cut n ≤ y := by
    classical
    apply Nat.le_of_lt_succ
    apply Nat.nth_lt_of_lt_count
    rw [count_free]
    have sub : {x,y} ⊆ Finset.Ico 1 (y+1) \ (prefixList n).toFinset := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|h
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hx.1,by omega⟩,fun d => hx.2 (List.mem_toFinset.mp d)⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hy.1,by omega⟩,fun d => hy.2 (List.mem_toFinset.mp d)⟩
    have z := Finset.card_le_card sub
    simp [lt.ne] at z
    exact z

  have at_most_one_hole {x y : ℕ} (hx : 0 < x) (lt : x < y) :
      x ∈ prefixList (oddPrime y) ∨ y ∈ prefixList (oddPrime y) := by
    by_contra! hh
    have b := cut_limits lt ⟨hx,hh.1⟩ ⟨by omega,hh.2⟩
    have l := cutoff_bound y
    omega

  let good (n : ℕ) : Prop := 1 ≤ n ∧ n.gcd (a n) = 1

  let tally (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun i => i.gcd (a i) = 1)).card

  let event (k : ℕ) : ℕ := Nat.nth good k

  have tallies (n : ℕ) [DecidablePred good] : tally n = Nat.count good (n+1) := by
    rw [Nat.count_eq_card_filter_range]
    unfold tally
    congr 1
    ext z
    constructor
    · intro h
      obtain ⟨hz,eq⟩ := Finset.mem_filter.mp h
      obtain ⟨one,le⟩ := Finset.mem_Icc.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),one,eq⟩
    · intro h
      obtain ⟨hz,one,eq⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one,by have := Finset.mem_range.mp hz;omega⟩,eq⟩

  have missed_fixed {m : ℕ} (hm : 0 < m) (hole : ∀ i,1 ≤ i → a i ≠ m) :
      (Set.ofPred good).Finite := by
    classical
    let small := fun i : ℕ => a (i+1) ≤ m
    have fin : (Set.ofPred small).Finite := by
      have inj : Function.Injective (fun i => a (i+1)) := by
        have d {i j : ℕ} (h : i < j) : a (i+1) ≠ a (j+1) := by
          intro e
          exact (fresh j).2 (member.mpr ⟨i+1,by omega,by omega,e⟩)
        intro i j e
        rcases lt_trichotomy i j with l|l|l
        · exact False.elim (d l e)
        · exact l
        · exact False.elim (d l e.symm)
      exact (Set.finite_Iic m).preimage inj.injOn
    apply fin.subset
    intro n hn
    obtain ⟨one,eq⟩ := hn
    rw [show n ∈ Set.ofPred small ↔ a (n+1) ≤ m from Iff.rfl]
    rw [(step n one).2,eq,Nat.nth_zero]
    apply Nat.sInf_le
    exact ⟨hm,fun h => by obtain ⟨i,hi,_,e⟩ := member.mp h;exact hole i hi e⟩

  have fixed_tail {m : ℕ} (hm : 0 < m) (hole : ∀ i,1 ≤ i → a i ≠ m) :
      ∃ N,∀ p ≥ N,p.Prime → a p = p ∧ a (p+1) = 2*p ∧ (p+1).gcd (a (p+1)) = 2 := by
    have fin := missed_fixed hm hole
    let N := fin.toFinset.sup id
    refine ⟨max 3 (N+1),?_⟩
    intro p le hp
    rcases prime_pair hp (by omega) with e|h
    · have d : p ∈ fin.toFinset := fin.mem_toFinset.mpr ⟨hp.pos,e⟩
      have b : p ≤ N := Finset.le_sup (f:=id) d
      omega
    · exact h

  have full_iff : (∀ m : ℕ,0 < m → ∃ i,1 ≤ i ∧ a i = m) ↔ (Set.ofPred good).Infinite := by
    classical
    constructor
    · intro full
      apply Set.infinite_of_forall_exists_gt
      intro K
      let l := prefixList (K+1)
      let small := Nat.nth (free l) 0
      have avail : free l small := Nat.nth_mem_of_infinite (abundant _) _
      obtain ⟨i,hi,ei⟩ := full small avail.1
      have beyond : K+1 < i := by
        by_contra! le
        exact avail.2 (member.mpr ⟨i,hi,le,ei⟩)
      obtain ⟨n,rfl⟩ : ∃ n,i = n+1 := ⟨i-1,by omega⟩
      have hz : free (prefixList n) small := ei ▸ fresh n
      have least : Nat.nth (free (prefixList n)) 0 = small := by
        apply le_antisymm
        · rw [Nat.nth_zero];exact Nat.sInf_le hz
        · rw [show small = sInf (Set.ofPred (free l)) from Nat.nth_zero]
          exact Nat.sInf_le (smaller_set (by omega : K+1 ≤ n) (Nat.nth_mem_of_infinite (abundant _) 0))
      have selection := (step n (by omega)).2
      rw [ei,← least] at selection
      have rank := (Nat.nth_injective (abundant (prefixList n))) selection
      have gp := Nat.gcd_pos_of_pos_left (a n) (by omega : 0 < n)
      exact ⟨n,⟨by omega,by omega⟩,by omega⟩
    · intro inf m hm
      by_contra! missing
      exact inf (missed_fixed hm missing)

  have finite_zero (hf : (Set.ofPred good).Finite) :
      Tendsto (fun n : ℕ => (tally n : ℝ)/n) atTop (𝓝 0) := by
    classical
    apply squeeze_zero (fun _ => by positivity) _ (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card : ℝ))
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (tallies n).trans_le (Nat.count_le_card hf (n+1))

  have event_counts (inf : (Set.ofPred good).Infinite) (k : ℕ) : tally (event k) = k+1 := by
    classical
    rw [tallies]
    exact Nat.count_nth_succ_of_infinite inf k

  have inverse_criterion : (type_of% @OMA.S_oeis_a100826.main) ↔
    (∀ m : ℕ,0 < m → ∃ i,1 ≤ i ∧ a i = m) ∧
    Tendsto (fun k : ℕ => ((k:ℝ)+1)/event k) atTop (𝓝 (6 / Real.pi^2)) := by
    classical
    let C : ℝ := 6/Real.pi^2
    change Tendsto (fun n : ℕ => (tally n:ℝ)/n) atTop (𝓝 C) ↔ _
    constructor
    · intro h
      have inf : (Set.ofPred good).Infinite := by
        intro hf
        have eq := tendsto_nhds_unique h (finite_zero hf)
        have pos : 0 < C := by dsimp [C];positivity
        exact pos.ne' eq
      refine ⟨full_iff.mpr inf,?_⟩
      have he : Tendsto event atTop atTop := (Nat.nth_strictMono inf).tendsto_atTop
      have z := h.comp he
      simpa only [Function.comp_def,event_counts inf,Nat.cast_add,Nat.cast_one] using z
    · rintro ⟨full,hs⟩
      have inf := full_iff.mp full
      have he : Tendsto event atTop atTop := (Nat.nth_strictMono inf).tendsto_atTop
      have ht : Tendsto tally atTop atTop := by
        apply Filter.tendsto_atTop.mpr
        intro k
        filter_upwards [eventually_ge_atTop (event k)] with n hn
        have h := Nat.count_monotone good (show event k+1 ≤ n+1 by omega)
        rw [← tallies,← tallies,event_counts inf] at h
        omega
      have prev : Tendsto (fun n => tally n-1) atTop atTop := by
        apply Filter.tendsto_atTop.mpr
        intro k
        filter_upwards [(Filter.tendsto_atTop.mp ht) (k+1)] with n hn
        omega
      have small : Tendsto (fun k : ℕ => (k:ℝ)/event k) atTop (𝓝 C) := by
        have sub := hs.sub (tendsto_one_div_atTop_nhds_zero_nat.comp he)
        simpa only [Function.comp_def,sub_zero,← sub_div,add_sub_cancel_right] using sub
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (small.comp ht) (hs.comp prev)
      · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
        have bd : n+1 ≤ event (tally n) := by
          rw [tallies]
          exact Nat.le_nth_count inf _
        change (tally n:ℝ)/event (tally n) ≤ (tally n:ℝ)/n
        exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn) (by exact_mod_cast (show n ≤ event (tally n) by omega))
      · filter_upwards [(Filter.tendsto_atTop.mp ht) 1] with n hn
        have bd : event (tally n-1) ≤ n := by
          apply Nat.le_of_lt_succ
          apply Nat.nth_lt_of_lt_count
          rw [← tallies]
          omega
        have pos : 0 < event (tally n-1) := (Nat.nth_mem_of_infinite inf (tally n-1)).1
        change (tally n:ℝ)/n ≤ ((↑(tally n-1):ℝ)+1)/event (tally n-1)
        rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
        exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast pos) (by exact_mod_cast bd)

  have fixed_rank {n : ℕ} (hn : 1 ≤ n) (fixed : a (n+1) = n+1) :
      ((prefixList n).toFinset \ Finset.Ico 1 (n+1)).card = n.gcd (a n)-1 := by
    classical
    have cnt : Nat.count (free (prefixList n)) (a (n+1)) = n.gcd (a n)-1 := by
      rw [(step n hn).2]
      exact Nat.count_nth_of_infinite (abundant _) _
    rw [fixed,count_free] at cnt
    rw [Finset.card_sdiff_comm (s:=(prefixList n).toFinset) (t:=Finset.Ico 1 (n+1)) (by rw [size,Nat.card_Ico];omega)]
    exact cnt

  have fixed_interval {n : ℕ} (hn : 1 ≤ n) (fixed : a (n+1) = n+1) (S : Finset ℕ)
      (bounds : ∀ q ∈ S, 1 ≤ q ∧ q<n ∧ n+1<2*q ∧ a q=q) :
      S.card < n.gcd (a n) := by
    let f := fun q : ℕ => 2*q
    have subset : S.image f ⊆ (prefixList n).toFinset \ Finset.Ico 1 (n+1) := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨pos,prev,twice,eq⟩ := bounds q hq
      refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (member.mpr ⟨q+1,by omega,by omega,doubles pos eq⟩),?_⟩
      intro inc
      have := (Finset.mem_Ico.mp inc).2
      dsimp [f] at this
      omega
    have inj : Function.Injective f := by intro x y e;dsimp [f] at e;omega
    have le := Finset.card_le_card subset
    rw [Finset.card_image_of_injective _ inj,fixed_rank hn fixed] at le
    have g := Nat.gcd_pos_of_pos_left (a n) hn
    omega

  have window_criterion : (type_of% @OMA.S_oeis_a100826.main) ↔
      (∀ m : ℕ,0 < m → ∃ i,1 ≤ i ∧ a i = m) ∧
      (∀ ε : ℝ,0 < ε → ∃ M : ℕ,∀ n ≥ M, good n →
        dist ((tally n:ℝ)/n) (6/Real.pi^2) < ε) := by
    classical
    constructor
    · intro h
      refine ⟨(inverse_criterion.mp h).1,fun ε he => ?_⟩
      have lim : Tendsto (fun n : ℕ => (tally n:ℝ)/n) atTop (𝓝 (6/Real.pi^2)) := h
      obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp lim ε he
      exact ⟨M,fun n hn _ => hM n hn⟩
    · rintro ⟨full,win⟩
      have inf := full_iff.mp full
      apply inverse_criterion.mpr
      refine ⟨full,Metric.tendsto_atTop.mpr (fun ε he => ?_)⟩
      obtain ⟨M,hM⟩ := win ε he
      refine ⟨M,fun k hk => ?_⟩
      have ke : k ≤ event k := Nat.le_nth (fun h => (inf h).elim)
      have v := hM (event k) (hk.trans ke) (Nat.nth_mem_of_infinite inf k)
      simpa only [event_counts inf,Nat.cast_add,Nat.cast_one] using v
  exact ⟨fun _ h => upper_two h,
    fun _ h e => doubles h e,
    fun _ h e => prime_pair h e,
    fun _ _ h e => at_most_one_hole h e,
    fun _ h e => fixed_tail h e,
    fun _ h e => finite_zero (missed_fixed h e),
    fun _ h e => fixed_rank h e,
    fun _ h e => fixed_interval h e,
    full_iff,
    inverse_criterion,
    window_criterion⟩

theorem term_bound :
    ∀ n : ℕ, 1 ≤ n → a n < 2*n :=
  quet_sequence_facts.1

theorem fixed_points_double :
    ∀ n : ℕ, 1 ≤ n → a n = n → a (n+1) = 2*n :=
  quet_sequence_facts.2.1

theorem odd_prime_steps :
    ∀ p : ℕ, p.Prime → 2 < p → p.gcd (a p) = 1 ∨
        (a p=p ∧ a (p+1)=2*p ∧ (p+1).gcd (a (p+1))=2) :=
  quet_sequence_facts.2.2.1

theorem two_missing_values_impossible :
    ∀ x y : ℕ, 0 < x → x < y → x ∈ prefixList (Nat.nth Nat.Prime (y+1)) ∨ y ∈ prefixList (Nat.nth Nat.Prime (y+1)) :=
  quet_sequence_facts.2.2.2.1

theorem hole_forces_prime_fixed_points :
    ∀ m : ℕ, 0 < m → (∀ i, 1 ≤ i → a i ≠ m) → ∃ N, ∀ p ≥ N, p.Prime → a p = p ∧ a (p+1) = 2*p ∧ (p+1).gcd (a (p+1)) = 2 :=
  quet_sequence_facts.2.2.2.2.1

theorem hole_forces_zero_density :
    ∀ m : ℕ, 0 < m → (∀ i, 1 ≤ i → a i ≠ m) → Tendsto (fun n : ℕ => ((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) atTop (𝓝 0) :=
  quet_sequence_facts.2.2.2.2.2.1

theorem rank_at_a_fixed_point :
    ∀ n : ℕ, 1 ≤ n → a (n+1) = n+1 → ((prefixList n).toFinset \ Finset.Ico 1 (n+1)).card = n.gcd (a n)-1 :=
  quet_sequence_facts.2.2.2.2.2.2.1

theorem fixed_points_force_large_gcds :
    ∀ n : ℕ, 1 ≤ n → a (n+1) = n+1 → ∀ S : Finset ℕ,
        (∀ q ∈ S, 1 ≤ q ∧ q<n ∧ n+1<2*q ∧ a q=q) → S.card < n.gcd (a n) :=
  quet_sequence_facts.2.2.2.2.2.2.2.1

theorem full_range_criterion :
    (∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m) ↔ (Set.ofPred (fun n : ℕ => 1 ≤ n ∧ n.gcd (a n)=1)).Infinite :=
  quet_sequence_facts.2.2.2.2.2.2.2.2.1

theorem density_event_criterion :
    (type_of% @OMA.S_oeis_a100826.main) ↔ (∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m) ∧ (Tendsto (fun k : ℕ => ((k:ℝ)+1) / (Nat.nth (fun n : ℕ => 1 ≤ n ∧ n.gcd (a n) = 1) k)) atTop (𝓝 (6 / Real.pi^2))) :=
  quet_sequence_facts.2.2.2.2.2.2.2.2.2.1

theorem density_window_criterion :
    (type_of% @OMA.S_oeis_a100826.main) ↔ (∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m) ∧ (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, (1 ≤ n ∧ n.gcd (a n) = 1) → dist (((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) (6 / Real.pi^2) < ε) :=
  quet_sequence_facts.2.2.2.2.2.2.2.2.2.2

end ParallelA100826

namespace OMA.R_oeis_a100826_R1

open OMA.S_oeis_a100826 ParallelA100826 Filter
open scoped Topology

/-- Every positive integer occurs in the sequence. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ i, 1 ≤ i ∧ a i = m

/-- At sufficiently late rank-one indices the observed density is close to the predicted value. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, (1 ≤ n ∧ n.gcd (a n) = 1) → dist (((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) (6 / Real.pi^2) < ε

theorem necessary (h : type_of% @OMA.S_oeis_a100826.main) : H1 ∧ H2 :=
  density_window_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100826.main :=
  fun complete event_limit => density_window_criterion.mpr ⟨complete,event_limit⟩

end OMA.R_oeis_a100826_R1
