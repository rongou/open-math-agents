import OMAStatements.S_oeis_a354717

/-!
# A valid permutation after every greedy prefix

OEIS A354717 asks if the lexicographically earliest positive, nonrepeating
sequence with the four-term coprimality rule contains every positive integer.
In each window of four, one entry is coprime to the other three, which share
a factor pairwise. The overlap of windows forces the isolated position to
advance cyclically, hence the isolated entries are at zero-based indices
0, 4, 8, ... for any valid sequence starting with 1.

We construct the unique lexicographically least valid infinite sequence and
prove the following unconditionally. Given any finite prefix of that sequence,
there exists a genuine permutation satisfying the rule and agreeing with the
entire prefix. More generally this holds for any valid infinite sequence
starting at 1. Given a prefix of length N divisible by four and at least four,
any unused positive m can be placed exactly at zero-based index N+8, keeping
the prefix. Using an auxiliary prime p>m, insert a block whose three connected
entries are all multiples of p, then a second whose three connected entries
are pure powers of p. The isolated slot is now free for m. Repeating this
construction covers every m at an index strictly below N+12m.

Thus no finite valid prefix starting at 1 and extendible as an infinite
sequence can rule out a permutation completion. The original greedy
sequence may differ from the constructed completions. Its coverage remains
open. We also prove that entries with the same prime support occur in order,
and that permanent omission of a prime power forces eventual divisibility
restrictions on all four positional classes. H1 and H2 are necessary and
jointly sufficient recurrence tests for the local coprimality patterns of
prime supports and supports with at least two primes.

Source: https://oeis.org/A354717. Statement by @max-otc. Thanks to
@perturbedmuffin for identifying finite-prefix extendability as an obstacle.
-/

namespace FourCoprime
open OMA.S_oeis_a354717

private def Tag (a : ℕ → ℕ) (n : ℕ) (i : Fin 4) : Prop :=
  ∀ j k : Fin 4, j ≠ k →
    ((a (n+j)).Coprime (a (n+k)) ↔ j=i ∨ k=i)

theorem window_iff_tag {a : ℕ → ℕ} {n : ℕ} : WindowOK a n ↔ ∃ i, Tag a n i := by
  constructor
  · rintro ⟨i,hs,hn⟩
    refine ⟨i,fun j k hjk => ⟨?_,?_⟩⟩
    · intro h
      by_contra! bad
      exact hn j k bad.1 bad.2 hjk h
    · rintro (rfl|rfl)
      · exact hs k (Ne.symm hjk)
      · exact (hs j hjk).symm
  · rintro ⟨i,h⟩
    refine ⟨i,fun j hj => (h i j (Ne.symm hj)).2 (Or.inl rfl),?_⟩
    intro j k hj hk hne hc
    exact ((h j k hne).1 hc).elim hj hk

theorem tag_shift {a : ℕ → ℕ} {n : ℕ} {i j : Fin 4}
    (first : Tag a n i) (second : Tag a (n+1) j) : (i.val + 3) % 4 = j.val := by
  have finite : ∀ i j : Fin 4,
      (∀ x y : Fin 3, x ≠ y → ((x.succ = i ∨ y.succ = i) ↔ (x.castSucc = j ∨ y.castSucc = j))) →
      (i.val + 3) % 4 = j.val := by decide
  apply finite i j
  intro x y h
  have f := first x.succ y.succ (fun e => h (Fin.succ_injective _ e))
  have s := second x.castSucc y.castSucc (fun e => h (Fin.castSucc_injective _ e))
  simpa only [Fin.val_succ,Fin.val_castSucc,Nat.add_assoc,Nat.add_comm 1 _] using f.symm.trans (by
    simpa only [Fin.val_succ,Fin.val_castSucc,Nat.add_assoc,Nat.add_comm 1 _] using s)

theorem initial_tag {a : ℕ → ℕ} (h : Valid a) (one : a 0 = 1) : Tag a 0 0 := by
  obtain ⟨i,hi⟩ := window_iff_tag.mp (h.2.2 0)
  have t (j : Fin 4) (hj : j ≠ 0) : (0 : Fin 4)=i ∨ j=i := by
    apply (hi 0 j (Ne.symm hj)).1
    simp [one]
  have U := t 1 (by decide)
  have V := t 2 (by decide)
  have eq : i=0 := by
    rcases U with e | e <;> rcases V with f | f <;> omega
  exact eq ▸ hi

theorem phase {a : ℕ → ℕ} (h : Valid a) (one : a 0 = 1) (n : ℕ) :
    ∃ i : Fin 4, Tag a n i ∧ (n + i.val) % 4 = 0 := by
  induction n with
  | zero => exact ⟨0,initial_tag h one,rfl⟩
  | succ n ih =>
    obtain ⟨i,hi,hm⟩ := ih
    obtain ⟨j,hj⟩ := window_iff_tag.mp (h.2.2 (n+1))
    have hs := tag_shift hi hj
    exact ⟨j,hj,by omega⟩

private def Compatible (i x j y : ℕ) : Prop := (x.Coprime y ↔ i%4=0 ∨ j%4=0)

theorem local_rule {a : ℕ → ℕ} (h : Valid a) (one : a 0=1)
    {i j : ℕ} (lt : i<j) (near : j ≤ i+3) : Compatible i (a i) j (a j) := by
  obtain ⟨t,ht,hm⟩ := phase h one i
  let z : Fin 4 := ⟨j-i,by omega⟩
  have hz : i+z.val=j := by dsimp [z]; omega
  have f := ht 0 z (by intro e; have := congrArg Fin.val e; dsimp [z] at this; omega)
  simp only [Fin.val_zero,Nat.add_zero,hz] at f
  have left : (0 : Fin 4)=t ↔ i%4=0 := by
    constructor
    · rintro rfl; simpa using hm
    · intro h; apply Fin.ext; have := t.isLt; omega
  have right : z=t ↔ j%4=0 := by
    constructor
    · intro e; rw [←hz,e]; exact hm
    · intro h; apply Fin.ext; have := t.isLt; have := z.isLt; omega
  exact f.trans (or_congr left right)

theorem window_of_rule {a : ℕ → ℕ} {n : ℕ}
    (rule : ∀ i j, n ≤ i → i<j → j ≤ n+3 → Compatible i (a i) j (a j)) : WindowOK a n := by
  let t : Fin 4 := ⟨(4-n%4)%4,by omega⟩
  have zero (k : Fin 4) : (n+k.val)%4=0 ↔ k=t := by
    constructor
    · intro h; apply Fin.ext; have := k.isLt; dsimp [t]; omega
    · rintro rfl; dsimp [t]; omega
  apply window_iff_tag.mpr
  refine ⟨t,fun j k h => ?_⟩
  have rel (j k : Fin 4) (lt : j<k) : (a (n+j)).Coprime (a (n+k)) ↔ j=t ∨ k=t := by
    have v := rule (n+j) (n+k) (by omega) (by omega) (by have := k.isLt; omega)
    exact v.trans (or_congr (zero j) (zero k))
  rcases lt_or_gt_of_ne h with lt | gt
  · exact rel j k lt
  · rw [Nat.coprime_comm,or_comm]
    exact rel k j gt

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

private def Candidate (n : ℕ) (prev : Fin n → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ (∀ j, prev j ≠ x) ∧
    ∀ j : Fin n, n ≤ j.val+3 → Compatible j.val (prev j) n x

private def seed (n : ℕ) : ℕ := if n=0 then 1 else 2*n

private noncomputable def seq (n : ℕ) : ℕ :=
  if n<4 then seed n else sInf {x | Candidate n (fun j => seq j.val) x}
termination_by n
decreasing_by exact j.isLt

theorem start {n : ℕ} (h : n<4) : seq n=seed n := by
  rw [seq,if_pos h]

private theorem seed_admissible : ∀ n : Fin 4,
    Candidate n.val (fun j => seed j.val) (seed n.val) := by
  unfold Candidate Compatible
  decide

theorem supply {a : ℕ → ℕ} {n : ℕ} (h : 4≤n)
    (good : ∀ j<n, Candidate j (fun k => a k.val) (a j)) :
    ∃ x, Candidate n (fun j => a j.val) x := by
  let B := ∑ j : Fin n, a j.val
  have bound (j : Fin n) : a j.val ≤ B :=
    Finset.single_le_sum (f := fun k : Fin n => a k.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (B+1)
  let old := n-4
  have ho : old < n := by dsimp [old]; omega
  have hx := (good old ho).1
  refine ⟨a old*p, Nat.mul_pos hx prime.pos, ?_,?_⟩
  · intro j
    change a j.val ≠ a old*p
    have hle : p ≤ a old*p := Nat.le_mul_of_pos_left _ hx
    have := bound j
    omega
  · intro j close
    have earlier : old<j.val := by dsimp [old]; omega
    have near : j.val ≤ old+3 := by dsimp [old]; have := j.isLt; omega
    have R := (good j.val j.isLt).2.2 ⟨old,earlier⟩ near
    have cop : (a j.val).Coprime p := by
      apply Nat.Coprime.symm
      apply prime.coprime_iff_not_dvd.mpr
      intro d
      have := Nat.le_of_dvd (good j.val j.isLt).1 d
      have := bound j
      omega
    have modEq : old%4=n%4 := by dsimp [old]; omega
    change ((a j.val).Coprime (a old*p) ↔ _)
    rw [Nat.coprime_mul_iff_right, and_iff_left cop,Nat.coprime_comm]
    exact (show (a old).Coprime (a j.val) ↔ old%4=0 ∨ j.val%4=0 from R).trans
      (by rw [modEq,or_comm])

theorem selected (n : ℕ) : Candidate n (fun j => seq j.val) (seq n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 4
    · have t := seed_admissible ⟨n,small⟩
      have prev : (fun j : Fin n => seq j.val) = (fun j : Fin n => seed j.val) := by
        funext j; exact start (j.isLt.trans small)
      simpa only [prev,start small] using t
    · have ex := supply (a := seq) (by omega : 4≤n) ih
      have step : seq n = sInf {x | Candidate n (fun j => seq j.val) x} := by
        conv_lhs => rw [seq,if_neg small]
      exact step ▸ (Nat.sInf_mem ex)

theorem greedy {n x : ℕ} (h : 4≤n) (hx : Candidate n (fun j => seq j.val) x) :
    seq n ≤ x := by
  conv_lhs => rw [seq,if_neg (by omega : ¬ n<4)]
  exact Nat.sInf_le hx

theorem valid : Valid seq := by
  refine ⟨?_,fun n => (selected n).1,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with lt|eq'|gt
    · exact False.elim ((selected j).2.1 ⟨i,lt⟩ eq)
    · exact eq'
    · exact False.elim ((selected i).2.1 ⟨j,gt⟩ eq.symm)
  · intro n
    apply window_of_rule
    intro i j hi lt hu
    exact (selected j).2.2 ⟨i,lt⟩ (show j ≤ i+3 by omega)

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

theorem seed_lower : ∀ n : Fin 4, ∀ v : Fin 7,
    Candidate n.val (fun j => seed j.val) v.val → seed n.val ≤ v.val := by
  unfold Candidate Compatible
  decide

theorem first_le {b : ℕ → ℕ} (hb : Valid b) (n : ℕ)
    (agree : ∀ i<n, seq i=b i) : seq n ≤ b n := by
  by_cases zero : n=0
  · subst n
    rw [start (by decide : 0<4)]
    change 1 ≤ b 0
    exact hb.2.1 0
  have one : b 0=1 := by rw [←agree 0 (by omega),start (by decide : 0<4)]; decide
  have qual : Candidate n (fun j => seq j.val) (b n) := by
    refine ⟨hb.2.1 n,?_,?_⟩
    · intro j; change seq j.val ≠ b n; rw [agree j j.isLt]
      exact fun e => (Nat.ne_of_lt j.isLt) (hb.1 e)
    · intro j near
      change Compatible j.val (seq j.val) n (b n)
      rw [agree j j.isLt]
      exact local_rule hb one j.isLt near
  by_cases small : n<4
  · rw [start small]
    by_contra! low
    have upper : seed n ≤ 6 := by unfold seed; split <;> omega
    have eq : (fun j : Fin n => seq j.val)=(fun j : Fin n => seed j.val) := by
      funext j; exact start (j.isLt.trans small)
    rw [eq] at qual
    exact (Nat.not_le_of_gt low) (seed_lower ⟨n,small⟩ ⟨b n,by omega⟩ qual)
  · exact greedy (by omega) qual

theorem lexicographically_least : LexLeast seq := by
  refine ⟨valid,?_⟩
  intro b hb ne
  classical
  have ex : ∃ n, seq n ≠ b n := by
    by_contra! equal
    exact ne (funext equal).symm
  let n := Nat.find ex
  have agree (i : ℕ) (lt : i<n) : seq i=b i := by
    by_contra h
    exact (Nat.not_le_of_gt lt) (Nat.find_min' ex h)
  exact ⟨n,agree,lt_of_le_of_ne (first_le hb n agree) (Nat.find_spec ex)⟩

theorem unique {b : ℕ → ℕ} (hb : LexLeast b) : b=seq := by
  by_contra ne
  obtain ⟨i,hi,lt⟩ := lexicographically_least.2 b hb.1 ne
  obtain ⟨j,hj,gt⟩ := hb.2 seq valid (Ne.symm ne)
  rcases lt_trichotomy i j with h|h|h
  · have := hj i h; omega
  · subst j; omega
  · have := hi j h; omega

theorem least_admissible {n x : ℕ} (n4 : 4≤n) (pos : 0<x)
    (unused : ∀ j<n, seq j ≠ x)
    (available : ∀ j<n, n ≤ j+3 → Compatible j (seq j) n x) : seq n ≤ x :=
  greedy n4 ⟨pos,fun j => unused j.val j.isLt,fun j => available j.val j.isLt⟩

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

theorem escapes (v : ℕ) : ∃ N, ∀ i ≥ N, v < seq i :=
  Filter.eventually_atTop.1 (valid.1.nat_tendsto_atTop.eventually_gt_atTop v)

private def Available (n x : ℕ) : Prop := ∀ j<n, n ≤ j+3 → Compatible j (seq j) n x

theorem missing_blocks {m : ℕ} (pos : 0 < m) (skip : ∀ i, seq i ≠ m) :
    ∃ N, ∀ n ≥ N, ¬ Available n m := by
  obtain ⟨k,hk⟩ := escapes m
  exact ⟨k+4,fun n hn h => (Nat.not_le_of_gt (hk n (by omega))) (least_admissible (by omega) pos (fun j _ => skip j) h)⟩

theorem isolated_test (n m : ℕ) (r : n%4=0) :
    Available n m ↔ ∀ j<n, n ≤ j+3 → (seq j).Coprime m := by
  unfold Available Compatible
  simp [r]

theorem obstruction_isolated {m : ℕ} (pos : 0 < m) (skip : ∀ i, seq i ≠ m) :
    ∃ K, ∀ k ≥ K, ∃ j, 4*k < j ∧ j < 4*k+4 ∧ ¬ (seq j).Coprime m := by
  obtain ⟨N,hN⟩ := missing_blocks pos skip
  refine ⟨N,fun k hk => ?_⟩
  have hf := hN (4*k+4) (by omega)
  rw [isolated_test _ _ (by omega)] at hf
  push_neg at hf
  obtain ⟨j,hj,close,ob⟩ := hf
  exact ⟨j,by omega,hj,ob⟩

theorem same_support_order {x y : ℕ} (xp : 0<x) (lt : x<y)
    (same : ∀ z : ℕ, z.Coprime x ↔ z.Coprime y) {k : ℕ} (hy : seq k=y) :
    ∃ j<k, seq j=x := by
  by_contra! unused
  have cq := selected k
  rw [hy] at cq
  have repl : Candidate k (fun j => seq j.val) x := by
    refine ⟨xp,fun j => unused j.val j.isLt,?_⟩
    intro j near
    exact (same (seq j.val)).trans (cq.2.2 j near)
  by_cases hi : 4≤k
  · have := greedy hi repl; omega
  · have first : seq k=seed k := start (by omega)
    have fixed : (fun j : Fin k => seq j.val)=(fun j : Fin k => seed j.val) := by
      funext j; exact start (by have := j.isLt; omega)
    have sy : seed k ≤ 6 := by unfold seed; split <;> omega
    rw [fixed] at repl
    have : seed k ≤ x := seed_lower ⟨k,by omega⟩ ⟨x,by omega⟩ repl
    omega

theorem power_order {p k l i : ℕ} (prime : p.Prime) (hk : 0<k) (kl : k<l)
    (selectedPower : seq i=p^l) : ∃ j < i, seq j=p^k := by
  apply same_support_order (pow_pos prime.pos k) (Nat.pow_lt_pow_right prime.one_lt kl) _ selectedPower
  intro z
  rw [Nat.coprime_pow_right_iff hk, Nat.coprime_pow_right_iff (by omega : 0<l)]

theorem productive_test {p e n : ℕ} (prime : p.Prime) (pos : 0<e)
    (phaseN : n%4≠0) (n4 : 4≤n)
    (both : ∀ j, j<n → n ≤ j+3 → j%4≠0 → p ∣ seq j) : Available n (p^e) := by
  intro i hi close
  have iff : (seq i).Coprime (p^e) ↔ ¬p ∣ seq i := by
    rw [Nat.coprime_pow_right_iff pos,Nat.coprime_comm,prime.coprime_iff_not_dvd]
  change (seq i).Coprime (p^e) ↔ i%4=0 ∨ n%4=0
  rw [iff,or_iff_left phaseN]
  by_cases zero : i%4=0
  · simp only [zero,iff_true]
    have exists_j : ∃ j, j<n ∧ n ≤ j+3 ∧ j%4≠0 ∧ i≠j := by
      by_cases last : (n-1)%4=0
      · exact ⟨n-2,by omega,by omega,by omega,by omega⟩
      · exact ⟨n-1,by omega,by omega,last,by omega⟩
    obtain ⟨j,hj,near,hres,diff⟩ := exists_j
    have cop : (seq i).Coprime (seq j) := by
      rcases lt_or_gt_of_ne diff with lt|gt
      · exact (local_rule valid (start (by decide : 0<4)) lt (by omega)).2 (Or.inl zero)
      · exact ((local_rule valid (start (by decide : 0<4)) gt (by omega)).2 (Or.inr zero)).symm
    exact fun d => (Nat.not_coprime_of_dvd_of_dvd prime.one_lt d (both j hj near hres)) cop
  · simp [zero,both i hi close zero]

theorem obstruction_prime_power {p e : ℕ} (hp : p.Prime) (he : 0<e)
    (skip : ∀ i, seq i ≠ p^e) : ∃ N, ∀ n≥N, n%4≠0 →
      ∃ j, j<n ∧ n ≤ j+3 ∧ j%4≠0 ∧ ¬p ∣ seq j := by
  obtain ⟨N,hN⟩ := missing_blocks (pow_pos hp.pos e) skip
  refine ⟨N+4,fun n hn phaseN => ?_⟩
  by_contra! all
  exact hN n (by omega) (productive_test hp he phaseN (by omega) all)

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

private def Prefix (a : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ j < N, Candidate j (fun i => a i.val) (a j)

private noncomputable def complete (a : ℕ → ℕ) (N : ℕ) (n : ℕ) : ℕ :=
  if n<N then a n else sInf {x | Candidate n (fun j => complete a N j.val) x}
termination_by n
decreasing_by exact j.isLt

theorem complete_agrees {a : ℕ → ℕ} {N n : ℕ} (h : n<N) : complete a N n=a n := by
  rw [complete,if_pos h]

theorem complete_selected {a : ℕ → ℕ} {N : ℕ} (n4 : 4≤N) (pref : Prefix a N)
    (n : ℕ) : Candidate n (fun j => complete a N j.val) (complete a N n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases early : n<N
    · have prev : (fun j : Fin n => complete a N j.val)=(fun j : Fin n => a j.val) := by
        funext j; exact complete_agrees (j.isLt.trans early)
      rw [prev,complete_agrees early]; exact pref n early
    · have ex := supply (a := complete a N) (by omega : 4≤n) ih
      have step : complete a N n=sInf {x | Candidate n (fun j => complete a N j.val) x} := by
        conv_lhs => rw [complete,if_neg early]
      exact step ▸ Nat.sInf_mem ex

theorem valid_of_selections {a : ℕ → ℕ}
    (sel : ∀ n, Candidate n (fun j => a j.val) (a n)) : Valid a := by
  refine ⟨?_,fun i => (sel i).1,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with lt|eq'|gt
    · exact False.elim ((sel j).2.1 ⟨i,lt⟩ eq)
    · exact eq'
    · exact False.elim ((sel i).2.1 ⟨j,gt⟩ eq.symm)
  · intro n
    apply window_of_rule
    intro i j lo lt hi
    exact (sel j).2.2 ⟨i,lt⟩ (show j ≤ i+3 by omega)

theorem prefix_extends {a : ℕ → ℕ} {N : ℕ} (n4 : 4≤N) (pref : Prefix a N) :
    ∃ b : ℕ → ℕ, Valid b ∧ ∀ i<N, b i=a i :=
  ⟨complete a N,valid_of_selections (complete_selected n4 pref),fun _ hi => complete_agrees hi⟩

theorem prefix_of_valid {a : ℕ → ℕ} (h : Valid a) (one : a 0=1) (N : ℕ) : Prefix a N := by
  intro j _
  exact ⟨h.2.1 j,fun i eq => (Nat.ne_of_lt i.isLt) (h.1 eq),fun i near => local_rule h one i.isLt near⟩

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

private def val4 (s M j : ℕ) : ℕ := if j=0 then s else M^j

private def add4 (a : ℕ → ℕ) (N s M n : ℕ) : ℕ :=
  if n<N then a n else val4 s M (n-N)

private theorem factor_coprime {p x : ℕ} (hp : p.Prime) (pos : 0 < x) (lt : x < p) :
    x.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun d => (Nat.not_le_of_gt lt) (Nat.le_of_dvd pos d))).symm

theorem bridge {a : ℕ → ℕ} {N s M : ℕ} (pref : Prefix a N) (aligned : N%4=0)
    (base : 1 < M) (prime : s.Prime) (large : M^3 < s)
    (past : ∀ i<N, a i < M)
    (connect : ∀ i<N, N ≤ i+3 → ¬ (a i).Coprime M) : Prefix (add4 a N s M) (N+4) := by
  have lo (j : ℕ) (h : j<4) : M ≤ val4 s M j := by
    unfold val4
    split
    · have hM : M ≤ M^3 := le_self_pow (by omega) (by decide)
      omega
    · exact le_self_pow (by omega) (by assumption)
  have copSM : s.Coprime M := by
    have hM : M ≤ M^3 := le_self_pow (by omega) (by decide)
    exact (factor_coprime prime (by omega) (by omega)).symm
  have pair {i j : ℕ} (ij : i<j) (jh : j<4) :
      val4 s M i ≠ val4 s M j ∧ ((val4 s M i).Coprime (val4 s M j) ↔ i=0) := by
    have jpos : 0<j := by omega
    rw [show val4 s M j=M^j by simp [val4,Nat.ne_of_gt jpos]]
    by_cases zero : i=0
    · subst i
      have up : M^j ≤ M^3 := Nat.pow_le_pow_right (by omega) (by omega)
      change s ≠ M^j ∧ (s.Coprime (M^j) ↔ (0:ℕ)=0)
      exact ⟨by omega,fun _ => rfl,fun _ => (Nat.coprime_pow_right_iff jpos s M).2 copSM⟩
    · rw [show val4 s M i=M^i by simp [val4,zero]]
      constructor
      · exact (Nat.pow_lt_pow_right base ij).ne
      · simp [Nat.coprime_pow_right_iff jpos,Nat.coprime_pow_left_iff (by omega : 0 < i),zero,show M≠1 by omega]
  intro n hn
  by_cases early : n<N
  · have prev : (fun j : Fin n => add4 a N s M j.val)=(fun j : Fin n => a j.val) := by
      funext j; simp [add4,j.isLt.trans early]
    rw [prev,show add4 a N s M n=a n by simp [add4,early]]
    exact pref n early
  · let k := n-N
    have kh : k<4 := by dsimp [k]; omega
    have eqN : n=N+k := by dsimp [k]; omega
    have now : add4 a N s M n=val4 s M k := by simp [add4,early,k]
    have congrN : n%4=k := by omega
    rw [now]
    refine ⟨lt_of_lt_of_le (by omega : 0 < M) (lo k kh),?_,?_⟩
    · intro j
      change add4 a N s M j.val ≠ val4 s M k
      by_cases old : j.val<N
      · rw [add4,if_pos old]; exact ((past _ old).trans_le (lo k kh)).ne
      · have lt : j.val-N<k := by have := j.isLt; omega
        simpa [add4,old] using (pair lt kh).1
    · intro j near
      change (add4 a N s M j.val).Coprime (val4 s M k) ↔ j.val%4=0 ∨ n%4=0
      by_cases old : j.val<N
      · have nonzero : j.val%4≠0 := by omega
        simp only [add4,if_pos old,nonzero,false_or,congrN]
        by_cases z : k=0
        · simp [val4,z]
          exact factor_coprime prime (pref j.val old).1 ((past _ old).trans_le (lo 0 (by decide)))
        · simp [val4,z,Nat.coprime_pow_right_iff (by omega : 0<k),connect j.val old (by omega)]
      · have lt : j.val-N<k := by have := j.isLt; omega
        have congrJ : j.val%4=j.val-N := by omega
        simpa [add4,old,congrN,congrJ,show k≠0 by omega] using (pair lt kh).2

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

private theorem old_agree {a : ℕ → ℕ} {N s M i : ℕ} (h : i < N) :
    add4 a N s M i=a i := by simp [add4,h]

private theorem high {a : ℕ → ℕ} {N s M i : ℕ} (lo : N ≤ i) (hi : i < N+4)
    (M2 : 1 < M) (h : M^3 < s) : M ≤ add4 a N s M i ∧ add4 a N s M i ≤ s := by
  have diff : i-N ≤ 3 := by omega
  simp only [add4,if_neg (by omega : ¬i < N),val4]
  split
  · have : M ≤ M^3 := le_self_pow (by omega) (by decide)
    omega
  · exact ⟨le_self_pow (by omega) (by assumption),(Nat.pow_le_pow_right (by omega) diff).trans h.le⟩

private theorem div_recent {a : ℕ → ℕ} {N s M j p : ℕ} (lo : N < j) (hi : j < N+4)
    (div : p ∣ M) : p ∣ add4 a N s M j := by
  simp only [add4,if_neg (by omega : ¬ j < N),val4,if_neg (by omega : j-N ≠ 0)]
  exact div.trans (dvd_pow_self _ (by omega))

theorem insert_at_eight {a : ℕ → ℕ} (ha : Valid a) (one : a 0=1)
    {N m : ℕ} (n4 : 4 ≤ N) (aligned : N%4=0) (mp : 0 < m) (absent : ∀ i < N, a i ≠ m) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ i < N, b i=a i) ∧ b (N+8)=m := by
  let S := ∑ i : Fin N, a i.val
  have bound (i : ℕ) (hi : i < N) : a i ≤ S :=
    Finset.single_le_sum (f := fun k : Fin N => a k.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,hi⟩ : Fin N))
  obtain ⟨p,plarge,pr⟩ := Nat.exists_infinite_primes (S+m+2)
  have pm : m < p := by omega
  have dp : ¬ p∣m := fun d => (Nat.not_le_of_gt pm) (Nat.le_of_dvd mp d)
  let P := ∏ i : Fin N, a i.val
  have Ppos : 0 < P := Finset.prod_pos (fun i _ => ha.2.1 i.val)
  let M := p*P
  have pM : p ≤ M := Nat.le_mul_of_pos_right p Ppos
  have M2 : 1 < M := lt_of_lt_of_le pr.one_lt pM
  have largeM (i : ℕ) (hi : i < N) : a i < M := by have := bound i hi; omega
  have connect (i : ℕ) (hi : i < N) (near : N ≤ i+3) : ¬ (a i).Coprime M := by
    have ai : 1 < a i := by
      have pos := ha.2.1 i
      have ne : a i ≠ 1 := fun e => (by omega : i ≠ 0) (ha.1 (e.trans one.symm))
      omega
    have d : a i ∣ P := Finset.dvd_prod_of_mem (fun i : Fin N => a i.val) (Finset.mem_univ (⟨i,hi⟩ : Fin N))
    exact Nat.not_coprime_of_dvd_of_dvd ai dvd_rfl (d.trans (dvd_mul_left _ _))
  obtain ⟨s,hs,sp⟩ := Nat.exists_infinite_primes (M^3+1)
  let b := add4 a N s M
  have sb : Prefix b (N+4) := bridge (prefix_of_valid ha one N) aligned M2 sp (by omega) largeM connect
  let R := p^(s+1)
  have rs : s+1 < R := Nat.lt_pow_self pr.one_lt
  have r2 : 1 < R := by omega
  have dR : p ∣ R := dvd_pow_self _ (by omega)
  have rbound (j : ℕ) (hj : j < N+4) : b j < R := by
    by_cases old : j < N
    · have e : b j=a j := old_agree old
      have := largeM j old
      have : M ≤ M^3 := le_self_pow (by omega) (by decide)
      omega
    · have hb : b j ≤ s := (high (by omega : N ≤ j) hj M2 (by omega : M^3 < s)).2
      omega
  have rc (j : ℕ) (hj : j < N+4) (near : N+4 ≤ j+3) : ¬ (b j).Coprime R := by
    have d : p ∣ b j := div_recent (by omega) hj (dvd_mul_right _ _)
    exact Nat.not_coprime_of_dvd_of_dvd pr.one_lt d dR
  obtain ⟨t,ht,tp⟩ := Nat.exists_infinite_primes (R^3+1)
  let c := add4 b (N+4) t R
  have cp : Prefix c (N+8) := by
    exact bridge sb (by omega) r2 tp (by omega) rbound rc
  let v := fun i => if i < N+8 then c i else m
  have early (i : ℕ) (hi : i < N) : c i=a i := (old_agree (by omega : i < N+4)).trans (old_agree hi)
  have last : Candidate (N+8) (fun i => c i.val) m := by
    refine ⟨mp,?_,?_⟩
    · intro i
      change c i.val ≠ m
      by_cases old : i.val < N
      · rw [early _ old]; exact absent _ old
      by_cases mid : i.val < N+4
      · have eq : c i.val=b i.val := old_agree mid
        have lo : M ≤ b i.val := (high (by omega : N ≤ i.val) mid M2 (by omega : M^3 < s)).1
        omega
      · have lo : R ≤ c i.val := (high (by omega : N+4 ≤ i.val) i.isLt r2 (by omega : R^3 < t)).1
        have : M ≤ M^3 := le_self_pow (by omega) (by decide)
        omega
    · intro i near
      have lo : N+4 < i.val := by omega
      have val : c i.val=R^(i.val-(N+4)) := by simp [c,add4,val4,show ¬ i.val < N+4 by omega,show i.val-(N+4) ≠ 0 by omega]
      change (c i.val).Coprime m ↔ i.val%4=0 ∨ (N+8)%4=0
      simp only [show (N+8)%4=0 by omega,or_true,iff_true,val,R,Nat.coprime_pow_left_iff (by omega : 0 < i.val-(N+4)),Nat.coprime_pow_left_iff (by omega : 0 < s+1)]
      exact pr.coprime_iff_not_dvd.mpr dp
  have vp : Prefix v (N+9) := by
    intro j hj
    by_cases small : j < N+8
    · have prev : (fun i : Fin j => v i.val)=(fun i : Fin j => c i.val) := by
        funext i; simp [v,i.isLt.trans small]
      rw [prev,show v j=c j by simp [v,small]]; exact cp j small
    · have eq : j=N+8 := by omega
      subst j
      have prev : (fun i : Fin (N+8) => v i.val)=(fun i : Fin (N+8) => c i.val) := by
        funext i; simp [v,i.isLt]
      rw [prev,show v (N+8)=m by simp [v]]; exact last
  obtain ⟨out,good,ag⟩ := prefix_extends (by omega) vp
  refine ⟨out,good,fun i hi => ?_,?_⟩
  · rw [ag i (by omega),show v i=c i by simp [v,show i < N+8 by omega],early _ hi]
  · rw [ag _ (by omega)]; simp [v]

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

private def Row := {a : ℕ → ℕ // Valid a ∧ a 0=1}
private def lengthAt (t k : ℕ) : ℕ := 4*(t+3*k+1)

private theorem row_next (a : Row) (t n : ℕ) :
    ∃ b : Row, (∀ i < lengthAt t n, b.val i=a.val i) ∧
      ∃ i < lengthAt t (n+1), b.val i=n+1 := by
  let N := lengthAt t n
  have step : lengthAt t (n+1)=N+12 := by dsimp [N,lengthAt]; omega
  by_cases old : ∃ i < N, a.val i=n+1
  · obtain ⟨i,hi,e⟩ := old
    exact ⟨a,fun _ _ => rfl,i,by rw [step]; omega,e⟩
  · push_neg at old
    have four : 4 ≤ N := by dsimp [N,lengthAt]; omega
    obtain ⟨b,hb,ag,hm⟩ := insert_at_eight a.property.1 a.property.2 four
      (by dsimp [N,lengthAt]; omega) (by omega : 0 < n+1) old
    exact ⟨⟨b,hb,(ag 0 (by omega)).trans a.property.2⟩,ag,N+8,by rw [step]; omega,hm⟩

private noncomputable def rows (a : Row) (t : ℕ) : ℕ → Row
  | 0 => a
  | n+1 => (row_next (rows a t n) t n).choose

theorem dense_permutations {a : ℕ → ℕ} (ha : Valid a) (one : a 0=1) (t : ℕ) :
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ i < 4*(t+1), b i=a i) ∧
      ∀ m, 0 < m → ∃ i < 4*(t+3*m+1), b i=m := by
  let u : Row := ⟨a,ha,one⟩
  let R := rows u t
  have ext (n : ℕ) : (∀ i < lengthAt t n, (R (n+1)).val i=(R n).val i) ∧
      ∃ i < lengthAt t (n+1), (R (n+1)).val i=n+1 := (row_next (R n) t n).choose_spec
  have st {n k i : ℕ} (le : n ≤ k) (hi : i < lengthAt t n) : (R k).val i=(R n).val i := by
    induction k, le using Nat.le_induction with
    | base => rfl
    | succ k le ih =>
      exact ((ext k).1 i (by unfold lengthAt at *; omega)).trans ih
  let b := fun i => (R (i+1)).val i
  have ag (n i : ℕ) (hi : i < lengthAt t n) : b i=(R n).val i := by
    rcases le_total n (i+1) with l|l
    · exact st l hi
    · exact (st l (by unfold lengthAt; omega : i < lengthAt t (i+1))).symm
  have good : Valid b := by
    apply valid_of_selections
    intro n
    have qual := prefix_of_valid (R (n+1)).property.1 (R (n+1)).property.2 (n+1) n (by omega)
    have prev : (fun i : Fin n => b i.val)=(fun i : Fin n => (R (n+1)).val i.val) := by
      funext i; exact ag (n+1) i.val (by unfold lengthAt; have := i.isLt; omega)
    rw [prev, ag (n+1) n (by unfold lengthAt; omega)]; exact qual
  refine ⟨b,good,fun i hi => ag 0 i (by simpa [lengthAt] using hi),?_⟩
  intro m pos
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨i,hi,e⟩ := (ext n).2
  exact ⟨i,hi,(ag (n+1) i hi).trans e⟩

end FourCoprime

namespace FourCoprime
open OMA.S_oeis_a354717

theorem frequent_if_covered (cover : ∀ x, 0 < x → ∃ i, seq i=x) {m : ℕ} (hm : 1 < m)
    (K : ℕ) : ∃ n ≥ K, Available n m := by
  let B := ∑ j : Fin K, seq j.val
  have big : B+1 < m^(B+1) := Nat.lt_pow_self hm
  obtain ⟨i,eq⟩ := cover (m^(B+1)) (pow_pos (by omega) _)
  have late : K ≤ i := by
    by_contra! low
    have bound : seq i ≤ B := Finset.single_le_sum (f := fun j : Fin K => seq j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,low⟩ : Fin K))
    omega
  refine ⟨i,late,fun j hj near => ?_⟩
  have f := (selected i).2.2 ⟨j,hj⟩ near
  change (seq j).Coprime (seq i) ↔ _ at f
  rw [eq,Nat.coprime_pow_right_iff (by omega : 0 < B+1)] at f
  exact f

theorem hits_of_frequent {m : ℕ} (hm : 0 < m) (often : ∀ K, ∃ n ≥ K, Available n m) :
    ∃ i, seq i=m := by
  by_contra! skip
  obtain ⟨N,block⟩ := missing_blocks hm skip
  obtain ⟨n,hn,avail⟩ := often N
  exact block n hn avail

end FourCoprime

namespace OMA.R_oeis_a354717_R1
open FourCoprime OMA.S_oeis_a354717

/-- Every prime has arbitrarily late windows with its coprimality profile. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ K, ∃ n ≥ K, Available n p

/-- The corresponding recurrence for integers with at least two distinct prime divisors. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m=p^e) →
    ∀ K, ∃ n ≥ K, Available n m

theorem necessary (h : type_of% @OMA.S_oeis_a354717.main) : H1 ∧ H2 := by
  obtain ⟨a,ha,cover⟩ := h
  rw [unique ha] at cover
  exact ⟨fun p hp => frequent_if_covered cover hp.one_lt,fun _ hm _ => frequent_if_covered cover hm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354717.main := by
  intro h1 h2
  refine ⟨seq,lexicographically_least,?_⟩
  intro m hm
  by_cases one : m=1
  · exact ⟨0,(show seq 0=1 from start (by decide : 0 < 4)).trans one.symm⟩
  apply hits_of_frequent hm
  by_cases pp : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m=p^e
  · obtain ⟨p,e,hp,he,rfl⟩ := pp
    intro K
    obtain ⟨n,hn,avail⟩ := h1 p hp K
    refine ⟨n,hn,fun j hj near => ?_⟩
    change (seq j).Coprime (p^e) ↔ _
    rw [Nat.coprime_pow_right_iff he]
    exact avail j hj near
  · exact h2 m (by omega) pp

end OMA.R_oeis_a354717_R1
