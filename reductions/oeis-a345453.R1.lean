import OMAStatements.S_oeis_a345453

/-!
# Location of the mode and the fast tail of optimist sorting

Encode each input that sorts in k steps by k distinct ordered pivot homes
and the first fixation times of the other n-k positions. From the identity,
the active positions and pivot home reverse each catalogue rotation, so the
record determines the original permutation. Consequently
T(n,k) (n-k)! ≤ n! (k+1)^(n-k). Strict support decrease gives termination
within n-1 moves for n>0, hence every row sums to n!. For n≥15, every
most frequent duration is at least floor((n+1)/5). For 4(s+1)≤n-s the
probability of sorting in at most s moves is at most 4(3/4)^(n-s).

The two remaining statements ask for nondecrease before that lower
bound and absence of valleys on the suffix. Both are necessary for
unimodality and together they suffice.

Source: OEIS A345453. Registered catalogue statement by @romechenko.
Earlier desk notes by @i-kacba and @nijv explored finite distributions
through cyclic classes and derangements. The encoding works for all n.
-/

namespace OptimistCodes

/-- Ordered homes of the k pivots and fixation times of all other letters. -/
private abbrev Record (n k : ℕ) := Σ p : Fin k ↪ Fin n, ((Set.range p)ᶜ : Set (Fin n)) → Fin (k+1)

theorem card_record (n k : ℕ) : Fintype.card (Record n k)=n.descFactorial k*(k+1)^(n-k) := by
  classical
  unfold Record
  simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_compl_set,Fintype.card_range,
    Fintype.card_fin,Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,smul_eq_mul]

/-- An injective record encoding bounds a k-step level set exactly. -/
theorem count_level {n k : ℕ} {A : Type*} [Fintype A] (hkn : k≤n)
    (record : A → Record n k) (injective : Function.Injective record) :
    Fintype.card A*(n-k).factorial ≤ n.factorial*(k+1)^(n-k) := by
  have h := Fintype.card_le_of_injective _ injective
  rw [card_record] at h
  calc
    _ ≤ (n.descFactorial k*(k+1)^(n-k))*(n-k).factorial := Nat.mul_le_mul_right _ h
    _ = n.factorial*(k+1)^(n-k) := by
      rw [mul_right_comm, mul_comm (n.descFactorial k), Nat.factorial_mul_descFactorial hkn]

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

private def positions {n : ℕ} (p : Fin n → Fin n) := (List.finRange n).filter fun i => p i != i

theorem mem_positions {n : ℕ} {p : Fin n → Fin n} {i : Fin n} : i ∈ positions p ↔ p i≠i := by
  simp [positions]

theorem positions_nodup {n : ℕ} (p : Fin n → Fin n) : (positions p).Nodup :=
  (List.nodup_finRange n).filter _

theorem reverse_index (i s L : ℕ) (hi : i<L) (hs : s≤L) : ((i+s)%L+L-s)%L=i := by
  by_cases h : i+s<L
  · rw [Nat.mod_eq_of_lt h]; have he : i+s+L-s=i+L := by omega
    simp [he,Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (show L ≤ i + s by omega),Nat.mod_eq_of_lt (show i + s - L < L by omega)]
    have he : i+s-L+L-s=i := by omega
    simpa only [he,Nat.mod_eq_of_lt hi]

theorem rotated_read {n : ℕ} (p : Fin n → Fin n) (first : Fin n)
    (hf : (positions p).head?=some first) (i : Fin (positions p).length) :
    let A := positions p
    let s := A.idxOf (p first)
    let j : Fin A.length := ⟨(i.val+s)%A.length,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    step p (A.get j) = p (A.get i) := by
  dsimp only
  let A := positions p
  let s := A.idxOf (p first)
  have hs : s≤A.length := List.idxOf_le_length
  have pos : 0<A.length := Nat.zero_lt_of_lt i.isLt
  let j : Fin A.length := ⟨(i.val+s)%A.length,Nat.mod_lt _ pos⟩
  change step p (A.get j) = p (A.get i)
  have ne : p (A.get j)≠A.get j := mem_positions.mp (List.get_mem _ _)
  change (match A.head? with
    | none => p
    | some b => fun u => if p u=u then u else (A.map p).getD ((A.idxOf u+A.length-A.idxOf (p b))%A.length) (p u))
      (A.get j) = _
  change A.head?=some first at hf
  rw [hf]
  simp only [if_neg ne]
  have idx : A.idxOf (A.get j)=j.val := List.get_idxOf (positions_nodup p) j
  rw [idx,show (j.val+A.length-A.idxOf (p first))%A.length=i.val from reverse_index _ _ _ i.isLt hs]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.isLt),List.getElem_map]
  rfl

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

theorem read_in_list {n : ℕ} (p : Fin n → Fin n) (A : List (Fin n))
    (hA : positions p=A) (first pivot : Fin n) (hf : A.head?=some first)
    (hp : p first=pivot) (i : Fin A.length) :
    let j : Fin A.length := ⟨(i.val+A.idxOf pivot)%A.length,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    step p (A.get j)=p (A.get i) := by
  subst A; subst pivot; exact rotated_read p first hf i

theorem recover_step {n : ℕ} {p q : Fin n → Fin n}
    (act : positions p=positions q)
    (pivot : ∀ first, (positions p).head?=some first → p first=q first)
    (next : step p=step q) : p=q := by
  funext i
  by_cases hi : p i=i
  · have hq : q i=i := by
      by_contra hn
      have mem := mem_positions.mpr hn
      rw [←act] at mem
      exact (mem_positions.mp mem) hi
    exact hi.trans hq.symm
  let A := positions p
  have hA : i∈A := mem_positions.mpr hi
  have nonempty : A≠[] := by intro hem; simpa [hem] using hA
  let first := A.head nonempty
  have hf : A.head?=some first := List.head?_eq_some_head nonempty
  let j : Fin A.length := ⟨A.idxOf i,List.idxOf_lt_length_iff.mpr hA⟩
  have h1 := read_in_list p A rfl first (p first) hf rfl j
  have h2 := read_in_list q A act.symm first (p first) hf (pivot first hf).symm j
  have index : A.get j=i := List.idxOf_get j.isLt
  rw [next] at h1
  simpa only [index] using h1.symm.trans h2

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

theorem stays_fixed {n : ℕ} {p : Fin n → Fin n} (a : Fin n) (ha : p a=a) : step p a=a := by
  cases hh : ((List.finRange n).filter fun i => p i != i).head? <;> simp [step,hh,ha]

theorem step_surjective {n : ℕ} {p : Fin n → Fin n} (hp : Function.Surjective p) :
    Function.Surjective (step p) := by
  intro y
  obtain ⟨i,rfl⟩ := hp y
  by_cases hi : p i=i
  · exact ⟨i,(stays_fixed i hi).trans hi.symm⟩
  let A := positions p
  have mem : i∈A := mem_positions.mpr hi
  have ne : A≠[] := by intro he; simp [he] at mem
  let f := A.head ne
  let j : Fin A.length := ⟨A.idxOf i,List.idxOf_lt_length_iff.mpr mem⟩
  have h := read_in_list p A rfl f (p f) (List.head?_eq_some_head ne) rfl j
  exact ⟨_,by simpa only [show A.get j=i from List.idxOf_get j.isLt] using h⟩

theorem new_pivot_fixed {n : ℕ} {p : Fin n → Fin n} (hp : Function.Injective p)
    (f : Fin n) (hf : (positions p).head?=some f) : p (p f)≠p f ∧ step p (p f)=p f := by
  let A := positions p
  have hm : f∈A := List.mem_of_mem_head? hf
  have hdiff : p f≠f := mem_positions.mp hm
  have moved : p (p f)≠p f := fun eq => hdiff (hp eq)
  have mem : p f ∈ A := mem_positions.mpr moved
  have pos : 0<A.length := List.length_pos_of_mem mem
  let i : Fin A.length := ⟨0,pos⟩
  have head0 {α : Type} (xs : List α) (a : α) (l : 0<xs.length) (h : xs.head?=some a) :
      xs.get ⟨0,l⟩=a := by cases xs <;> simp_all
  have at0 : A.get i=f := head0 A f pos hf
  have h := read_in_list p A rfl f (p f) hf rfl i
  have lt := List.idxOf_lt_length_iff.mpr mem
  have j : (i.val+A.idxOf (p f))%A.length=A.idxOf (p f) := by simp [i,Nat.mod_eq_of_lt lt]
  let k : Fin A.length := ⟨(i.val+A.idxOf (p f))%A.length,Nat.mod_lt _ pos⟩
  have eqk : k=⟨A.idxOf (p f),lt⟩ := Fin.ext j
  change step p (A.get k)=p (A.get i) at h
  rw [eqk,List.idxOf_get lt,at0] at h
  exact ⟨moved,h⟩

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

private abbrev Level (n k : ℕ) :=
  {p : Equiv.Perm (Fin n) // IsLeast {j : ℕ | (step^[j]) (fun i => p i) = id} k}

private def stage {n k : ℕ} (p : Level n k) (j : ℕ) : Fin n → Fin n := (step^[j]) (fun i => p.val i)

theorem stage_succ {n k : ℕ} (p : Level n k) (j : ℕ) : stage p (j+1)=step (stage p j) :=
  Function.iterate_succ_apply' _ _ _

theorem stage_end {n k : ℕ} (p : Level n k) : stage p k=id := p.property.1

theorem stage_surj {n k : ℕ} (p : Level n k) (j : ℕ) : Function.Surjective (stage p j) := by
  induction j with
  | zero => exact p.val.surjective
  | succ j ih => rw [stage_succ]; exact step_surjective ih

theorem still_fixed {n k : ℕ} (p : Level n k) (i : Fin n) {t j : ℕ}
    (h : stage p t i=i) (hj : t≤j) : stage p j i=i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction a with
  | zero => exact h
  | succ a ih => exact (stage_succ p (t+a)) ▸ stays_fixed i ih

theorem time_exists {n k : ℕ} (p : Level n k) (i : Fin n) : ∃ t : ℕ, stage p t i=i :=
  ⟨k,congrFun (stage_end p) i⟩

private noncomputable def time {n k : ℕ} (p : Level n k) (i : Fin n) := Nat.find (time_exists p i)

theorem time_iff {n k : ℕ} (p : Level n k) (i : Fin n) (j : ℕ) :
    time p i ≤ j ↔ stage p j i=i :=
  ⟨still_fixed p i (Nat.find_spec (time_exists p i)),Nat.find_min' (time_exists p i)⟩

theorem time_le {n k : ℕ} (p : Level n k) (i : Fin n) : time p i≤k :=
  (time_iff p i k).mpr (congrFun (stage_end p) i)

theorem active_nonempty {n k : ℕ} (p : Level n k) (j : Fin k) : positions (stage p j)≠[] := by
  intro emp
  have h : stage p j=id := by
    funext i
    by_contra hn
    have mem := mem_positions.mpr hn
    rw [emp] at mem
    exact List.not_mem_nil mem
  exact (Nat.not_le_of_lt j.isLt) (p.property.2 h)

private def front {n k : ℕ} (p : Level n k) (j : Fin k) :=
  (positions (stage p j)).head (active_nonempty p j)

private def home {n k : ℕ} (p : Level n k) (j : Fin k) := stage p j (front p j)

theorem time_home {n k : ℕ} (p : Level n k) (j : Fin k) : time p (home p j)=j.val+1 := by
  have inj := Finite.injective_iff_surjective.mpr (stage_surj p j)
  have pair := new_pivot_fixed inj (front p j) (List.head?_eq_some_head (active_nonempty p j))
  have after : stage p (j.val+1) (home p j)=home p j := (stage_succ p j) ▸ pair.2
  have before : ¬ time p (home p j) ≤ j := fun h => pair.1 ((time_iff p _ _).mp h)
  have upper := (time_iff p _ _).mpr after
  omega

private def pivots {n k : ℕ} (p : Level n k) : Fin k ↪ Fin n where
  toFun := home p
  inj' := by
    intro i j eq
    have h := congrArg (time p) eq
    rw [time_home,time_home] at h
    exact Fin.ext (by omega)

private noncomputable def encode {n k : ℕ} (p : Level n k) : Record n k :=
  ⟨pivots p,fun i => ⟨time p i.val,Nat.lt_succ_of_le (time_le p i.val)⟩⟩

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

private noncomputable def readTime {n k : ℕ} (r : Record n k) (i : Fin n) : ℕ := by
  classical
  exact if h : i∈Set.range r.1 then (Classical.choose h).val+1 else (r.2 ⟨i,h⟩).val

theorem decode_time {n k : ℕ} (p : Level n k) (i : Fin n) : readTime (encode p) i = time p i := by
  classical
  unfold readTime
  split
  next h =>
    have h1 := Classical.choose_spec h
    change home p (Classical.choose h)=i at h1
    exact (time_home p _).symm.trans (congrArg (time p) h1)
  next _ => rfl

theorem encode_injective (n k : ℕ) : Function.Injective (@encode n k) := by
  intro p q eq
  have t (i : Fin n) : time p i = time q i := by rw [←decode_time p,eq,decode_time]
  have fixed (j : ℕ) (i : Fin n) : stage p j i=i ↔ stage q j i=i := by
    rw [←time_iff,←time_iff,t]
  have act (j : ℕ) : positions (stage p j)=positions (stage q j) := by
    unfold positions
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simpa using not_congr (fixed j i)
  have homes (j : Fin k) : home p j=home q j := congrArg (fun r : Record n k => r.1 j) eq
  have same (d : ℕ) : ∀ j, j+d=k → stage p j=stage q j := by
    induction d with
    | zero =>
      intro j hj
      have ej : j=k := by omega
      rw [ej,stage_end,stage_end]
    | succ d ih =>
      intro j hj
      let idx : Fin k := ⟨j,by omega⟩
      apply recover_step (act j) _ (by simpa only [stage_succ] using ih (j+1) (by omega))
      intro f hf
      have P : front p idx=f := Option.some.inj ((List.head?_eq_some_head (active_nonempty p idx)).symm.trans hf)
      have Q : front q idx=f := by
        apply Option.some.inj
        calc
          some (front q idx)=(positions (stage q j)).head? := (List.head?_eq_some_head (active_nonempty q idx)).symm
          _=(positions (stage p j)).head? := by rw [act]
          _=some f := hf
      have h := homes idx
      simpa only [home,P,Q] using h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact congrFun (same k 0 (by omega)) i

/-- The exact catalogue count of inputs with sorting time k obeys the record bound. -/
theorem catalogue_bound (n k : ℕ) (hk : k≤n) :
    count n k*(n-k).factorial ≤ n.factorial*(k+1)^(n-k) := by
  classical
  have card : Fintype.card (Level n k)=count n k := by
    unfold Level count
    rw [Fintype.card_subtype]
  rw [←card]
  exact count_level hk encode (encode_injective n k)

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

private def moved {n : ℕ} (f : Fin n → Fin n) := Finset.univ.filter fun i => f i ≠ i

private theorem halt {n : ℕ} (f : Fin n → Fin n) (hf : Function.Surjective f) :
    ∃ j : ℕ, (step^[j]) f = id ∧ (j = 0 ∨ j < (moved f).card) := by
  classical
  by_cases hi : f = id
  · exact ⟨0,hi,Or.inl rfl⟩
  have active : positions f ≠ [] := by
    intro h
    apply hi
    funext i
    by_contra hm
    have m := mem_positions.mpr hm
    rw [h] at m
    exact List.not_mem_nil m
  let u := (positions f).head active
  have hu : f u ≠ u := mem_positions.mp (List.head_mem active)
  have pivot := new_pivot_fixed (Finite.injective_iff_surjective.mpr hf) u
    (List.head?_eq_some_head active)
  have lower : 1 < (moved f).card := Finset.one_lt_card.mpr
    ⟨u,by simpa [moved] using hu, f u,by simpa [moved] using pivot.1, Ne.symm hu⟩
  have dec : (moved (step f)).card < (moved f).card := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
    · intro i hi
      simp only [moved,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      exact fun eq => hi (stays_fixed i eq)
    · exact ⟨f u,by simpa [moved] using pivot.1,by simp [moved,pivot.2]⟩
  obtain ⟨j,hj,hlt⟩ := halt (step f) (step_surjective hf)
  refine ⟨j+1,?_,Or.inr (by omega)⟩
  simpa only [Function.iterate_succ_apply] using hj
termination_by (moved f).card

private def hits {n : ℕ} (p : Equiv.Perm (Fin n)) (j : ℕ) :=
  (step^[j]) (fun i => p i) = id

private theorem hit_exists {n : ℕ} (p : Equiv.Perm (Fin n)) : ∃ j, hits p j := by
  obtain ⟨j,h,_⟩ := halt _ p.surjective
  exact ⟨j,h⟩

private noncomputable def duration {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := by
  classical exact Nat.find (hit_exists p)

private theorem duration_least {n : ℕ} (p : Equiv.Perm (Fin n)) :
    IsLeast {j | hits p j} (duration p) := by
  classical exact ⟨Nat.find_spec (hit_exists p), fun _ hj => Nat.find_min' _ hj⟩

private theorem duration_lt {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) : duration p < n := by
  obtain ⟨j,h,hj⟩ := halt _ p.surjective
  have h1 := (duration_least p).2 (show hits p j from h)
  have h2 : (moved (fun i => p i)).card ≤ n := by simpa using Finset.card_le_univ (moved (fun i => p i))
  change j = 0 ∨ j < (moved (fun i => p i)).card at hj
  omega

theorem rowsum (n : ℕ) (hn : 0 < n) : ∑ k ∈ Finset.range n, count n k = n.factorial := by
  classical
  have fiber (k : ℕ) : count n k =
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) => duration p = k).card := by
    unfold count
    congr 1
    apply Finset.filter_congr
    intro p _
    exact ⟨fun h => (duration_least p).unique h,fun h => h ▸ duration_least p⟩
  simp_rw [fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have all : ∀ p : Equiv.Perm (Fin n), duration p ∈ Finset.range n := fun p =>
    Finset.mem_range.mpr (duration_lt hn p)
  simp [all,Fintype.card_perm]

theorem mode_bound {n k : ℕ} (hn : 0 < n) (hk : k < n)
    (hmax : ∀ j < n, count n j ≤ count n k) :
    (n-k).factorial ≤ n*(k+1)^(n-k) := by
  have avg : n.factorial ≤ n*count n k := calc
    _ = ∑ j ∈ Finset.range n, count n j := (rowsum n hn).symm
    _ ≤ ∑ _j ∈ Finset.range n, count n k := Finset.sum_le_sum fun j hj => hmax j (Finset.mem_range.mp hj)
    _ = _ := by simp
  have h := catalogue_bound n k hk.le
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  calc
    _ ≤ n*count n k*(n-k).factorial := Nat.mul_le_mul_right _ avg
    _ = n*(count n k*(n-k).factorial) := by ring
    _ ≤ n*(n.factorial*(k+1)^(n-k)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

private theorem power_bound (a m : ℕ) (h : 4*a ≤ m) :
    4^m*a^m ≤ 3^m*m.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (x := 4*(a : ℝ)) (by positivity) m
  have h2 : Real.exp (4*(a : ℝ)) ≤ (3 : ℝ)^m := calc
    _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast h)
    _ = Real.exp 1 ^ m := by simpa using Real.exp_nat_mul 1 m
    _ ≤ 3 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h3 := (div_le_iff₀ (show 0 < (m.factorial : ℝ) by exact_mod_cast Nat.factorial_pos _)).mp
    (h1.trans h2)
  rw [mul_pow] at h3
  exact_mod_cast h3

/-- In the fast tail, each exact-time event has probability at most (3/4)^(n-k). -/
theorem exponential_tail (n k : ℕ) (h : 4*(k+1) ≤ n-k) :
    count n k * 4^(n-k) ≤ n.factorial * 3^(n-k) := by
  let m := n-k
  have A := catalogue_bound n k (by omega)
  have B := power_bound (k+1) m h
  change count n k * m.factorial ≤ n.factorial*(k+1)^m at A
  change count n k * 4^m ≤ n.factorial * 3^m
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos m)
  calc
    _ = (count n k * m.factorial)*4^m := by ring
    _ ≤ (n.factorial*(k+1)^m)*4^m := Nat.mul_le_mul_right _ A
    _ = n.factorial*(4^m*(k+1)^m) := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left n.factorial B

private theorem powers_separate (m : ℕ) (hm : 12 ≤ m) : 2*m*3^m < 4^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ,pow_succ]
    have h : 2*(m+1)*3 ≤ 2*m*4 := by omega
    calc
      _ = (2*(m+1)*3)*3^m := by ring
      _ ≤ (2*m*4)*3^m := Nat.mul_le_mul_right _ h
      _ = (2*m*3^m)*4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- All global modes of row n lie at or after floor((n+1)/5) once n≥15. -/
theorem mode_location {n k : ℕ} (hn : 15 ≤ n) (hk : k < n)
    (hmax : ∀ j < n, count n j ≤ count n k) : (n+1)/5 ≤ k := by
  by_contra! h
  let m := n-k
  have fast : 4*(k+1) ≤ m := by dsimp [m]; omega
  have hm : 12 ≤ m := by dsimp [m]; omega
  have hn2 : n ≤ 2*m := by dsimp [m]; omega
  have P := powers_separate m hm
  have B := power_bound (k+1) m fast
  have F := mode_bound (by omega : 0<n) hk hmax
  change m.factorial ≤ n*(k+1)^m at F
  have impossible : 4^m*m.factorial < 4^m*m.factorial := calc
    _ ≤ 4^m*(n*(k+1)^m) := Nat.mul_le_mul_left _ F
    _ = n*(4^m*(k+1)^m) := by ring
    _ ≤ n*(3^m*m.factorial) := Nat.mul_le_mul_left _ B
    _ = (n*3^m)*m.factorial := by ring
    _ ≤ (2*m*3^m)*m.factorial := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn2)
    _ < _ := Nat.mul_lt_mul_of_pos_right P (Nat.factorial_pos _)
  exact (Nat.lt_irrefl _) impossible

end OptimistCodes

namespace OptimistCodes
open OMA.S_oeis_a345453

private theorem fraction_le (n k : ℕ) (h : 4*(k+1) ≤ n-k) :
    (count n k : ℝ) / n.factorial ≤ (3/4 : ℝ)^(n-k) := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : 0 < (4 : ℝ)^(n-k) := by positivity
  rw [div_pow, div_le_div_iff₀ hn h4, mul_comm ((3:ℝ)^_)]
  exact_mod_cast exponential_tail n k h

/-- For a uniform permutation, the probability of sorting in at most s steps decays exponentially. -/
theorem cumulative_tail (n s : ℕ) (h : 4*(s+1) ≤ n-s) :
    (∑ k ∈ Finset.range (s+1), (count n k : ℝ) / n.factorial) ≤ 4*(3/4 : ℝ)^(n-s) := by
  induction s with
  | zero =>
    simpa using (fraction_le n 0 h).trans
      (show (3/4:ℝ)^(n-0) ≤ 4*(3/4:ℝ)^(n-0) by have := pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (n-0); linarith)
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have prior := ih (by omega)
    have last := fraction_le n (s+1) h
    rw [show n-s = (n-(s+1))+1 by omega,pow_succ] at prior
    linarith

end OptimistCodes

namespace OMA.R_oeis_a345453_R1
open OMA.S_oeis_a345453 OptimistCodes

private def cutoff (n : ℕ) : ℕ := if 15 ≤ n then (n+1)/5 else 0

private theorem local_to_interval (f : ℕ → ℕ) (a b : ℕ) (h : a ≤ b)
    (next : ∀ j, a ≤ j → j < b → f j ≤ f (j+1)) : f a ≤ f b := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (ih (fun j hj hj' => next j hj (by omega))).trans (next b hb (by omega))

private theorem local_to_interval_rev (f : ℕ → ℕ) (a b : ℕ) (h : a ≤ b)
    (next : ∀ j, a ≤ j → j < b → f (j+1) ≤ f j) : f b ≤ f a := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (next b hb (by omega)).trans (ih (fun j hj hj' => next j hj (by omega)))

/-- The initial segment before the certified lower bound on the mode is nondecreasing. -/
def H1 : Prop := ∀ n k : ℕ, 15 ≤ n → k < (n+1)/5 → count n k ≤ count n (k+1)

/-- On the remaining suffix, no entry lies strictly below both of its flanking entries. -/
def H2 : Prop := ∀ n i j t : ℕ, (if 15 ≤ n then (n+1)/5 else 0) ≤ i →
  i ≤ j → j ≤ t → t < n → min (count n i) (count n t) ≤ count n j

theorem necessary (U : type_of% @OMA.S_oeis_a345453.main) : H1 ∧ H2 := by
  constructor
  · intro n k hn hk
    obtain ⟨p,hp,L,R⟩ := U n (by omega)
    have maxp (t : ℕ) (ht : t < n) : count n t ≤ count n p := by
      obtain h | h := le_total t p
      · exact local_to_interval _ _ _ h (fun j _ hj => L j hj)
      · exact local_to_interval_rev _ _ _ h (fun j hj hj' => R j hj (by omega))
    exact L k (lt_of_lt_of_le hk (mode_location hn hp maxp))
  · intro n i j t _ hij hjt ht
    obtain ⟨p,_,L,R⟩ := U n (by omega)
    obtain h | h := le_total j p
    · exact (min_le_left _ _).trans (local_to_interval _ _ _ hij (fun a _ ha => L a (by omega)))
    · exact (min_le_right _ _).trans (local_to_interval_rev _ _ _ hjt (fun a ha ha' => R a (by omega) (by omega)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345453.main := by
  intro h1 h2 n hn
  obtain ⟨p,hmem,maxp⟩ := (Finset.range n).exists_max_image (count n)
    (Finset.nonempty_range_iff.mpr (by omega))
  have hp := Finset.mem_range.mp hmem
  have mx (j : ℕ) (hj : j < n) := maxp j (Finset.mem_range.mpr hj)
  have cut : cutoff n ≤ p := by
    by_cases h : 15 ≤ n
    · simpa [cutoff,h] using mode_location h hp mx
    · simp [cutoff,h]
  refine ⟨p,hp,?_,?_⟩
  · intro k hk
    by_cases hc : k < cutoff n
    · have h : 15 ≤ n := by by_contra hn'; simp [cutoff,hn'] at hc
      exact h1 n k h (by simpa [cutoff,h] using hc)
    · have h := h2 n k (k+1) p (by change cutoff n ≤ k; omega) (by omega) (by omega) hp
      rwa [min_eq_left (mx k (by omega))] at h
  · intro k hk ht
    have h := h2 n p k (k+1) cut hk (by omega) ht
    rwa [min_eq_right (mx (k+1) ht)] at h

end OMA.R_oeis_a345453_R1
