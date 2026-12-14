import OMAReductions.R_oeis_a267970_R1

/-! Period constraints for the unaccelerated 5x+1 map of A267970, with 1
fixed as in its statement. The positive cycles with least elements 13 and 17
are recorded in https://oeis.org/A393125. The certificates below classify
all possible least elements with at most 256 odd expansions. -/
namespace OMA.R_oeis_a267970_R1_H1_R2
open OMA.S_oeis_a267970
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
/-- For a short closed orbit at its least point, either there is a known
minimum or a smaller value intervenes before the return. -/
private theorem smallMinima (m L : ℕ) (hm : 1 < m) (small : m < 13000) (pos : 0 < L) (len : L ≤ 1024)
    (low : ∀ i, m ≤ T^[i] m) (ret : T^[L] m=m) : m=13 ∨ m=17 := by
  let clear (m x t : ℕ) := (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ prev y => decide (y < m) || (decide (y≠m) && prev (T y))) t) x
  let test (x : ℕ) := decide (x ≤ 1 ∨ x=13 ∨ x=17) || clear x (T x) 1024
  let block (q : ℕ) := (List.range 50).all (fun i => test (q*50+i))
  have allBlocks (q : Fin 260) : block q = true := by
    obtain ⟨q,hq⟩ := q
    change block q = true
    interval_cases q <;> decide +kernel
  have val := (List.all_eq_true.mp (allBlocks ⟨m/50,by omega⟩)) (m%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change test (m/50*50+m%50) = true at val
  rw [Nat.mul_comm (m/50),Nat.div_add_mod] at val
  by_contra! h
  have good : clear m (T m) 1024 = true := by simpa [test,show ¬m ≤ 1 by omega,h.1,h.2] using val
  have avoid (x t : ℕ) (safe : clear m x t=true) (lb : ∀ i,m ≤ T^[i] x)
      (j : ℕ) (hj : j < t) : T^[j] x ≠ m := by
    induction t generalizing x j with
    | zero => omega
    | succ t ih =>
      have ge := lb 0
      simp only [Function.iterate_zero_apply] at ge
      have step : x≠m ∧ clear m (T x) t=true := by
        simpa [clear,show ¬x < m by omega] using safe
      cases j with
      | zero => exact step.1
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact ih (T x) step.2 (fun i => by simpa [Function.iterate_succ_apply] using lb (i+1)) j (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact avoid (T m) 1024 good (fun i => by simpa [Function.iterate_succ_apply] using low (i+1)) j (by omega) (by simpa [Function.iterate_succ_apply] using ret)

/-- Count odd expansions and even halvings along a finite segment whose
initial value is a lower bound for all its iterates. -/
private theorem segment (m : ℕ) (hm : 1 < m) (low : ∀ i, m ≤ T^[i] m) (t : ℕ) :
    ∃ a h : ℕ, a+h=t ∧ a=((Finset.range t).filter (fun j => T^[j] m % 2 ≠ 0)).card ∧
      (5^a*m < 2^h*T^[t] m ∨ (a=0 ∧ m=2^h*T^[t] m)) ∧
      ∀ M : ℕ, 0 < M → M ≤ m → 2^h*M^a*T^[t] m ≤ (5*M+1)^a*m := by
  induction t with
  | zero => exact ⟨0,0,rfl,by simp,Or.inr ⟨rfl,by simp⟩,by simp⟩
  | succ t ih =>
    obtain ⟨a,h,total,count,lo,hi⟩ := ih
    let x := T^[t] m
    have xmin : m ≤ x := low t
    rw [Function.iterate_succ_apply']
    by_cases even : x%2=0
    · have eq : 2*T x=x := by simp [T,even]; omega
      refine ⟨a,h+1,by omega,?_,?_,?_⟩
      · simpa [Finset.range_add_one,Finset.filter_insert,show T^[t] m%2=0 from even] using count
      · change 5^a*m < 2^(h+1)*T x ∨ (a=0 ∧ m=2^(h+1)*T x)
        rwa [pow_succ,mul_assoc,eq]
      · intro M pos small
        change 2^(h+1)*M^a*T x ≤ _
        calc
          _ = 2^h*M^a*(2*T x) := by rw [pow_succ]; ring
          _ ≤ _ := by rw [eq]; exact hi M pos small
    · have eq : T x=5*x+1 := by simp [T,even,show 1 < x by omega]
      refine ⟨a+1,h,by omega,?_,Or.inl ?_,?_⟩
      · have oddr : T^[t] m % 2 = 1 := by change x%2=1; omega
        simp [Finset.range_add_one,Finset.filter_insert,oddr,count]
      · have ge : 5^a*m ≤ 2^h*x := lo.elim (fun h => h.le) (fun ⟨ha,e⟩ => by simpa [ha] using e.le)
        change 5^(a+1)*m < 2^h*T x
        rw [eq,pow_succ]
        calc
          _ = 5*(5^a*m) := by ring
          _ ≤ 5*(2^h*x) := Nat.mul_le_mul_left 5 ge
          _ < _ := by
            have positive : 0 < 2^h := by positivity
            nlinarith
      · intro M pos small
        have step : M*T x ≤ (5*M+1)*x := by rw [eq]; nlinarith [small.trans xmin]
        change 2^h*M^(a+1)*T x ≤ _
        calc
          _ = (2^h*M^a)*(M*T x) := by rw [pow_succ]; ring
          _ ≤ (2^h*M^a)*((5*M+1)*x) := Nat.mul_le_mul_left _ step
          _ = (5*M+1)*(2^h*M^a*x) := by ring
          _ ≤ (5*M+1)*((5*M+1)^a*m) := Nat.mul_le_mul_left _ (hi M pos small)
          _ = _ := by rw [pow_succ]; ring

private theorem cycleBounds {m L : ℕ} (hm : 1 < m) (pos : 0 < L)
    (low : ∀ i, m ≤ T^[i] m) (ret : T^[L] m=m) :
    ∃ a h : ℕ, a+h=L ∧ a=((Finset.range L).filter (fun j => T^[j] m % 2 ≠ 0)).card ∧ 0 < a ∧ 5^a < 2^h ∧ h ≤ 3*a ∧
      ∀ M : ℕ, 0 < M → M ≤ m → 2^h*M^a ≤ (5*M+1)^a := by
  obtain ⟨a,h,total,count,lo,hi⟩ := segment m hm low L
  rw [ret] at lo hi
  have large : 5^a < 2^h := by
    rcases lo with lt | ⟨rfl,eq⟩
    · exact (Nat.mul_lt_mul_right (by omega : 0 < m)).mp lt
    · have hpos : 0 < h := by omega
      have hh := Nat.one_lt_pow (by omega : h≠0) (by decide : 1 < 2)
      nlinarith
  have upper (M : ℕ) (posM : 0 < M) (le : M ≤ m) := le_of_mul_le_mul_right (hi M posM le) (by omega : 0 < m)
  have size : 2^h ≤ 6^a := by simpa using upper 1 (by decide) (by omega)
  have bound : h ≤ 3*a := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^h ≤ 6^a := size
      _ ≤ (2^3)^a := Nat.pow_le_pow_left (by decide) a
      _ = _ := (pow_mul _ _ _).symm
  exact ⟨a,h,total,count,by omega,large,bound,upper⟩

private theorem largeMinimum {m a h : ℕ} (large : 13000 ≤ m) (ha : 0 < a)
    (ratio : 5^a < 2^h) (upper : ∀ M : ℕ, 0 < M → M ≤ m → 2^h*M^a ≤ (5*M+1)^a) :
    256 < a := by
  by_contra! bounded
  have check (i : Fin 257) : i.val=0 ∨
      65001^i.val < 2^((5^i.val).log2+1)*13000^i.val := by
    revert i; decide +kernel
  have gap := (check ⟨a,by omega⟩).resolve_left (show a≠0 by omega)
  have lg : (5^a).log2 < h := by
    by_contra! fail
    have le := (Nat.le_log2 (by positivity : 5^a≠0)).mp fail
    omega
  have compare := Nat.mul_le_mul_right (13000^a) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (5^a).log2+1 ≤ h))
  exact (not_lt_of_ge (upper 13000 (by decide) large)) (gap.trans_le compare)

/-- A positive periodic orbit with a minimum different from 1, 13 and 17 has
at least 257 odd expansions and period at least 854. Counts refer to the
unaccelerated map. The minimum may be any point minimizing its orbit. -/
theorem classifiedCycleMinimum {m L : ℕ} (hm : 1 < m) (pos : 0 < L)
    (low : ∀ i, m ≤ T^[i] m) (ret : T^[L] m = m) :
    m=13 ∨ m=17 ∨ (256 < ((Finset.range L).filter (fun j => T^[j] m % 2 ≠ 0)).card ∧ 854 ≤ L) := by
  obtain ⟨a,h,total,count,pa,ratio,size,upper⟩ := cycleBounds hm pos low ret
  by_cases cap : 256 < a
  · have step : (2:ℕ)^596 < 5^257 := by decide +kernel
    have le : 5^257 ≤ 5^a := Nat.pow_le_pow_right (by decide) cap
    have hl := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((step.trans_le le).trans ratio)
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · have small : m < 13000 := by
      by_contra! lower
      exact cap (largeMinimum lower pa ratio upper)
    rcases smallMinima m L hm small pos (by omega) low ret with eq|eq
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)

/-- If two iterates meet, injectivity of one forward orbit transfers to the
other. The finite meetings below follow @RAMPKORV's desk note 1965324. -/
private theorem meet {s r i j : ℕ} (same : T^[i] s=T^[j] r)
    (inj : Function.Injective (fun k : ℕ => T^[k] r)) :
    Function.Injective (fun k : ℕ => T^[k] s) := by
  intro a b eq
  have swap (k : ℕ) : T^[k+j] r = T^[i] (T^[k] s) := by
    rw [Function.iterate_add_apply,←same,←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
  have equal := inj (show T^[a+j] r = T^[b+j] r from (swap a).trans ((congrArg (T^[i]) eq).trans (swap b).symm))
  omega

/-- No representative enters any of the three known positive cycles.
The desk fixes 1 and uses the unaccelerated map. -/
def H1 : Prop := ∀ s ∈ ([7,21,31] : List ℕ), ∀ i : ℕ, T^[i] s ∉ ([1,13,17] : List ℕ)

/-- At reachable points the only remaining returns to exclude have more
than 256 odd expansions and satisfy the two integer growth inequalities. -/
def H2 : Prop := ∀ s ∈ ([7,21,31] : List ℕ), ∀ i a h : ℕ, let m := T^[i] s
  1 < m → 256 < a → 5^a < 2^h → 2^h*m^a ≤ (5*m+1)^a → T^[a+h] m≠m

theorem representative (known : H1) (long : H2) {s : ℕ} (member : s ∈ [7,21,31]) :
    Function.Injective (fun i : ℕ => T^[i] s) := by
  have s0 : 0 < s := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega
  have positive (i : ℕ) : 0 < T^[i] s := by
    induction i with
    | zero => exact s0
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let x := T^[i] s
      change 0 < T x
      have xpos : 0 < x := ih
      unfold T
      split_ifs <;> omega
  have noRepeat (i j : ℕ) (lt : i < j) (eq : T^[i] s=T^[j] s) : False := by
    let y := T^[i] s
    let L := j-i
    have pos : 0 < L := by dsimp [L]; omega
    have closed : T^[L] y=y := by
      change T^[j-i] (T^[i] s)=T^[i] s
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel lt.le,←eq]
    let orbit := {u : ℕ | ∃ b : ℕ, T^[b] y=u}
    have least := isLeast_csInf (show orbit.Nonempty from ⟨y,0,rfl⟩)
    let m := sInf orbit
    obtain ⟨b,hb⟩ := least.1
    change T^[b] y=m at hb
    have atSeed : T^[b+i] s=m := by rw [Function.iterate_add_apply]; exact hb
    have excluded := known s member (b+i)
    rw [atSeed] at excluded
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at excluded
    have mpos : 0 < m := atSeed ▸ positive (b+i)
    have hm : 1 < m := by omega
    have low (j : ℕ) : m ≤ T^[j] m := least.2 ⟨j+b,by rw [Function.iterate_add_apply,hb]⟩
    have ret : T^[L] m=m := by
      rw [←hb,←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,closed]
    obtain ⟨a,h,total,count,pa,ratio,size,upper⟩ := cycleBounds hm pos low ret
    rcases classifiedCycleMinimum hm pos low ret with tiny|tiny|big
    · exact excluded.2.1 tiny
    · exact excluded.2.2 tiny
    · have impossible := long s member (b+i) a h
      rw [atSeed] at impossible
      exact impossible hm (by omega) ratio (upper m mpos le_rfl) (total ▸ ret)
  intro i j eq
  rcases lt_trichotomy i j with l|e|g
  · exact (noRepeat i j l eq).elim
  · exact e
  · exact (noRepeat j i g eq.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a267970_R1.H1 := by
  intro known long n mem
  have cases : n=7 ∨ n=9 ∨ n=11 ∨ n=14 ∨ n=18 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=25 := by
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact representative known long (by decide)
  · exact meet (i:=0) (j:=3) (by decide +kernel) (representative known long (s:=7) (by decide))
  · exact meet (i:=4) (j:=0) (by decide +kernel) (representative known long (s:=7) (by decide))
  · exact meet (i:=1) (j:=0) (by decide +kernel) (representative known long (s:=7) (by decide))
  · exact meet (i:=0) (j:=2) (by decide +kernel) (representative known long (s:=7) (by decide))
  · exact representative known long (by decide)
  · exact meet (i:=5) (j:=0) (by decide +kernel) (representative known long (s:=7) (by decide))
  · exact meet (i:=0) (j:=5) (by decide +kernel) (representative known long (s:=7) (by decide))
  · exact meet (i:=13) (j:=0) (by decide +kernel) (representative known long (s:=31) (by decide))

end OMA.R_oeis_a267970_R1_H1_R2
