import OMAReductions.R_oeis_a356376_R1

/-!
The LORO diagonal as an integer recurrence. Every value from 8 onward
enters one of columns 1, 3 and 5. On the left of the diagonal the column
doubles. On the right it folds back to an odd column. Recording just the
folds eliminates the rows and all intermediate doubling steps.
-/

namespace OMA.R_oeis_a356376_R1_H1_R1

open OMA.S_oeis_a356376

/-- Deletion prevents a second occurrence on the diagonal. -/
def H1 : Prop := Function.Injective d

/-- There is no infinite chain of integer pairs with this exponential
gap law. No arrays or tests at intermediate rows occur in this condition. -/
def H2 : Prop :=
  ¬ ∃ n x : ℕ → ℕ, 4 ≤ n 0 ∧ (x 0 = 1 ∨ x 0 = 3 ∨ x 0 = 5) ∧
    ∀ i, n i < n (i+1) ∧ 7 ≤ x (i+1) ∧ x (i+1) + 3 ≤ 2*n (i+1) ∧
      x (i+1) + x i * 2^(n (i+1) - n i) + 3 = 4*n (i+1)

lemma back (n i : ℕ) :
    row (n+1) i = row n (if i < 2*n then
      if i%2 = 0 then i/2 else 2*n - i/2 else i+1) := by
  rw [row]
  split_ifs <;> rfl

lemma distinct (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => intro a b h; simp [row] at h; exact h
  | succ n ih =>
    intro i j h
    rw [back,back] at h
    have := ih h
    split_ifs at this <;> omega

lemma deleted {n k : ℕ} (lt : n < k) (i : ℕ) : row k i ≠ d n := by
  induction k, lt using Nat.le_induction generalizing i with
  | base =>
    rw [back]
    intro h
    have := distinct n (show row n _ = row n n from h)
    split_ifs at this <;> omega
  | succ k _ ih =>
    rw [back]
    exact ih _

lemma no_repetition : H1 := by
  intro i j h
  rcases lt_trichotomy i j with l|e|l
  · exact (deleted l j h.symm).elim
  · exact e
  exact (deleted l i h).elim

lemma tail_value (n i : ℕ) (h : 2*n ≤ i+2) : row n i = i+n+1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [back, if_neg (by omega), ih _ (by omega)]
    omega

lemma entrance {k u : ℕ} (hk : 4 ≤ k) (hu : u ≤ 2) :
    row k (2*u+1) = 3*k-2-u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [back, if_pos (by omega), if_neg (by omega), tail_value _ _ (by omega)]
  omega

lemma double {n x : ℕ} (h : x < n) : row (n+1) (2*x) = row n x := by
  rw [back, if_pos (by omega), if_pos (by omega), show 2*x/2 = x by omega]

lemma fold {n x : ℕ} (h : n < x) (le : x ≤ 2*n) :
    row (n+1) (4*n+1-2*x) = row n x := by
  rw [back, if_pos (by omega), if_neg (by omega),
    show 2*n - (4*n+1-2*x)/2 = x by omega]

lemma run {n x t : ℕ} (h : ∀ j < t, x * 2^j < n+j) :
    row (n+t) (x * 2^t) = row n x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ 2,← Nat.add_assoc,double (h t (by omega))]
    exact ih fun j hj => h j (by omega)

lemma crossing {n x : ℕ} (hx : 0 < x) (le : x ≤ 2*n) :
    ∃ t : ℕ, (∀ j < t, x * 2^j < n+j) ∧ n+t ≤ x * 2^t ∧ x * 2^t ≤ 2*(n+t) := by
  have ex : ∃ t : ℕ, n+t ≤ x * 2^t := by
    refine ⟨n+1,?_⟩
    have h := Nat.lt_two_pow_self (n := n)
    rw [pow_succ]
    nlinarith
  let t := Nat.find ex
  have prev : ∀ j < t, x * 2^j < n+j := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  refine ⟨t,prev,Nat.find_spec ex,?_⟩
  revert prev
  generalize t = v
  intro prev
  cases v with
  | zero => simpa using le
  | succ j =>
    rw [pow_succ,← mul_assoc]
    have := prev j (by omega)
    omega

lemma straight {k u t : ℕ} (hk : 4 ≤ k) (hu : u ≤ 2)
    (eq : (2*u+1)*2^t = k+t) : d (k+t) = 3*k-2-u := by
  have early : ∀ j < t, (2*u+1)*2^j < k+j := by
    intro j hj
    by_contra! h
    have grow : ∀ r ≥ j, k+r ≤ (2*u+1)*2^r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact h
      | succ r _ ih => rw [pow_succ,← mul_assoc]; omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [pow_succ,← mul_assoc] at eq
    have := grow r (by omega)
    omega
  have := run early
  rw [eq,entrance hk hu] at this
  exact this

lemma eventual (avoid : H2) {k u : ℕ} (hk : 4 ≤ k) (hu : u ≤ 2) :
    ∃ n, d n = 3*k-2-u := by
  classical
  by_contra! miss
  let S := {v : ℕ × ℕ // 4 ≤ v.1 ∧ 0 < v.2 ∧ v.2 + 3 ≤ 2*v.1 ∧
    row v.1 v.2 = 3*k-2-u}
  let first : S := ⟨(k,2*u+1), hk, by simp, by dsimp; omega, entrance hk hu⟩
  have step (v : S) : ∃ w : S, v.val.1 < w.val.1 ∧ 7 ≤ w.val.2 ∧
      w.val.2 + 3 ≤ 2*w.val.1 ∧
      w.val.2 + v.val.2 * 2^(w.val.1 - v.val.1) + 3 = 4*w.val.1 := by
    obtain ⟨⟨n,x⟩,hn,hx,le,e⟩ := v
    change x + 3 ≤ 2*n at le
    change 4 ≤ n at hn
    obtain ⟨t,earlier,low,high⟩ := crossing (n := n) (x := x) hx (by omega)
    have same := (run earlier).trans e
    have gt : n+t < x*2^t := low.lt_of_ne fun h => miss (n+t) (by
      unfold d
      conv => lhs; arg 2; rw [h]
      exact same)
    have bound : x*2^t+3 ≤ 2*(n+t) := by
      cases t with
      | zero => simpa using le
      | succ j =>
        have := earlier j (by omega)
        rw [pow_succ,← mul_assoc]
        omega
    refine ⟨⟨(n+t+1,4*(n+t)+1-2*(x*2^t)),?_,?_,?_,(fold gt high).trans same⟩,
      ?_,?_,?_,?_⟩ <;> dsimp
    all_goals try omega
    rw [show n+t+1-n = t+1 by omega,pow_succ,← mul_assoc x (2^t) 2]
    omega
  let f : ℕ → S := Nat.rec first (fun _ v => (step v).choose)
  apply avoid
  refine ⟨fun i => (f i).val.1,fun i => (f i).val.2,hk,?_,fun i => (step (f i)).choose_spec⟩
  change 2*u+1 = 1 ∨ 2*u+1 = 3 ∨ 2*u+1 = 5
  omega

/-- Conversely, each permitted gap encodes exactly one fold. The lower
bound 7 excludes hitting the diagonal on the last doubling before it. -/
lemma gap {n x m y : ℕ} (hn : 4 ≤ n) (lt : n < m) (lo : 7 ≤ y)
    (hi : y + 3 ≤ 2*m) (eq : y + x * 2^(m-n) + 3 = 4*m) :
    row m y = row n x := by
  let t := m-n-1
  have em : m = n+t+1 := by unfold t; omega
  rw [show m-n = t+1 by omega,pow_succ,← mul_assoc] at eq
  have earlier : ∀ j < t, x * 2^j < n+j := by
    intro j ltj
    by_contra! h
    have grow : ∀ r ≥ j, n+r ≤ x*2^r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact h
      | succ r _ ih => rw [pow_succ,← mul_assoc]; omega
    have := grow (t-1) (by omega)
    have e : x*2^t = x*2^(t-1)*2 := by
      rw [mul_assoc,← pow_succ,show t-1+1=t by omega]
    omega
  rw [em, show y = 4*(n+t)+1-2*(x*2^t) by omega,
      fold (by omega) (by omega),run earlier]

lemma necessary (all : OMA.R_oeis_a356376_R1.H1) : H2 := by
  rintro ⟨n,x,hk,start,law⟩
  have e : ∃ u ≤ 2, x 0 = 2*u+1 := by
    rcases start with h|h|h
    · exact ⟨0,by omega,h⟩
    · exact ⟨1,by omega,h⟩
    exact ⟨2,by omega,h⟩
  obtain ⟨u,hu,eu⟩ := e
  have grows (i : ℕ) : 4+i ≤ n i := by
    induction i with
    | zero => exact hk
    | succ i ih => have := (law i).1; omega
  have persists (i : ℕ) : row (n i) (x i) = 3*n 0-2-u := by
    induction i with
    | zero => rw [eu,entrance hk hu]
    | succ i ih =>
      obtain ⟨lt,lo,hi,eq⟩ := law i
      exact (gap (by have := grows i; omega) lt lo hi eq).trans ih
  obtain ⟨j,hj,_⟩ := all (3*n 0-2-u) (by omega) (by omega)
  exact deleted (show j < n j by have := grows j; omega) (x j) ((persists j).trans hj.symm)

theorem main : H1 → H2 → OMA.R_oeis_a356376_R1.H1 := by
  intro inj avoid m pos ne
  have hit : ∃ n, d n = m := by
    by_cases small : m < 8
    · have h : m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨11,rfl⟩
    let k := (m+4)/3
    let u := 3*k-2-m
    have h := eventual (k := k) (u := u) avoid (by unfold k; omega) (by unfold u k; omega)
    rwa [show 3*k-2-u = m by unfold u k; omega] at h
  obtain ⟨n,hn⟩ := hit
  exact ⟨n,hn,fun _ e => inj (e.trans hn.symm)⟩

end OMA.R_oeis_a356376_R1_H1_R1
