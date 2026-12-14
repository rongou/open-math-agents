import OMAStatements.S_oeis_a393273

/-!
Reduction of Gilbreath's conjecture to a finite initial check, a coarse prime-gap bound,
and absence of two-valued blocks at scheduled rows. Inspired by the deterministic
criterion of Chase–Hunter–Tao (arXiv:2607.08712, Theorem 1.6); the criterion here is
a different elementary variant. Credit: @chenran818.

For a row bounded by M>0, a difference triangle of depth L can attain M at its
bottom only if every top entry is 0 or M, with at least one M. A row of such
differences forces all adjacent endpoints into {0,M}: an M gives a seed pair
{0,M}, and a difference of 0 propagates equality. Iterate this observation.
Therefore excluding these blocks decreases the bound by one after L rows.

We use L = floor(n^(1/4)), M = floor(n/L), and (M-1) stages. All stages fit
inside n rows. H2 is only a coarse gap bound of order n^(3/4), weaker than the
usual unconditional asymptotic prime gap estimate; H3 isolates the obstruction
from structured blocks rather than asking for the bottom value itself.
Exact independent computation verifies all three hypotheses on n ≤ 4096.
-/
namespace OMA.R_oeis_a393273_R1
open OMA.S_oeis_a393273

/-- Finite check of the first 128 normalized gap triangles. -/
def H1 : Prop :=
  let a := fun j : ℕ => (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2
  ∀ n<128, Nat.rec (motive := fun _ => ℕ → ℕ) a (fun _ f j => if f j ≥ f (j+1) then f j-f (j+1) else f (j+1)-f j) n 0 ≤ 1

/-- Coarse upper bound on normalized prime gaps. -/
def H2 : Prop :=
  ∀ n≥128, ∀ j≤n, (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2 ≤ n / Nat.sqrt (Nat.sqrt n)

/-- At the scheduled contraction rows, no block of length L+1 consists of 0 or the current bound with at least one entry at that bound. -/
def H3 : Prop :=
  ∀ n≥128,
    let L := Nat.sqrt (Nat.sqrt n)
    let M := n/L
    let a := fun j : ℕ => (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2
    ∀ k < M-1,
      let b := Nat.rec (motive := fun _ => ℕ → ℕ) a (fun _ f j => if f j ≥ f (j+1) then f j-f (j+1) else f (j+1)-f j) (k*L)
      ∀ j, j+(k+1)*L≤n →
      (∀ i≤L, b (j+i)=0 ∨ b (j+i)=M-k) → ¬ ∃ i≤L, b (j+i)=M-k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393273.main := by
  classical
  intro h1 h2 h3
  let d (a b : ℕ) : ℕ := if a ≥ b then a-b else b-a
  let row (a : ℕ → ℕ) (t : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) a (fun _ f j => d (f j) (f (j+1))) t
  let gaps (j : ℕ) : ℕ := (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2
  let L (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let M (n : ℕ) := n / L n
  have d_bound {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : d a b ≤ M := by
    unfold d; split <;> omega
  have d_max {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (h : d a b = M) :
      (a = 0 ∧ b = M) ∨ (a = M ∧ b = 0) := by
    unfold d at h; split at h <;> omega
  have d_eq_zero {a b : ℕ} (h : d a b = 0) : a=b := by
    unfold d at h; split at h <;> omega
  have row_bound (a : ℕ → ℕ) (t j M : ℕ)
      (h : ∀ i ≤ t, a (j+i) ≤ M) : row a t j ≤ M := by
    induction t generalizing j with
    | zero => simpa [row] using h 0 (by omega)
    | succ s ih =>
        change d (row a s j) (row a s (j+1)) ≤ M
        apply d_bound
        · exact ih j (fun i hi => h i (by omega))
        · apply ih (j+1)
          intro i hi
          simpa [show j+1+i=j+(i+1) by omega] using h (i+1) (by omega)
  have row_shift (a : ℕ → ℕ) (s t : ℕ) :
      row a (s+t) = row (row a s) t := by
    induction t with
    | zero => simp [row]
    | succ t ih => rw [Nat.add_succ]; funext j; change d (row a (s+t) j) (row a (s+t) (j+1)) = _; rw [ih]
  have rigid (a : ℕ → ℕ) (t j M : ℕ) (hM : 0<M)
      (h : ∀ i ≤ t, a (j+i) ≤ M) (hr : row a t j = M) :
      (∀ i ≤ t, a (j+i) = 0 ∨ a (j+i) = M) ∧ ∃ i ≤ t, a (j+i)=M := by
    induction t generalizing a with
    | zero =>
        simp only [row] at hr
        constructor
        · intro i hi; right; simpa [show i=0 by omega] using hr
        · exact ⟨0,by omega,by simpa using hr⟩
    | succ t ih =>
        let b := row a 1
        have hb : ∀ i ≤ t, b (j+i) ≤ M := by
          intro i hi
          change d (a (j+i)) (a (j+i+1)) ≤ M
          exact d_bound (h i (by omega)) (by simpa [Nat.add_assoc] using h (i+1) (by omega))
        have hr' : row b t j=M := by
          simpa [b,←row_shift,show 1+t=t+1 by omega] using hr
        obtain ⟨hball,⟨i,hi,hbi⟩⟩ := ih b hb hr'
        change d (a (j+i)) (a (j+i+1)) = M at hbi
        have hpair := d_max (h i (by omega)) (by simpa [Nat.add_assoc] using h (i+1) (by omega)) hbi
        have hseed : a (j+i)=0 ∨ a (j+i)=M := by omega
        have hprop : ∀ k ≤ t, (a (j+k)=0 ∨ a (j+k)=M) ↔
            (a (j+(k+1))=0 ∨ a (j+(k+1))=M) := by
          intro k hk
          have hd : d (a (j+k)) (a (j+(k+1))) = 0 ∨ d (a (j+k)) (a (j+(k+1))) = M := by
            simpa [b,row,Nat.add_assoc] using hball k hk
          rcases hd with hz|hm
          · rw [d_eq_zero hz]
          · have hp := d_max (h k (by omega)) (h (k+1) (by omega)) hm
            omega
        have hleft : ∀ k ≤ i, a (j+k)=0 ∨ a (j+k)=M := by
          intro k hk
          exact Nat.decreasingInduction (fun k hk' ihk => (hprop k (by omega)).mpr ihk) hseed hk
        have hright : ∀ k, i ≤ k → k ≤ t+1 → a (j+k)=0 ∨ a (j+k)=M := by
          intro k hik hkt
          induction k, hik using Nat.le_induction with
          | base => exact hseed
          | succ k hik ihk => exact (hprop k (by omega)).mp (ihk (by omega))
        constructor
        · intro k hk; by_cases hki : k ≤ i
          · exact hleft k hki
          · exact hright k (by omega) hk
        · rcases hpair with hpair|hpair
          · exact ⟨i+1,by omega,by simpa [Nat.add_assoc] using hpair.2⟩
          · exact ⟨i,by omega,hpair.1⟩

  have diff_map (a : ℕ → ℕ) (n : ℕ) :
      diffRow ((List.range (n+1)).map a) = (List.range n).map (row a 1) := by
    apply List.ext_getElem
    · simp [diffRow]
    · intro i h₁ h₂
      have hi : i<n := by simpa using h₂
      simp [diffRow, List.getElem_zipWith, row, d]
  have iterate_map (a : ℕ → ℕ) (n t : ℕ) (ht : t≤n) :
      Nat.iterate diffRow t ((List.range n).map a) =
      (List.range (n-t)).map (row a t) := by
    induction t with
    | zero => simp [row]
    | succ t ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        rw [show n-t=(n-(t+1))+1 by omega, diff_map]
        rw [←row_shift]
  have bottom_eq (n : ℕ) (hn : 0<n) :
      gilbreathBottom n = row (Nat.nth Nat.Prime) (n-1) 0 := by
    unfold gilbreathBottom
    rw [iterate_map _ _ _ (by omega),show n-(n-1)=1 by omega]
    rfl
  have prime_mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have odd_prime (j : ℕ) : Odd (Nat.nth Nat.Prime (j+1)) := by
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j+1)
    apply hp.odd_of_ne_two
    have hh := prime_mono (show 0<j+1 by omega)
    simpa using ne_of_gt hh
  have gap_eq (j : ℕ) :
      row (Nat.nth Nat.Prime) 1 (j+1) = 2*gaps j := by
    have hm := prime_mono (show j+1<j+2 by omega)
    have h1 := odd_prime j
    have h2 := odd_prime (j+1)
    rcases h1 with ⟨x,hx⟩
    rcases h2 with ⟨y,hy⟩
    change d (Nat.nth Nat.Prime (j+1)) (Nat.nth Nat.Prime (j+2)) = _
    unfold d gaps
    rw [if_neg (by omega)]
    change Nat.nth Nat.Prime (j+2) = 2*y+1 at hy
    rw [hx,hy]
    omega
  have d_scale (x y : ℕ) : d (2*x) (2*y) = 2*d x y := by
    unfold d; split <;> split <;> omega
  have gap_rows (t j : ℕ) :
      row (Nat.nth Nat.Prime) (t+1) (j+1) = 2*row gaps t j := by
    induction t generalizing j with
    | zero => exact gap_eq j
    | succ t ih =>
        change d (row (Nat.nth Nat.Prime) (t+1) (j+1)) (row (Nat.nth Nat.Prime) (t+1) (j+1+1)) =
          2*d (row gaps t j) (row gaps t (j+1))
        rw [ih j,ih (j+1),d_scale]
  have head_one (h : ∀ t, row gaps t 0 ≤ 1) (t : ℕ) :
      row (Nat.nth Nat.Prime) (t+1) 0 = 1 := by
    induction t with
    | zero => simp [row,d]
    | succ t ih =>
        change d (row (Nat.nth Nat.Prime) (t+1) 0) (row (Nat.nth Nat.Prime) (t+1) 1) = 1
        rw [ih,show 1=0+1 by rfl,gap_rows]
        have ht := h t
        unfold d
        split <;> omega
  have contraction (n : ℕ) (hn : 128≤n) (h2 : H2) (h3 : H3) :
      ∀ k ≤ M n-1, ∀ j, j+k*L n≤n → row gaps (k*L n) j ≤ M n-k := by
    intro k hk
    induction k with
    | zero => intro j hj; simp [row] at *; exact h2 n hn j hj
    | succ k ih =>
        intro j hj
        have hb : ∀ i≤L n, row gaps (k*L n) (j+i) ≤ M n-k := by
          intro i hi
          apply ih (by omega)
          rw [Nat.succ_mul] at hj
          omega
        have hb' := row_bound (row gaps (k*L n)) (L n) j (M n-k) hb
        rw [←row_shift] at hb'
        have heq : (k+1)*L n=k*L n+L n := Nat.succ_mul k (L n)
        by_contra hf
        have hval : row (row gaps (k*L n)) (L n) j = M n-k := by
          rw [←row_shift,←heq]
          rw [←heq] at hb'
          omega
        obtain ⟨hAll,hSome⟩ := rigid (row gaps (k*L n)) (L n) j (M n-k) (by omega) hb hval
        have hk' : k < M n-1 := by omega
        exact h3 n hn k hk' j hj hAll hSome
  have gap_bound_all (h1 : H1) (h2 : H2) (h3 : H3) : ∀ n, row gaps n 0 ≤ 1 := by
    intro n
    by_cases hn : n<128
    · exact h1 n hn
    · have hL : 0<L n := by
        unfold L
        rw [Nat.sqrt_pos]
        rw [Nat.sqrt_pos]
        omega
      have hLle : L n ≤ n := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
      have hM : 1≤M n := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hLle)
      have hmul : (M n-1)*L n≤n := by
        exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self n (L n))
      have hh := contraction n (by omega) h2 h3 (M n-1) le_rfl
      have hh' : ∀ i≤n-(M n-1)*L n, row gaps ((M n-1)*L n) i≤1 := by
        intro i hi
        have hv := hh i (by omega)
        omega
      have ht := row_bound (row gaps ((M n-1)*L n)) (n-(M n-1)*L n) 0 1 (by simpa using hh')
      rw [←row_shift, Nat.add_sub_of_le hmul] at ht
      exact ht
  intro n hn
  rw [bottom_eq n (by omega),show n-1=(n-2)+1 by omega]
  exact head_one (gap_bound_all h1 h2 h3) (n-2)
end OMA.R_oeis_a393273_R1
