import OMAStatements.S_oeis_a263267

/-!
OEIS A263267. Test a whole infinite tail using just 2r+1 consecutive
starting values. H1 prevents a descending orbit from skipping the interval
[r²,(r+1)²). H2 asks for arbitrarily large common ancestors certified by
one such finite interval each. We prove necessity as well as sufficiency.

Desk note #667754 by @RoaringRagnar already reports existence and a forced prefix through 630.
The argument below constructs paths from arbitrary unbounded sets of starts,
so it can also extract a path avoiding any proposed forced vertex.
-/

namespace OMA.R_oeis_a263267_R1

open OMA.S_oeis_a263267

def H1 : Prop := ∀ r m : ℕ, (r+1)^2 ≤ m → r^2 ≤ A049820 m

def H2 : Prop :=
  ∀ K : ℕ, ∃ r z : ℕ, K < z ∧ z ≤ r^2 ∧
    ∀ x : ℕ, r^2 ≤ x → x < (r+1)^2 → ∃ j ≤ x, A049820^[j] x = z

theorem parent_lt {m : ℕ} (h : 0 < m) : A049820 m < m := by
  have hm : 0 < m.divisors.card :=
    Finset.card_pos.mpr ⟨m, Nat.mem_divisors.mpr ⟨dvd_refl m, h.ne'⟩⟩
  unfold A049820
  omega

private theorem reaches_zero (m : ℕ) : ∃ i : ℕ, A049820^[i] m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 0
    · exact ⟨0,h⟩
    obtain ⟨i,hi⟩ := ih _ (parent_lt (Nat.pos_of_ne_zero h))
    exact ⟨i+1, by rw [Function.iterate_succ_apply,hi]⟩

private theorem last_step {x m : ℕ} (lt : x < m)
    (e : ∃ j : ℕ, A049820^[j] m = x) :
    ∃ y, x < y ∧ A049820 y = x ∧ ∃ j : ℕ, A049820^[j] m = y := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : A049820 m = x
    · exact ⟨m,lt,h,0,rfl⟩
    obtain ⟨j,hj⟩ := e
    cases j with
    | zero => exact (lt.ne hj.symm).elim
    | succ j =>
      rw [Function.iterate_succ_apply] at hj
      have le : ∀ i a : ℕ, A049820^[i] a ≤ a := by
        intro i a
        induction i with
        | zero => exact le_rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          exact (Nat.sub_le _ _).trans ih
      have hx := le j (A049820 m)
      obtain ⟨y,hy,ey,k,hk⟩ := ih _ (parent_lt (by omega)) (by omega) ⟨j,hj⟩
      exact ⟨y,hy,ey,k+1,by rw [Function.iterate_succ_apply,hk]⟩

theorem extract_path (bound : H1) (P : ℕ → Prop) (large : ∀ B, ∃ m > B, P m) :
    ∃ f : ℕ → ℕ, (f 0 = 0 ∧ StrictMono f ∧ ∀ k, A049820 (f (k+1)) = f k) ∧
      ∀ k B, ∃ m > B, P m ∧ ∃ j : ℕ, A049820^[j] m = f k := by
  classical
  let live (x : ℕ) := ∀ B, ∃ m > B, P m ∧ ∃ j : ℕ, A049820^[j] m = x
  have start : live 0 := by
    intro B
    obtain ⟨m,hm,p⟩ := large B
    exact ⟨m,hm,p,reaches_zero m⟩
  have child (x : ℕ) (hx : live x) : ∃ y, x < y ∧ A049820 y = x ∧ live y := by
    by_contra! none
    have cutoff (y : ℕ) : ∃ B, x < y → A049820 y = x →
        ∀ m > B, P m → ∀ j : ℕ, A049820^[j] m ≠ y := by
      by_cases good : x < y ∧ A049820 y = x
      · have bad := none y good.1 good.2
        unfold live at bad
        push Not at bad
        obtain ⟨B,hB⟩ := bad
        exact ⟨B,fun _ _ => hB⟩
      exact ⟨0,fun h e => (good ⟨h,e⟩).elim⟩
    choose b hb using cutoff
    let s := Finset.range ((x+1+1)^2)
    obtain ⟨m,hm,p,e⟩ := hx (max x (s.sup b))
    obtain ⟨y,hy,ey,j,hj⟩ := last_step (lt_of_le_of_lt (le_max_left _ _) hm) e
    have ys : y ∈ s := by
      apply Finset.mem_range.mpr
      by_contra! h
      have := bound (x+1) y h
      rw [ey] at this
      nlinarith
    exact hb y hy ey m (lt_of_le_of_lt ((Finset.le_sup (f := b) ys).trans
      (le_max_right _ _)) hm) p j hj
  let V := {x : ℕ // live x}
  have step (x : V) : ∃ y : V, x.val < y.val ∧ A049820 y.val = x.val := by
    obtain ⟨y,h,e,l⟩ := child x.val x.property
    exact ⟨⟨y,l⟩,h,e⟩
  choose g hg using step
  let root : V := ⟨0,start⟩
  refine ⟨fun i => (g^[i] root).val, ⟨rfl,strictMono_nat_of_lt_succ ?_,?_⟩,
    fun k => (g^[k] root).property⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact (hg _).1
  · intro i
    simp only [Function.iterate_succ_apply']
    exact (hg _).2

private theorem extinct {x j : ℕ} (h : x ≤ j) : A049820^[j] x = 0 := by
  induction j generalizing x with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases Nat.eq_zero_or_pos x with e | e
    · simp [e,A049820]
    have := parent_lt e
    omega

/-- A vertex lies on every path exactly when all sufficiently large starts
descend to it. An unbounded set of exceptions yields an avoiding path. -/
theorem forced_iff (bound : H1) (z : ℕ) :
    (∀ f : ℕ → ℕ, f 0 = 0 → StrictMono f →
        (∀ k, A049820 (f (k+1)) = f k) → ∃ k, f k = z) ↔
      ∃ B, ∀ m > B, ∃ j ≤ m, A049820^[j] m = z := by
  constructor
  · intro all
    by_contra! h
    obtain ⟨f,⟨hf,mono,step⟩,live⟩ := extract_path bound
      (fun m => ∀ j ≤ m, A049820^[j] m ≠ z) h
    obtain ⟨k,hk⟩ := all f hf mono step
    obtain ⟨m,_,avoid,j,hit⟩ := live k 0
    rw [hk] at hit
    rcases le_total j m with le | le
    · exact avoid j le hit
    exact avoid m le_rfl ((extinct le_rfl).trans ((extinct le).symm.trans hit))
  · rintro ⟨B,hB⟩ f hf mono step
    obtain ⟨j,_,hj⟩ := hB (f (B+1)) (lt_of_lt_of_le (Nat.lt_succ_self _) (mono.id_le _))
    suffices ∀ i j : ℕ, ∃ k, f k = A049820^[j] (f i) by
      obtain ⟨k,hk⟩ := this (B+1) j
      exact ⟨k,hk.trans hj⟩
    intro i j
    induction j with
    | zero => exact ⟨i,rfl⟩
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih
      rw [Function.iterate_succ_apply',← hk]
      cases k with
      | zero => exact ⟨0, by simp [hf,A049820]⟩
      | succ k => exact ⟨k,(step k).symm⟩

/-- A single successful window certifies the whole tail. -/
theorem window (bound : H1) {r z : ℕ}
    (test : ∀ x : ℕ, r^2 ≤ x → x < (r+1)^2 → ∃ j ≤ x, A049820^[j] x = z)
    (m : ℕ) (hm : r^2 ≤ m) : ∃ j ≤ m, A049820^[j] m = z := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m ((r+1)^2) with small | big
    · exact test m hm small
    have lt := parent_lt (show 0 < m by nlinarith)
    obtain ⟨j,hj,e⟩ := ih _ lt (bound r m big)
    exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,e]⟩

private theorem common_prefix {f g : ℕ → ℕ} (f0 : f 0 = 0) (g0 : g 0 = 0)
    (fm : StrictMono f) (gm : StrictMono g)
    (fs : ∀ k, A049820 (f (k+1)) = f k) (gs : ∀ k, A049820 (g (k+1)) = g k)
    (i j : ℕ) (h : f i = g j) : i = j ∧ ∀ k ≤ i, f k = g k := by
  induction i generalizing j with
  | zero =>
    have e := gm.injective (h.symm.trans (f0.trans g0.symm))
    exact ⟨e.symm,fun k hk => by simp [Nat.eq_zero_of_le_zero hk,f0,g0]⟩
  | succ i ih =>
    cases j with
    | zero => exact (Nat.succ_ne_zero i (fm.injective (h.trans (g0.trans f0.symm)))).elim
    | succ j =>
      obtain ⟨rfl,same⟩ := ih j (by rw [← fs i,← gs j,h])
      refine ⟨rfl,fun k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | lt
      · exact h
      exact same k (by omega)

theorem criterion (bound : H1) : H2 ↔
    ∃! f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ ∀ k, A049820 (f (k+1)) = f k := by
  constructor
  · intro h
    obtain ⟨f,⟨f0,fm,fs⟩,_⟩ := extract_path bound (fun _ => True)
      (fun B => ⟨B+1,by omega,trivial⟩)
    refine ⟨f,⟨f0,fm,fs⟩,?_⟩
    rintro g ⟨g0,gm,gs⟩
    funext k
    obtain ⟨r,z,hz,_,test⟩ := h (g k)
    have forced := (forced_iff bound z).mpr ⟨r^2,fun m hm => window bound test m hm.le⟩
    obtain ⟨i,hi⟩ := forced g g0 gm gs
    obtain ⟨j,hj⟩ := forced f f0 fm fs
    exact (common_prefix g0 f0 gm fm gs fs i j (hi.trans hj.symm)).2 k
      (gm.lt_iff_lt.mp (hz.trans_eq hi.symm)).le
  · rintro ⟨f,⟨f0,fm,fs⟩,unique⟩ K
    have hz : K < f (K+1) := lt_of_lt_of_le (Nat.lt_succ_self K) (fm.id_le _)
    obtain ⟨B,hB⟩ := (forced_iff bound (f (K+1))).mp (by
      intro g g0 gm gs
      exact ⟨K+1,by rw [unique g ⟨g0,gm,gs⟩]⟩)
    have low : B+f (K+1)+1 ≤ (B+f (K+1)+1)^2 := Nat.le_self_pow (by decide) _
    refine ⟨B+f (K+1)+1,f (K+1),hz,by omega,?_⟩
    intro x hx _
    exact hB x (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263267.main := by
  intro bound h
  exact (criterion bound).mp h

end OMA.R_oeis_a263267_R1
