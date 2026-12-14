import OMAStatements.S_mo_48604

namespace OMA.P_mo_48604

open OMA.S_mo_48604

private lemma finSum_congr {A : Type} (RA : RingData A) (n : Nat)
    (f g : (k : Nat) → k < n → A)
    (h : ∀ (k : Nat) (hk : k < n), f k hk = g k hk) :
    finSum RA n f = finSum RA n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih (fun k hk => f k (Nat.lt_succ_of_lt hk)) (fun k hk => g k (Nat.lt_succ_of_lt hk))
      (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma finSum_zero {A : Type} (RA : RingData A) (hA : IsRing RA) (n : Nat)
    (f : (k : Nat) → k < n → A)
    (h : ∀ (k : Nat) (hk : k < n), f k hk = RA.zero) :
    finSum RA n f = RA.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih (fun k hk => f k (Nat.lt_succ_of_lt hk)) (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n), hA.1]

private lemma phi_compat_le {A B : Type} (RA : RingData A) (phi : Nat → B → (Nat → A))
    (hcompat : ∀ m b, trunc RA m (phi (m + 1) b) = phi m b)
    (b : B) (n m : Nat) (hnm : n < m) :
    phi m b n = phi (n + 1) b n := by
  induction m with
  | zero => omega
  | succ m ih =>
    if hlt : n < m then
      have hstep := congrFun (hcompat m b) n
      unfold trunc at hstep
      rw [if_pos hlt] at hstep
      rw [hstep, ih hlt]
    else
      have heq : m = n := by omega
      rw [heq]

private lemma fpsPow_t_eq {A : Type} (RA : RingData A) (hA : IsRing RA) (m n : Nat) :
    fpsPow RA (fpsT RA) m n = if n = m then RA.one else RA.zero := by
  induction m generalizing n with
  | zero =>
    unfold fpsPow fpsOne
    rfl
  | succ m ih =>
    unfold fpsPow fpsMul
    cases n with
    | zero =>
      unfold finSum fpsT
      unfold finSum
      dsimp only
      have h01 : (0 : Nat) - 0 ≠ 1 := by omega
      have h0m : (0 : Nat) ≠ m + 1 := by omega
      rw [if_neg h01, if_neg h0m, hA.1, hA.2.2.2.2.2]
    | succ n' =>
      have hterm : ∀ (k : Nat) (_ : k < n' + 2),
          RA.mul (fpsPow RA (fpsT RA) m k) (fpsT RA (n' + 1 - k)) =
            if k = n' then (if n' = m then RA.one else RA.zero) else RA.zero := by
        intro k _
        if hkn : k = n' then
          rw [if_pos hkn, hkn, ih n']
          have hsub : n' + 1 - n' = 1 := by omega
          unfold fpsT
          rw [hsub, if_pos rfl, hA.2.2.2.1]
        else
          rw [if_neg hkn]
          have hsub : n' + 1 - k ≠ 1 := by omega
          unfold fpsT
          rw [if_neg hsub, hA.2.2.2.2.2]
      rw [finSum_congr RA (n' + 2) _ (fun k _ => if k = n' then (if n' = m then RA.one else RA.zero) else RA.zero) hterm]
      unfold finSum
      dsimp only
      have hne1 : n' + 1 ≠ n' := by omega
      rw [if_neg hne1]
      unfold finSum
      dsimp only
      rw [if_pos rfl]
      have hprev : finSum RA n' (fun k _ => if k = n' then (if n' = m then RA.one else RA.zero) else RA.zero) =
          RA.zero := by
        apply finSum_zero RA hA
        intro k hk
        have hne : k ≠ n' := by omega
        rw [if_neg hne]
      rw [hprev, hA.1, hA.2.1]
      if hnm : n' = m then
        rw [if_pos hnm, hnm, if_pos rfl]
      else
        have hne2 : n' + 1 ≠ m + 1 := by omega
        rw [if_neg hnm, if_neg hne2]

private lemma isRing_intRing : IsRing intRing :=
  ⟨fun x => Int.zero_add x,
   fun x => Int.add_zero x,
   fun x => Int.add_right_neg x,
   fun x => Int.mul_one x,
   fun x => Int.one_mul x,
   fun x => Int.mul_zero x⟩

private lemma fpsMul_oneMinusT (p : Nat → Int) (n : Nat) :
    fpsMul intRing p oneMinusT n =
      match n with
      | 0 => p 0
      | n' + 1 => p (n' + 1) - p n' := by
  unfold fpsMul
  cases n with
  | zero =>
    unfold finSum oneMinusT intRing
    unfold finSum
    simp only [↓reduceIte, Int.zero_add, Int.mul_one]
  | succ n' =>
    have hterm : ∀ (k : Nat) (_ : k < n' + 2),
        intRing.mul (p k) (oneMinusT (n' + 1 - k)) =
          if k = n' + 1 then p (n' + 1) else if k = n' then -p n' else 0 := by
      intro k _
      unfold intRing oneMinusT
      dsimp only
      if hk1 : k = n' + 1 then
        rw [if_pos hk1, hk1, Nat.sub_self, if_pos rfl, Int.mul_one]
      else
        rw [if_neg hk1]
        if hk0 : k = n' then
          rw [if_pos hk0, hk0]
          have h1 : n' + 1 - n' = 1 := by omega
          rw [h1]
          simp only [Nat.one_ne_zero, ↓reduceIte, Int.mul_neg, Int.mul_one]
        else
          rw [if_neg hk0]
          have hgt0 : n' + 1 - k ≠ 0 := by omega
          have hgt1 : n' + 1 - k ≠ 1 := by omega
          rw [if_neg hgt0, if_neg hgt1, Int.mul_zero]
    rw [finSum_congr intRing (n' + 2) _
      (fun k _ => if k = n' + 1 then p (n' + 1) else if k = n' then -p n' else 0) hterm]
    unfold finSum
    dsimp only
    rw [if_pos rfl]
    unfold finSum
    dsimp only
    have hne : n' ≠ n' + 1 := by omega
    rw [if_neg hne, if_pos rfl]
    have hprev : finSum intRing n'
        (fun k _ => if k = n' + 1 then p (n' + 1) else if k = n' then -p n' else 0) = 0 := by
      apply finSum_zero intRing isRing_intRing
      intro k hk
      have h1 : k ≠ n' + 1 := by omega
      have h2 : k ≠ n' := by omega
      rw [if_neg h1, if_neg h2]
      rfl
    rw [hprev]
    unfold intRing
    dsimp only
    omega

end OMA.P_mo_48604

open OMA.S_mo_48604 OMA.P_mo_48604 in
theorem OMA.solution : type_of% @OMA.S_mo_48604.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: exact universal property lim_m A[t]/(t^m) = A[[t]]
    intro A B RA RB _
    constructor
    · intro m f g
      constructor
      · funext n
        unfold trunc fpsAdd
        if h : n < m then
          simp only [h, ↓reduceIte]
        else
          simp only [h, ↓reduceIte]
      · funext n
        unfold trunc fpsMul
        if h : n < m then
          simp only [h, ↓reduceIte]
          apply finSum_congr
          intro k hk
          have hk1 : k < m := by omega
          have hk2 : n - k < m := by omega
          simp only [hk1, hk2, ↓reduceIte]
        else
          simp only [h, ↓reduceIte]
    · intro phi hsupp hcompat hone hadd hmul
      let Phi : B → (Nat → A) := fun b n => phi (n + 1) b n
      have htrunc : ∀ m b, trunc RA m (Phi b) = phi m b := by
        intro m b
        funext n
        unfold trunc
        if h : n < m then
          rw [if_pos h]
          exact (phi_compat_le RA phi hcompat b n m h).symm
        else
          rw [if_neg h]
          have hs := congrFun (hsupp m b) n
          unfold trunc at hs
          rw [if_neg h] at hs
          exact hs
      refine ⟨Phi, ⟨?_, ?_, ?_, htrunc⟩, ?_⟩
      · funext n
        have h1 := congrFun (hone (n + 1)) n
        unfold trunc at h1
        rw [if_pos (Nat.lt_succ_self n)] at h1
        exact h1
      · intro x y
        funext n
        have h1 := congrFun (hadd (n + 1) x y) n
        unfold trunc at h1
        rw [if_pos (Nat.lt_succ_self n)] at h1
        exact h1
      · intro x y
        funext n
        have h1 := congrFun (hmul (n + 1) x y) n
        unfold trunc at h1
        rw [if_pos (Nat.lt_succ_self n)] at h1
        change phi (n + 1) (RB.mul x y) n = fpsMul RA (Phi x) (Phi y) n
        rw [h1]
        unfold fpsMul
        apply finSum_congr
        intro k hk
        have hk1 : k < n + 1 := hk
        have hk2 : n - k < n + 1 := by omega
        change RA.mul (phi (n + 1) x k) (phi (n + 1) y (n - k)) =
          RA.mul (phi (k + 1) x k) (phi (n - k + 1) y (n - k))
        rw [phi_compat_le RA phi hcompat x k (n + 1) hk1,
            phi_compat_le RA phi hcompat y (n - k) (n + 1) hk2]
      · intro Psi hPsi
        funext b n
        have h1 := congrFun (hPsi (n + 1) b) n
        unfold trunc at h1
        rw [if_pos (Nat.lt_succ_self n)] at h1
        exact h1
  · -- Part 2: Jacobson radical units and nilpotency of t mod t^m
    intro A RA hA
    constructor
    · intro f hf0
      funext n
      unfold fpsMul fpsOne
      cases n with
      | zero =>
        unfold finSum fpsInvUnit
        unfold finSum
        dsimp only
        rw [if_pos rfl, hf0, hA.1, hA.2.2.2.1]
      | succ n' =>
        have hne : n' + 1 ≠ 0 := by omega
        rw [if_neg hne]
        unfold finSum
        dsimp only
        rw [Nat.sub_self, hf0, hA.2.2.2.1]
        have hrec : fpsInvUnit RA f (n' + 1) =
            RA.neg (finSum RA (n' + 1) (fun k _ => RA.mul (fpsInvUnit RA f k) (f (n' + 1 - k)))) := by
          rw [fpsInvUnit]
        rw [hrec]
        exact hA.2.2.1 _
    · intro m
      funext n
      unfold trunc
      if h : n < m then
        rw [if_pos h, fpsPow_t_eq RA hA m n]
        have hne : n ≠ m := by omega
        rw [if_neg hne]
      else
        rw [if_neg h]
  · -- Part 3: concrete separation witness between Z[[t]] and Z[t]
    constructor
    · funext n
      rw [fpsMul_oneMinusT geomSeries n]
      unfold geomSeries fpsOne intRing
      cases n <;> rfl
    · intro p hp heq
      rcases hp with ⟨d, hd⟩
      have hall : ∀ n : Nat, p n = 1 := by
        intro n
        induction n with
        | zero =>
          have h0 := congrFun heq 0
          rw [fpsMul_oneMinusT p 0] at h0
          exact h0
        | succ n ih =>
          have h1 := congrFun heq (n + 1)
          rw [fpsMul_oneMinusT p (n + 1)] at h1
          unfold fpsOne intRing at h1
          have hne : n + 1 ≠ 0 := by omega
          rw [if_neg hne] at h1
          dsimp only at h1
          omega
      have h1 := hall d
      have h0 := hd d (Nat.le_refl d)
      omega
