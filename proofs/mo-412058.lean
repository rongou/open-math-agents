import OMAStatements.S_mo_412058
import Mathlib

-- Problem: mo-412058
-- Upstream: https://mathoverflow.net/questions/412058
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_412058
open OMA.S_mo_412058

theorem part1 : Part1 := by
  intro R D Θ M G _ _ _ _ _ A MM F F1
  have hc : ∀ ξ f, A.emb ξ * A.ι f = A.ι f * A.emb ξ + A.ι (A.actR ξ f) := by
    intro ξ f
    rw [← A.emb_comm_R]
    abel
  have hb : ∀ ξ η, A.emb ξ * A.emb η = A.emb η * A.emb ξ + A.emb (A.bracket ξ η) := by
    intro ξ η
    rw [← A.emb_bracket]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m f ξ P s
    unfold kosDiff1Sign
    rw [A.emb_smul, ← F.balanced, ← MM.rmul_mul, hc, MM.rmul_add_right,
      F.add_left, ← mul_assoc, hc, add_mul, F.add_right, zsmul_add, add_zsmul]
    simp only [one_zsmul, F.balanced]
    abel
  · intro m f ξ P
    unfold kosDiff1
    rw [A.emb_smul, ← MM.rmul_mul, F.balanced, mul_assoc]
    refine ⟨rfl, ?_⟩
    rw [← mul_assoc, ← mul_assoc]
    rw [← F.balanced (MM.rmul m (A.emb ξ)), ← MM.rmul_mul, hc ξ f, 
      MM.rmul_add_right, F.add_left, F.balanced, add_mul, F.add_right]
    abel
  · intro m ξ P
    simp only [kosAug0, MM.rmul_mul, sub_self]
  · intro m ξ P
    simp only [kosDiff2, A.bracket_self, F1.zero_ξ]
    abel
  · intro m ξ η P
    unfold kosDiff1
    simp only [← MM.rmul_mul, ← mul_assoc]
    rw [hb ξ η, MM.rmul_add_right, F.add_left, add_mul, F.add_right]
    abel

theorem part2 : Part2 := by
  intro R D Θ M G _ _ _ _ _ A MM F0 F1 actG ha hs h0 h1
  refine ⟨?_, ?_, ?_⟩
  · intro m P Q
    exact MM.rmul_mul m P Q
  · intro m ξ P Q
    simp only [kosDiff1, hs, h0, mul_assoc]
  · intro m ξ η P Q
    simp only [kosDiff2, ha, hs, h1, mul_assoc]


section
variable {n : Nat} {M : Type} [AddCommGroup M]

theorem sum_eq (f : Fin n → M) : sumFin n f = ∑ k, f k := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [Fin.sum_univ_succ, sumFin]
    exact congrArg (fun x => f 0 + x) (ih _)

def actHom (CM : CommDerivMod n M) (k : Fin n) : M →+ M where
  toFun m := CM.act m k
  map_zero' := CM.act_zero k
  map_add' x y := CM.act_add x y k

theorem diff_add (CM : CommDerivMod n M) (c e : KosChain n M) :
    kosDiffAll CM (c + e) = kosDiffAll CM c + kosDiffAll CM e := by
  funext I α
  simp only [kosDiffAll, sum_eq, Pi.add_apply, CM.act_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split
  · simp
  · split <;> simp [add_sub_add_comm]

theorem diff_zero (CM : CommDerivMod n M) :
    kosDiffAll CM (0 : KosChain n M) = 0 := by
  funext I α
  simp only [kosDiffAll, sum_eq, Pi.zero_apply, CM.act_zero, ite_self, sub_zero, smul_zero,
    Finset.sum_const_zero]

def diffHom (CM : CommDerivMod n M) : KosChain n M →+ KosChain n M where
  toFun := kosDiffAll CM
  map_zero' := diff_zero CM
  map_add' := diff_add CM

theorem diff_natural (CM : CommDerivMod n M) (L : M →+ M)
    (h : ∀ x k, L (CM.act x k) = CM.act (L x) k) (c : KosChain n M) :
    kosDiffAll CM (fun I α => L (c I α)) = fun I α => L (kosDiffAll CM c I α) := by
  funext I α
  simp only [kosDiffAll, sum_eq, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · simp
  · rw [map_zsmul, map_sub, h]
    split <;> simp

def tailCM (CM : CommDerivMod (n+1) M) : CommDerivMod n M where
  act x k := CM.act x k.succ
  act_add x y k := CM.act_add x y k.succ
  act_zero k := CM.act_zero k.succ
  act_comm x i j := CM.act_comm x i.succ j.succ

def slice (c : KosChain (n+1) M) (b : Bool) (a : Nat) : KosChain n M :=
  fun I α => c (Fin.cons b I) (Fin.cons a α)

def unslice (c : Bool → Nat → KosChain n M) : KosChain (n+1) M :=
  fun I α => c (I 0) (α 0) (Fin.tail I) (Fin.tail α)

omit [AddCommGroup M] in
theorem slice_unslice (c : Bool → Nat → KosChain n M) (b : Bool) (a : Nat) :
    slice (unslice c) b a = c b a := by
  funext I α
  simp [slice, unslice]

omit [AddCommGroup M] in
theorem unslice_slice (c : KosChain (n+1) M) : unslice (slice c) = c := by
  funext I α
  simp [slice, unslice, Fin.cons_self_tail]

omit [AddCommGroup M] in
theorem slice_ext {c e : KosChain (n+1) M} (h : ∀ b a, slice c b a = slice e b a) : c = e := by
  rw [← unslice_slice c, ← unslice_slice e]
  congr 1
  funext b a
  exact h b a

def headAct (CM : CommDerivMod (n+1) M) : KosChain n M →+ KosChain n M where
  toFun c I α := CM.act (c I α) 0
  map_zero' := by funext I α; exact CM.act_zero 0
  map_add' c e := by funext I α; exact CM.act_add _ _ _

def shift {X : Type} [AddCommGroup X] (c : Nat → X) (a : Nat) :=
  if a = 0 then 0 else c (a-1)

def coord {X : Type} [AddCommGroup X] (A : X →+ X) (c : Nat → X) (a : Nat) :=
  A (c a) - shift c a

theorem setBit_cons_zero (b : Bool) (I : Fin n → Bool) (b' : Bool) :
    setBit (Fin.cons b I) 0 b' = Fin.cons b' I := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [setBit]

theorem setBit_cons_succ (b : Bool) (I : Fin n → Bool) (k : Fin n) (b' : Bool) :
    setBit (Fin.cons b I) k.succ b' = Fin.cons b (setBit I k b') := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [setBit, Ne.symm (Fin.succ_ne_zero k)]

theorem dec_cons_zero (a : Nat) (α : Fin n → Nat) :
    decCoord (Fin.cons a α) 0 = Fin.cons (a-1) α := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [decCoord]

theorem dec_cons_succ (a : Nat) (α : Fin n → Nat) (k : Fin n) :
    decCoord (Fin.cons a α) k.succ = Fin.cons a (decCoord α k) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [decCoord, Ne.symm (Fin.succ_ne_zero k)]

theorem sign_zero (I : Fin (n+1) → Bool) : kosSign I 0 = 1 := rfl

theorem sign_succ_false (I : Fin n → Bool) (k : Fin n) :
    kosSign (Fin.cons false I) k.succ = kosSign I k := by
  rcases k with ⟨k,hk⟩
  simp [kosSign, countBefore]

theorem sign_succ_true (I : Fin n → Bool) (k : Fin n) :
    kosSign (Fin.cons true I) k.succ = -kosSign I k := by
  rcases k with ⟨k,hk⟩
  simp only [kosSign, Fin.succ, countBefore]
  change (if (1 + countBefore I ⟨k,hk⟩) % 2 = 0 then (1:ℤ) else -1) =
    -(if countBefore I ⟨k,hk⟩ % 2 = 0 then 1 else -1)
  split <;> split <;> omega

theorem slice_diff_false (CM : CommDerivMod (n+1) M) (c : KosChain (n+1) M) (a : Nat) :
    slice (kosDiffAll CM c) false a =
    coord (headAct CM) (slice c true) a + kosDiffAll (tailCM CM) (slice c false a) := by
  funext I α
  simp only [slice, kosDiffAll, sum_eq, Fin.sum_univ_succ, Fin.cons_zero,
    Bool.false_eq_true, if_false, sign_zero, one_zsmul, setBit_cons_zero, dec_cons_zero,
    Fin.cons_succ, setBit_cons_succ, dec_cons_succ, sign_succ_false, Pi.add_apply]
  unfold coord shift
  change _ = (CM.act (c (Fin.cons true I) (Fin.cons a α)) 0 -
    (if a = 0 then 0 else slice c true (a-1)) I α) + _
  rw [show (if a = 0 then (0 : KosChain n M) else slice c true (a-1)) I α =
      (if a = 0 then 0 else c (Fin.cons true I) (Fin.cons (a-1) α)) by
    split <;> rfl]
  rfl

theorem slice_diff_true (CM : CommDerivMod (n+1) M) (c : KosChain (n+1) M) (a : Nat) :
    slice (kosDiffAll CM c) true a = -kosDiffAll (tailCM CM) (slice c true a) := by
  funext I α
  simp only [slice, kosDiffAll, sum_eq, Fin.sum_univ_succ, Fin.cons_zero,
    if_true, zero_add, Fin.cons_succ, setBit_cons_succ, dec_cons_succ,
    sign_succ_true, Pi.neg_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp [tailCM]

theorem head_comm (CM : CommDerivMod (n+1) M) (c : KosChain n M) :
    kosDiffAll (tailCM CM) (headAct CM c) = headAct CM (kosDiffAll (tailCM CM) c) := by
  exact diff_natural (tailCM CM) (actHom CM 0) (fun x k => CM.act_comm x k.succ 0) c

theorem diff_coord (CM : CommDerivMod (n+1) M) (c : Nat → KosChain n M) (a : Nat) :
    kosDiffAll (tailCM CM) (coord (headAct CM) c a) =
      coord (headAct CM) (fun i => kosDiffAll (tailCM CM) (c i)) a := by
  change diffHom (tailCM CM) _ = _
  rw [coord, map_sub]
  change kosDiffAll (tailCM CM) _ - kosDiffAll (tailCM CM) _ = _
  rw [head_comm, coord]
  congr 1
  unfold shift
  split <;> simp only [diff_zero]


theorem diff_sq (n : Nat) (CM : CommDerivMod n M) (c : KosChain n M) :
    kosDiffAll CM (kosDiffAll CM c) = 0 := by
  induction n with
  | zero =>
    funext I α
    rfl
  | succ n ih =>
    apply slice_ext
    intro b a
    cases b
    · rw [slice_diff_false, slice_diff_false]
      have ht : slice (kosDiffAll CM c) true =
          fun i => -kosDiffAll (tailCM CM) (slice c true i) := by
        funext i
        exact slice_diff_true CM c i
      rw [ht, diff_add, diff_coord, ih]
      simp only [add_zero]
      unfold coord shift
      rw [map_neg]
      split <;> simp <;> rfl
    · rw [slice_diff_true, slice_diff_true]
      change -diffHom (tailCM CM) (-kosDiffAll (tailCM CM) (slice c true a)) = _
      rw [map_neg]
      change -(-kosDiffAll (tailCM CM) (kosDiffAll (tailCM CM) (slice c true a))) = _
      rw [ih]
      simp
      rfl

theorem pop_cons (b : Bool) (I : Fin n → Bool) :
    popcount (Fin.cons b I) = (if b then 1 else 0) + popcount I := by
  simp [popcount]

theorem pop_set (I : Fin n → Bool) (k : Fin n) (hk : I k = false) :
    popcount (setBit I k true) = popcount I + 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [← Fin.cons_self_tail I] at hk ⊢
    refine Fin.cases ?_ (fun j => ?_) k hk
    · intro h
      simp only [Fin.cons_zero] at h
      simp [setBit_cons_zero, pop_cons, h]
      omega
    · intro h
      simp only [Fin.cons_succ] at h
      rw [setBit_cons_succ, pop_cons, pop_cons, ih _ _ h]
      omega

theorem diff_degree (CM : CommDerivMod n M) (c : KosChain n M) (p : Nat)
    (h : InDegree c (p+1)) : InDegree (kosDiffAll CM c) p := by
  intro I α hi
  unfold kosDiffAll
  rw [sum_eq]
  apply Finset.sum_eq_zero
  intro k _
  cases hk : I k
  · rw [if_neg (by simp)]
    have hn : popcount (setBit I k true) ≠ p+1 := by rw [pop_set I k hk]; omega
    simp [h _ _ hn, CM.act_zero]
  · simp

theorem dec_comm (α : Fin n → Nat) (k r : Fin n) :
    decCoord (decCoord α k) r = decCoord (decCoord α r) k := by
  funext i
  by_cases hk : i = k <;> by_cases hr : i = r <;> simp_all [decCoord]

theorem diff_shift (CM : CommDerivMod n M) (c : KosChain n M) (r : Fin n) :
    kosDiffAll CM (kosRmulDeriv c r) = kosRmulDeriv (kosDiffAll CM c) r := by
  funext I α
  unfold kosDiffAll kosRmulDeriv
  by_cases hr : α r = 0
  · rw [if_pos hr, sum_eq]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = r
    · subst k
      simp [hr, CM.act_zero]
    · simp [hr, decCoord, Ne.symm hk, CM.act_zero]
  · rw [if_neg hr]
    simp only [sum_eq]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = r
    · subst k
      simp only [hr, if_false]
    · have h1 : decCoord α k r = α r := by simp [decCoord, Ne.symm hk]
      have h2 : decCoord α r k = α k := by simp [decCoord, hk]
      simp only [hr, if_false, h1, h2, dec_comm α k r]

theorem dual_cons (b : Bool) (I : Fin n → Bool) :
    deRhamDual (Fin.cons b I) = Fin.cons (!b) (deRhamDual I) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [deRhamDual]

theorem dual_pop (I : Fin n → Bool) : popcount (deRhamDual I) + popcount I = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail I, dual_cons, pop_cons, pop_cons]
    have h := ih (Fin.tail I)
    cases I 0 <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, if_true, if_false, zero_add] <;> omega

theorem dual_invol (I : Fin n → Bool) : deRhamDual (deRhamDual I) = I := by
  funext k
  simp [deRhamDual]

theorem dual_set (J : Fin n → Bool) (k : Fin n) :
    deRhamDual (setBit J k false) = setBit (deRhamDual J) k true := by
  funext i
  by_cases h : i = k <;> simp [deRhamDual, setBit, h]

theorem part3 : Part3 := by
  intro n M _ CM c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I α
    rw [diff_sq]
    rfl
  · exact diff_degree CM c
  · intro r I α
    rw [diff_shift]
  · intro L ha hc I α
    let LH : M →+ M :=
      { toFun := L
        map_zero' := by have h := ha 0 0; simp at h; exact h
        map_add' := ha }
    exact congrFun (congrFun (diff_natural CM LH hc c) I) α
  · intro I
    exact ⟨dual_invol I, dual_pop I⟩
  · intro J α
    unfold twistedDRDiff kosDiffAll
    congr 1
    funext k
    cases h : J k <;> simp [deRhamDual, h, dual_set]


end

section
variable {X : Type} [AddCommGroup X]

def back (A : X →+ X) (c : Nat → X) : Nat → Nat → X
  | 0, _ => 0
  | L+1, a => A (back A c L (a+1)) - c (a+1)

def evalSeq (A : X →+ X) (c : Nat → X) (L : Nat) : X :=
  c 0 - A (back A c L 0)

def embedSeq (x : X) (a : Nat) : X :=
  if a = 0 then x else 0

theorem back_add (A : X →+ X) (c e : Nat → X) (L a : Nat) :
    back A (fun i => c i + e i) L a = back A c L a + back A e L a := by
  induction L generalizing a with
  | zero => simp [back]
  | succ L ih => simp [back, ih, add_sub_add_comm]

theorem back_comm (A d : X →+ X) (h : ∀ x, d (A x) = A (d x))
    (c : Nat → X) (L a : Nat) :
    back A (fun i => d (c i)) L a = d (back A c L a) := by
  induction L generalizing a with
  | zero => simp [back]
  | succ L ih => simp [back, ih, h]

theorem eval_add (A : X →+ X) (c e : Nat → X) (L : Nat) :
    evalSeq A (fun i => c i + e i) L = evalSeq A c L + evalSeq A e L := by
  simp [evalSeq, back_add, add_sub_add_comm]

theorem eval_comm (A d : X →+ X) (h : ∀ x, d (A x) = A (d x))
    (c : Nat → X) (L : Nat) :
    evalSeq A (fun i => d (c i)) L = d (evalSeq A c L) := by
  simp [evalSeq, back_comm A d h, h]

theorem back_stable (A : X →+ X) (c : Nat → X) (L a : Nat)
    (h : c (a+L+1) = 0) :
    back A c (L+1) a = back A c L a := by
  induction L generalizing a with
  | zero => simp [back, h]
  | succ L ih =>
    change A (back A c (L+1) (a+1)) - c (a+1) = A (back A c L (a+1)) - c (a+1)
    rw [ih (a+1) (by convert h using 2; omega)]

theorem coord_back (A : X →+ X) (c : Nat → X) (L : Nat)
    (hc : ∀ a, L ≤ a → c a = 0) (a : Nat) :
    coord A (back A c L) a = c a - embedSeq (evalSeq A c L) a := by
  cases a with
  | zero => simp [coord, shift, evalSeq, embedSeq]
  | succ a =>
    have h := back_stable A c L a (hc _ (by omega))
    rw [back] at h
    simp only [coord, shift, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, embedSeq, sub_zero]
    rw [← h]
    abel

theorem back_coord (A : X →+ X) (c : Nat → X) (L a : Nat)
    (h : c (a+L) = 0) :
    back A (coord A c) L a = c a := by
  induction L generalizing a with
  | zero => simpa [back] using h.symm
  | succ L ih =>
    rw [back, ih (a+1) (by convert h using 2; omega)]
    simp [coord, shift]

theorem eval_coord (A : X →+ X) (c : Nat → X) (L : Nat)
    (h : c L = 0) :
    evalSeq A (coord A c) L = 0 := by
  rw [evalSeq, back_coord A c L 0 (by simpa using h)]
  simp [coord, shift]

end

section
variable {n : Nat} {M : Type} [AddCommGroup M]

theorem slice_add (c e : KosChain (n+1) M) (b : Bool) (a : Nat) :
    slice (c+e) b a = slice c b a + slice e b a := rfl

theorem slice_sub (c e : KosChain (n+1) M) (b : Bool) (a : Nat) :
    slice (c-e) b a = slice c b a - slice e b a := rfl

theorem bound_head {c : KosChain (n+1) M} {B : Nat} (hc : HasBound c B)
    (b : Bool) (a : Nat) (ha : B ≤ a) : slice c b a = 0 := by
  funext I α
  exact hc _ _ ⟨0, by simpa using ha⟩

theorem bound_tail {c : KosChain (n+1) M} {B : Nat} (hc : HasBound c B)
    (b : Bool) (a : Nat) : HasBound (slice c b a) B := by
  intro I α h
  obtain ⟨k,hk⟩ := h
  exact hc _ _ ⟨k.succ, by simpa using hk⟩

theorem bound_back (CM : CommDerivMod (n+1) M) {c : KosChain (n+1) M}
    {B : Nat} (hc : HasBound c B) (L a : Nat) :
    HasBound (back (headAct CM) (slice c false) L a) B := by
  induction L generalizing a with
  | zero => intro I α h; rfl
  | succ L ih =>
    intro I α h
    change CM.act (back (headAct CM) (slice c false) L (a+1) I α) 0 -
      slice c false (a+1) I α = 0
    rw [ih _ _ _ h, bound_tail hc false (a+1) _ _ h, CM.act_zero, sub_zero]

theorem bound_eval (CM : CommDerivMod (n+1) M) {c : KosChain (n+1) M}
    {B : Nat} (hc : HasBound c B) (L : Nat) :
    HasBound (evalSeq (headAct CM) (slice c false) L) B := by
  intro I α h
  change slice c false 0 I α -
    CM.act (back (headAct CM) (slice c false) L 0 I α) 0 = 0
  rw [bound_tail hc false 0 _ _ h, bound_back CM hc L 0 _ _ h, CM.act_zero, sub_zero]

theorem degree_back (CM : CommDerivMod (n+1) M) {c : KosChain (n+1) M}
    {p : Nat} (hc : InDegree c p) (L a : Nat) :
    InDegree (back (headAct CM) (slice c false) L a) p := by
  induction L generalizing a with
  | zero => intro I α h; rfl
  | succ L ih =>
    intro I α h
    change CM.act (back (headAct CM) (slice c false) L (a+1) I α) 0 -
      slice c false (a+1) I α = 0
    rw [ih _ _ _ h, CM.act_zero]
    have hh : slice c false (a+1) I α = 0 := hc _ _ (by simpa [pop_cons] using h)
    rw [hh, sub_zero]

theorem degree_eval (CM : CommDerivMod (n+1) M) {c : KosChain (n+1) M}
    {p : Nat} (hc : InDegree c p) (L : Nat) :
    InDegree (evalSeq (headAct CM) (slice c false) L) p := by
  intro I α h
  change slice c false 0 I α -
    CM.act (back (headAct CM) (slice c false) L 0 I α) 0 = 0
  have hh : slice c false 0 I α = 0 := hc _ _ (by simpa [pop_cons] using h)
  rw [hh, degree_back CM hc L 0 _ _ h, CM.act_zero, sub_zero]


theorem eval_embed {X : Type} [AddCommGroup X] (A : X →+ X) (x : X) (L : Nat) :
    evalSeq A (embedSeq x) L = x := by
  have hz : ∀ a, back A (embedSeq x) L a = 0 := by
    induction L with
    | zero => intro a; rfl
    | succ L ih => intro a; simp [back, ih, embedSeq]
  simp [evalSeq, embedSeq, hz]

end

section
variable {n : Nat} {M : Type} [AddCommGroup M]

def reduceChain (CM : CommDerivMod (n+1) M) (L : Nat) (c : KosChain (n+1) M) :=
  evalSeq (headAct CM) (slice c false) L

def liftChain (x : KosChain n M) : KosChain (n+1) M :=
  unslice (fun b a => if b then 0 else embedSeq x a)

theorem reduce_lift (CM : CommDerivMod (n+1) M) (L : Nat) (x : KosChain n M) :
    reduceChain CM L (liftChain x) = x := by
  unfold reduceChain liftChain
  have he : slice (unslice (fun b a => if b then 0 else embedSeq x a)) false =
      embedSeq x := by
    funext a
    rw [slice_unslice]
    rfl
  rw [he, eval_embed]

theorem reduce_diff (CM : CommDerivMod (n+1) M) (B : Nat) (c : KosChain (n+1) M)
    (hc : HasBound c B) :
    reduceChain CM (B+1) (kosDiffAll CM c) =
      kosDiffAll (tailCM CM) (reduceChain CM (B+1) c) := by
  unfold reduceChain
  have he : slice (kosDiffAll CM c) false =
      fun i => coord (headAct CM) (slice c true) i +
        kosDiffAll (tailCM CM) (slice c false i) := by
    funext a
    exact slice_diff_false CM c a
  rw [he, eval_add, eval_coord _ _ _ (bound_head hc true _ (by omega)), zero_add]
  exact eval_comm (headAct CM) (diffHom (tailCM CM)) (head_comm CM) (slice c false) (B+1)

def homLift (CM : CommDerivMod (n+1) M) (L : Nat)
    (H : KosChain n M → KosChain n M) (c : KosChain (n+1) M) :=
  unslice (fun b a => if b then back (headAct CM) (slice c false) L a
    else embedSeq (H (reduceChain CM L c)) a)

theorem homLift_false (CM : CommDerivMod (n+1) M) (L : Nat)
    (H : KosChain n M → KosChain n M) (c : KosChain (n+1) M) (a : Nat) :
    slice (homLift CM L H c) false a = embedSeq (H (reduceChain CM L c)) a := by
  rw [homLift, slice_unslice]
  rfl

theorem homLift_true (CM : CommDerivMod (n+1) M) (L : Nat)
    (H : KosChain n M → KosChain n M) (c : KosChain (n+1) M) (a : Nat) :
    slice (homLift CM L H c) true a = back (headAct CM) (slice c false) L a := by
  rw [homLift, slice_unslice]
  rfl

theorem lift_hom_identity (CM : CommDerivMod (n+1) M) (B : Nat)
    (ε : KosChain n M → M) (s : M → KosChain n M) (H : KosChain n M → KosChain n M)
    (hH : ∀ c, HasBound c B →
      kosDiffAll (tailCM CM) (H c) + H (kosDiffAll (tailCM CM) c) = c - s (ε c))
    (c : KosChain (n+1) M) (hc : HasBound c B) :
    kosDiffAll CM (homLift CM (B+1) H c) + homLift CM (B+1) H (kosDiffAll CM c) =
      c - liftChain (s (ε (reduceChain CM (B+1) c))) := by
  apply slice_ext
  intro b a
  rw [slice_add, slice_sub, liftChain, slice_unslice]
  cases b
  · rw [slice_diff_false, homLift_false, homLift_false, reduce_diff CM B c hc]
    have ht : slice (homLift CM (B+1) H c) true =
        back (headAct CM) (slice c false) (B+1) := by
      funext a
      exact homLift_true CM (B+1) H c a
    rw [ht, coord_back _ _ _ (fun a ha => bound_head hc false a (by omega))]
    change (slice c false a - embedSeq (reduceChain CM (B+1) c) a) +
      kosDiffAll (tailCM CM) (embedSeq (H (reduceChain CM (B+1) c)) a) +
      embedSeq (H (kosDiffAll (tailCM CM) (reduceChain CM (B+1) c))) a =
      slice c false a - embedSeq (s (ε (reduceChain CM (B+1) c))) a
    have h := hH (reduceChain CM (B+1) c) (bound_eval CM hc (B+1))
    by_cases ha : a = 0
    · simp only [embedSeq, ha, if_true]
      rw [add_assoc, h]
      abel
    · simp [embedSeq, ha, diff_zero]
  · rw [slice_diff_true, homLift_true, homLift_true]
    have he : slice (kosDiffAll CM c) false = fun a =>
        coord (headAct CM) (slice c true) a + kosDiffAll (tailCM CM) (slice c false a) := by
      funext a
      exact slice_diff_false CM c a
    rw [he, back_add, back_coord _ _ _ _ (bound_head hc true _ (by omega))]
    have h := back_comm (headAct CM) (diffHom (tailCM CM)) (head_comm CM)
      (slice c false) (B+1) a
    change back (headAct CM) (fun i => kosDiffAll (tailCM CM) (slice c false i)) (B+1) a =
      kosDiffAll (tailCM CM) (back (headAct CM) (slice c false) (B+1) a) at h
    rw [h]
    change -_ + (_ + _) = _ - 0
    abel

theorem contract (n : Nat) (CM : CommDerivMod n M) (B : Nat) :
    ∃ (ε : KosChain n M → M) (s : M → KosChain n M) (H : KosChain n M → KosChain n M),
      (∀ m, ε (s m) = m) ∧
      (∀ c, HasBound c B → ε (kosDiffAll CM c) = 0) ∧
      (∀ c, HasBound c B → kosDiffAll CM (H c) + H (kosDiffAll CM c) = c - s (ε c)) ∧
      (∀ c p, InDegree c (p+1) → ε c = 0) := by
  induction n with
  | zero =>
    refine ⟨fun c => c Fin.elim0 Fin.elim0, fun m _ _ => m, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro m; rfl
    · intro c hc; rfl
    · intro c hc
      funext I α
      have hI : I = Fin.elim0 := by funext k; exact Fin.elim0 k
      have hα : α = Fin.elim0 := by funext k; exact Fin.elim0 k
      subst I
      subst α
      change (0:M) + 0 = c Fin.elim0 Fin.elim0 - c Fin.elim0 Fin.elim0
      simp
    · intro c p h
      exact h _ _ (by simp [popcount])
  | succ n ih =>
    obtain ⟨ε, s, H, hs, he, hh, hp⟩ := ih (tailCM CM)
    refine ⟨fun c => ε (reduceChain CM (B+1) c), fun m => liftChain (s m),
      homLift CM (B+1) H, ?_, ?_, ?_, ?_⟩
    · intro m
      change ε (reduceChain CM (B+1) (liftChain (s m))) = m
      rw [reduce_lift, hs]
    · intro c hc
      change ε (reduceChain CM (B+1) (kosDiffAll CM c)) = 0
      rw [reduce_diff CM B c hc]
      exact he _ (bound_eval CM hc (B+1))
    · exact lift_hom_identity CM B ε s H hh
    · intro c p hc
      exact hp _ p (degree_eval CM hc (B+1))

theorem part4 : Part4 := by
  intro n M _ CM B
  obtain ⟨ε,s,H,hs,he,hh,hp⟩ := contract n CM B
  refine ⟨ε,s,H,hs,he,?_,?_⟩
  · intro c hc I α
    exact congrFun (congrFun (hh c hc) I) α
  · intro c p hc hd hdc
    have h0b : HasBound (0 : KosChain n M) B := by intro I α h; rfl
    have h0d : InDegree (0 : KosChain n M) (p+1) := by intro I α h; rfl
    have hz : kosDiffAll CM c = 0 := by funext I α; exact hdc I α
    have h1 := hh c hc
    have h2 := hh 0 h0b
    rw [hz, hp c p hd] at h1
    rw [diff_zero, hp 0 p h0d] at h2
    refine ⟨H c - H 0, ?_⟩
    have heq : kosDiffAll CM (H c - H 0) = c := by
      change diffHom CM (H c - H 0) = c
      rw [map_sub]
      change kosDiffAll CM (H c) - kosDiffAll CM (H 0) = c
      rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h2]
      abel
    intro I α
    exact congrFun (congrFun heq I) α

end
end OMA.Aux_mo_412058

theorem OMA.solution : type_of% @OMA.S_mo_412058.main := by
  exact ⟨OMA.Aux_mo_412058.part1, OMA.Aux_mo_412058.part2, OMA.Aux_mo_412058.part3,
    OMA.Aux_mo_412058.part4⟩
