import OMAStatements.S_mo_74589
import Mathlib

open OMA.S_mo_74589 Polynomial
open scoped BigOperators

namespace OMA.P_mo_74589

theorem sum_eq (m : Nat) (f : Fin m → Nat) : finSumNat m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSumNat]
  | succ m ih => rw [finSumNat, Fin.sum_univ_castSucc, ih]; rfl

theorem prime_of_mod {p : Nat} (hp : IsPrimeMod p) : Nat.Prime p := by
  apply Nat.prime_iff.mpr
  refine ⟨by have := hp.1; omega, by simpa using (show p ≠ 1 by have := hp.1; omega), ?_⟩
  simpa only [Nat.dvd_iff_mod_eq_zero] using hp.2

noncomputable def poly (p : Nat) : List Nat → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * poly p cs

theorem eval_cast (p : Nat) (cs : List Nat) (x : Nat) :
    (poly p cs).eval (x : ZMod p) = (evalPolyMod p cs x : ZMod p) := by
  induction cs <;> simp [poly, evalPolyMod, *, ZMod.natCast_mod]

theorem degree_le (p : Nat) (cs : List Nat) : (poly p cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [poly]
    | cons a as =>
      refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      have hx : (X : (ZMod p)[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [List.length_cons] at *
      omega

theorem zero_coeffs (p : Nat) (cs : List Nat) (h : poly p cs = 0) : allZeroMod p cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, ih (Polynomial.ext fun i => ?_)⟩
    · have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
      simp [poly, coeff_add, coeff_X_mul_zero, ZMod.natCast_eq_zero_iff,
        Nat.dvd_iff_mod_eq_zero] at hc
      exact hc
    · simpa [poly, coeff_add, coeff_X_mul, coeff_C_succ] using
        congrArg (fun q : (ZMod p)[X] => q.coeff (i + 1)) h

theorem roots_le {p : Nat} (hp : IsPrimeMod p) (q : (ZMod p)[X]) (hq : q ≠ 0)
    (s : Finset (Fin p)) (hs : ∀ r ∈ s, q.eval (r.val : ZMod p) = 0) :
    s.card ≤ q.natDegree := by
  letI : Fact (Nat.Prime p) := ⟨prime_of_mod hp⟩
  classical
  refine (Finset.card_le_card_of_injOn (fun r : Fin p => (r.val : ZMod p))
    (t := q.roots.toFinset) ?_ ?_).trans ((Multiset.toFinset_card_le _).trans (card_roots' q))
  · exact fun r hr => Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (hs r hr))
  · intro r _ t _ h
    exact Fin.ext ((ZMod.val_natCast_of_lt r.isLt).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt t.isLt)))

theorem eval_lt {p : Nat} (hp : 0 < p) (cs : List Nat) (x : Nat) :
    evalPolyMod p cs x < p := by
  cases cs <;> simp [evalPolyMod, hp, Nat.mod_lt]

theorem count_le (p d : Nat) : ∀ n g H P, sumCheckCount p d n g H P ≤ p ^ n := by
  intro n
  induction n with
  | zero => intro g H P; simp only [sumCheckCount, pow_zero]; split <;> omega
  | succ n ih =>
    intro g H P
    obtain ⟨s, next⟩ := P
    rw [sumCheckCount]
    split
    · rw [sum_eq, pow_succ, mul_comm]
      exact (Finset.sum_le_sum fun r _ => ih _ _ _).trans_eq (by simp)
    · exact Nat.zero_le _

theorem complete {p d : Nat} (hp : 1 < p) : ∀ n g H, HasIndivDeg p d hp n g →
    boolSum p hp n g = H % p → ∃ P, sumCheckCount p d n g H P = p ^ n := by
  intro n
  induction n with
  | zero => intro g H _ h; exact ⟨(), by simp [sumCheckCount, ← h, boolSum]⟩
  | succ n ih =>
    intro g H hdeg h
    obtain ⟨⟨s, hs, he⟩, hn⟩ := hdeg
    have hmod r : evalPolyMod p s r % p = evalPolyMod p s r :=
      Nat.mod_eq_of_lt (eval_lt (by omega) s r)
    choose next hnext using fun r : Fin p =>
      ih (fun t => g (r, t)) (evalPolyMod p s r.val) (hn r) (by rw [hmod, he])
    have hpass : (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p := by
      rw [he ⟨0, by omega⟩, he ⟨1, hp⟩]; exact h
    exact ⟨(s, next), by simp [sumCheckCount, hs, hpass, sum_eq, hnext, pow_succ, mul_comm]⟩

set_option maxHeartbeats 2000000 in
theorem sound {p d : Nat} (hp : IsPrimeMod p) : ∀ n g H, HasIndivDeg p d hp.1 n g →
    boolSum p hp.1 n g ≠ H % p → ∀ P, p * sumCheckCount p d n g H P ≤ n * d * p ^ n := by
  intro n
  induction n with
  | zero => intro g H _ h P; simp only [boolSum] at h; simp [sumCheckCount, h]
  | succ n ih =>
    intro g H hdeg h P
    obtain ⟨s, next⟩ := P
    obtain ⟨⟨t, ht, he⟩, hn⟩ := hdeg
    rw [sumCheckCount]
    split
    next hs =>
      have hpos : 0 < p := by have := hp.1; omega
      have hcast (x : Nat) : (poly p s).eval (x : ZMod p) = (poly p t).eval (x : ZMod p) ↔
          evalPolyMod p s x = evalPolyMod p t x := by
        rw [eval_cast, eval_cast, ZMod.natCast_eq_natCast_iff',
          Nat.mod_eq_of_lt (eval_lt hpos s x), Nat.mod_eq_of_lt (eval_lt hpos t x)]
      have hne : poly p s - poly p t ≠ 0 := by
        intro hz
        apply h
        rw [← hs.2]
        simp only [boolSum]
        rw [← he ⟨0, by omega⟩, ← he ⟨1, hp.1⟩]
        have heq := sub_eq_zero.mp hz
        rw [(hcast 0).mp (by rw [heq]), (hcast 1).mp (by rw [heq])]
      let a := Finset.univ.filter (fun r : Fin p => evalPolyMod p s r.val = evalPolyMod p t r.val)
      have ds : (poly p s).natDegree ≤ d := (degree_le p s).trans (by have := hs.1; omega)
      have dt : (poly p t).natDegree ≤ d := (degree_le p t).trans (by omega)
      have ha : a.card ≤ d :=
        (roots_le hp _ hne a (fun r hr => by
          rw [eval_sub, sub_eq_zero, hcast]
          exact (Finset.mem_filter.mp hr).2)).trans
          (by simpa only [max_self] using natDegree_sub_le_of_le ds dt)
      rw [sum_eq, Finset.mul_sum]
      calc
        _ ≤ ∑ r : Fin p, ((if r ∈ a then p * p ^ n else 0) + n * d * p ^ n) := by
          apply Finset.sum_le_sum; intro r _
          by_cases hr : r ∈ a
          · simp only [if_pos hr]
            exact (Nat.mul_le_mul_left _ (count_le p d n _ _ _)).trans (Nat.le_add_right ..)
          · simp only [if_neg hr, zero_add]
            apply ih _ _ (hn r)
            rw [← he, Nat.mod_eq_of_lt (eval_lt hpos s _)]
            exact fun e => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm⟩)
        _ = a.card * (p * p ^ n) + p * (n * d * p ^ n) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [Nat.mul_comm]
        _ ≤ d * (p * p ^ n) + p * (n * d * p ^ n) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _
        _ = (n + 1) * d * p ^ (n + 1) := by rw [pow_succ]; ring
    next => simp

theorem qbf (φ : QBF) (ρ : Nat → Bool) :
    arithQBF φ (fun v => if ρ v then 1 else 0) = if evalQBF φ ρ then 1 else 0 := by
  have env (ρ : Nat → Bool) (v : Nat) (b : Bool) :
      envSet (fun u => if ρ u then (1 : Int) else 0) v (if b then 1 else 0) =
        fun u => if envSet ρ v b u then 1 else 0 := by
    funext u; by_cases h : u = v <;> simp [envSet, h]
  induction φ generalizing ρ with
  | var => rfl
  | not φ ih =>
    simp only [arithQBF, evalQBF, ih]
    by_cases h : evalQBF φ ρ = true <;> simp_all
  | and φ ψ ih jh =>
    simp only [arithQBF, evalQBF, ih, jh]
    by_cases h : evalQBF φ ρ = true <;> by_cases j : evalQBF ψ ρ = true <;> simp_all
  | or φ ψ ih jh =>
    simp only [arithQBF, evalQBF, ih, jh]
    by_cases h : evalQBF φ ρ = true <;> by_cases j : evalQBF ψ ρ = true <;> simp_all
  | all v φ ih =>
    have h0 := env ρ v false
    have h1 := env ρ v true
    simp only [Bool.false_eq_true, if_false, ↓reduceIte] at h0 h1
    simp only [arithQBF, evalQBF, h0, h1, ih]
    by_cases h : evalQBF φ (envSet ρ v false) = true <;>
      by_cases j : evalQBF φ (envSet ρ v true) = true <;> simp_all
  | ex v φ ih =>
    have h0 := env ρ v false
    have h1 := env ρ v true
    simp only [Bool.false_eq_true, if_false, ↓reduceIte] at h0 h1
    simp only [arithQBF, evalQBF, h0, h1, ih]
    by_cases h : evalQBF φ (envSet ρ v false) = true <;>
      by_cases j : evalQBF φ (envSet ρ v true) = true <;> simp_all

theorem max_upper {M : Nat} (f : Fin M → Nat) (r : Fin M) : f r ≤ finMaxNat M f := by
  induction M with
  | zero => exact Fin.elim0 r
  | succ M ih =>
    rw [finMaxNat]
    refine Fin.lastCases ?_ (fun i => ?_) r
    · exact le_max_right _ _
    · exact (ih (fun j => f j.castSucc) i).trans (le_max_left _ _)

theorem max_attain {M : Nat} (hM : 0 < M) (f : Fin M → Nat) :
    ∃ r, f r = finMaxNat M f := by
  induction M with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero => exact ⟨0, by simp [finMaxNat, Fin.ext_iff]⟩
    | succ M =>
      obtain ⟨r, hr⟩ := ih (by omega) (fun i => f i.castSucc)
      rw [finMaxNat, ← hr]
      rcases le_total (f r.castSucc) (f (Fin.last (M + 1))) with h | h
      · exact ⟨_, (max_eq_right h).symm⟩
      · exact ⟨_, (max_eq_left h).symm⟩

theorem optimum {R M : Nat} (hM : 0 < M) : ∀ k (V : AMVerifier R M k),
    (∀ P, amCount R M k V P ≤ amOptCount R M k V) ∧
    ∃ P, amCount R M k V P = amOptCount R M k V := by
  intro k
  induction k with
  | zero => intro V; exact ⟨fun _ => le_rfl, ⟨(), rfl⟩⟩
  | succ k ih =>
    intro V
    constructor
    · rintro ⟨m, next⟩
      rw [amCount, amOptCount]
      refine le_trans ?_ (max_upper (fun a => finSumNat R (fun r => amOptCount R M k (V a r))) m)
      rw [sum_eq, sum_eq]
      exact Finset.sum_le_sum fun r _ => (ih (V m r)).1 (next r)
    · obtain ⟨m, hm⟩ := max_attain hM (fun m => finSumNat R (fun r => amOptCount R M k (V m r)))
      choose next hn using fun r => (ih (V m r)).2
      exact ⟨(m, next), by simpa only [amCount, amOptCount, hn] using hm⟩

theorem reject_count (R M : Nat) : ∀ k P, amCount R M k (amReject R M k) P = 0 := by
  intro k
  induction k with
  | zero => intro P; rfl
  | succ k ih => rintro ⟨m, next⟩; simp [amCount, amReject, sum_eq, ih]

theorem decode_length (p len c : Nat) : (decodePoly p len c).length = len := by
  induction len generalizing c <;> simp [decodePoly, *]

theorem translate (p d : Nat) : ∀ n g H P, ∃ Q,
    amCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) P = sumCheckCount p d n g H Q := by
  intro n
  induction n with
  | zero =>
    intro g H P
    refine ⟨(), ?_⟩
    by_cases h : g () % p = H % p <;> simp [amCount, sumCheckAMVerifier, sumCheckCount, h]
  | succ n ih =>
    intro g H P
    obtain ⟨m, next⟩ := P
    choose Q hQ using fun r : Fin p =>
      ih (fun t => g (r, t)) (evalPolyMod p (decodePoly p (d + 1) m.val) r.val) (next r)
    refine ⟨(decodePoly p (d + 1) m.val, Q), ?_⟩
    by_cases h : (evalPolyMod p (decodePoly p (d + 1) m.val) 0 +
      evalPolyMod p (decodePoly p (d + 1) m.val) 1) % p = H % p
    · simp only [amCount, sumCheckAMVerifier, sumCheckCount, decode_length, le_refl,
        h, and_self, if_true]
      exact congrArg (finSumNat p) (funext hQ)
    · simp only [amCount, sumCheckAMVerifier, sumCheckCount, h, and_false, if_false,
        reject_count, sum_eq, Finset.sum_const_zero]

theorem encode {p : Nat} (hp : 0 < p) : ∀ len (s : List Nat), s.length ≤ len →
    ∃ c : Fin (p ^ len), ∀ x, evalPolyMod p (decodePoly p len c.val) x = evalPolyMod p s x := by
  intro len
  induction len with
  | zero =>
    intro s hs
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst s
    exact ⟨⟨0, by simp⟩, fun _ => rfl⟩
  | succ len ih =>
    intro s hs
    cases s with
    | nil =>
      obtain ⟨c, hc⟩ := ih [] (by simp)
      refine ⟨⟨p * c.val, ?_⟩, ?_⟩
      · rw [pow_succ, Nat.mul_comm (p ^ len) p]; exact Nat.mul_lt_mul_of_pos_left c.isLt hp
      · intro x
        simp [decodePoly, evalPolyMod, hp.ne', hc, Nat.mul_div_cancel_left _ hp]
    | cons a s =>
      obtain ⟨c, hc⟩ := ih s (by simpa using hs)
      have ha := Nat.mod_lt a hp
      refine ⟨⟨a % p + p * c.val, ?_⟩, ?_⟩
      · rw [pow_succ, Nat.mul_comm (p ^ len) p]
        calc
          _ < p * c.val + p := by omega
          _ = p * (c.val + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ c.isLt
      · intro x
        simp [decodePoly, evalPolyMod, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
          Nat.add_mul_mod_self_left, Nat.mod_mod, hc, Nat.mod_add_mod]

theorem am_complete {p d : Nat} (hp : 1 < p) : ∀ n g H, HasIndivDeg p d hp n g →
    boolSum p hp n g = H % p → ∃ P, amCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) P = p ^ n := by
  intro n
  induction n with
  | zero => intro g H _ h; exact ⟨(), by simp [amCount, sumCheckAMVerifier, ← h, boolSum]⟩
  | succ n ih =>
    intro g H hdeg h
    obtain ⟨⟨s, hs, he⟩, hn⟩ := hdeg
    obtain ⟨m, hm⟩ := encode (p := p) (by omega) (d + 1) s hs
    have he' (r : Fin p) := (hm r.val).trans (he r)
    have hpass : (evalPolyMod p (decodePoly p (d + 1) m.val) 0 +
        evalPolyMod p (decodePoly p (d + 1) m.val) 1) % p = H % p := by
      rw [he' ⟨0, by omega⟩, he' ⟨1, hp⟩]; exact h
    choose next hn' using fun r : Fin p =>
      ih (fun t => g (r, t)) (evalPolyMod p (decodePoly p (d + 1) m.val) r.val)
        (hn r) (by rw [Nat.mod_eq_of_lt (eval_lt (by omega) _ _), he'])
    exact ⟨(m, next), by simp [amCount, sumCheckAMVerifier, hpass, sum_eq, hn', pow_succ, mul_comm]⟩

end OMA.P_mo_74589

open OMA.P_mo_74589

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_74589.main := by
  refine ⟨?_, fun p d n hp g H hd => ⟨complete hp.1 n g H hd, sound hp n g H hd⟩,
    ⟨qbf, ?_⟩, ⟨fun R M k hm V => optimum hm k V, ?_⟩⟩
  · intro p d cs hp hl hz
    classical
    rw [countFin, sum_eq]
    simp only [decide_eq_true_eq, ← Finset.card_filter]
    exact (roots_le hp _ (fun h => hz (zero_coeffs _ _ h)) _ (fun r hr => by
      rw [eval_cast, (Finset.mem_filter.mp hr).2, Nat.cast_zero])).trans
      ((degree_le _ _).trans (by omega))
  · intro f
    refine ⟨by simp [shamirLin], by simp [shamirLin], f 0, f 1 - f 0, fun x => ?_⟩
    unfold shamirLin; ring
  · intro p d n hp g H hd
    have hM : 0 < p ^ (d + 1) := pow_pos (by have := hp.1; omega) _
    obtain ⟨hle, P, hP⟩ := optimum hM n (sumCheckAMVerifier p d n g H)
    obtain ⟨Q, hQ⟩ := translate p d n g H P
    constructor
    · intro h
      obtain ⟨A, hA⟩ := am_complete hp.1 n g H hd h
      exact le_antisymm (by rw [← hP, hQ]; exact count_le p d n g H Q) (hA ▸ hle A)
    · intro h
      rw [← hP, hQ]
      exact sound hp n g H hd h Q
