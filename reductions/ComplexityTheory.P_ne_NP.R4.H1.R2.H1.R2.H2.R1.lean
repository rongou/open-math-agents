import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2
import Mathlib

/-!
# Reduction of Prime-Product Factoring Hardness to RSA Inversion Hardness

Formalizes the classical reduction from RSA inversion to integer factoring
(Rivest-Shamir-Adleman 1978; Goldreich, Foundations of Cryptography, Vol. 1, Section 2.4.3.1)
on Mathlib's `TM2ComputableInPolyTime` model:

* `H1`: Given `(N, pub, y, d)` encoded as four bitstrings, RSA trapdoor decryption using a
  nontrivial divisor `d` of `N` (computing `encodeNat (y ^ priv % N)` where
  `φ = (d - 1) * (N / d - 1)` and `priv = (Nat.gcdA pub φ % φ).toNat`) is computable in
  polynomial time on `TM2`.
* `H2`: Average-case hardness of inverting RSA (`x ↦ x ^ pub % (p * q)`) for uniform distinct
  primes `p, q < 2^m`, uniform prime public exponent `pub ∈ [2^m, 2^(m + 1))`, and uniform
  message `x < p * q`: there exists `e : ℕ` such that every uniform probabilistic
  polynomial-time `TM2` RSA inverter fails with probability at least `1 / m^e` for all
  sufficiently large `m`.
* `main`: Proves `H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H2` using:
  1. Left-invertibility `val (Computability.encodeNat n) = n`,
  2. Bertrand's postulate (`E = (Ico (2^m) (2^(m+1))).filter Prime` is nonempty for `m ≥ 1`),
  3. RSA decryption correctness for all `x < p * q` via Fermat's Little Theorem and CRT,
  4. Explicit polynomial-time `TM2` composition and context-preserving factoring wrapper,
  5. Exact finite probability accounting over distinct prime pairs `PP.card = P.card * (P.card - 1)`.
-/

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1

open ComplexityTheory Turing StateTransition
open TM2.Stmt

private lemma val_encodePosNum (n : PosNum) :
    List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    change 2 * List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodePosNum n) + 0 = _
    rw [ih, PosNum.cast_bit0]
    omega
  | bit1 n ih =>
    change 2 * List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodePosNum n) + 1 = _
    rw [ih, PosNum.cast_bit1]
    omega

private lemma val_encodeNat (n : ℕ) :
    List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    have h0 : n = 0 := by simpa using hcast.symm
    subst h0; rfl
  | pos p =>
    simp only [Computability.encodeNum]
    rw [val_encodePosNum]
    rw [hn] at hcast
    simpa using hcast

private lemma nontrivial_divisor_of_prime_mul {p q d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd1 : 1 < d) (hdN : d < p * q) (hdvd : d ∣ p * q) :
    d = p ∨ d = q := by
  rcases hdvd with ⟨k, hk⟩
  have hpdvd : p ∣ d * k := ⟨q, hk.symm⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · subst hc
    have hck : c * k = q := by
      have : p * (c * k) = p * q := by rw [← mul_assoc]; exact hk.symm
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases hq.eq_one_or_self_of_dvd c ⟨k, hck.symm⟩ with hc1 | hcq
    · left; simp [hc1]
    · exfalso
      rw [hcq] at hck
      have hk1 : k = 1 := by
        have : q * k = q * 1 := by simpa using hck
        exact Nat.eq_of_mul_eq_mul_left hq.pos this
      rw [hcq] at hdN
      exact lt_irrefl _ hdN
  · subst hc
    have hdc : d * c = q := by
      have : p * (d * c) = p * q := by
        calc p * (d * c) = d * (p * c) := by ring
          _ = p * q := hk.symm
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases hq.eq_one_or_self_of_dvd d ⟨c, hdc.symm⟩ with rfl | rfl
    · omega
    · right; rfl

private lemma totient_from_divisor {p q d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd1 : 1 < d) (hdN : d < p * q) (hdvd : d ∣ p * q) :
    (d - 1) * (p * q / d - 1) = (p - 1) * (q - 1) := by
  rcases nontrivial_divisor_of_prime_mul hp hq hd1 hdN hdvd with rfl | rfl
  · rw [Nat.mul_div_cancel_left q hp.pos]
  · rw [Nat.mul_div_cancel p hq.pos, mul_comm]

private lemma pow_modEq_self_of_prime {p t k x : ℕ} (hp : Nat.Prime p) :
    x ^ (t * (p - 1) * k + 1) ≡ x [MOD p] := by
  by_cases hpx : p ∣ x
  · rcases hpx with ⟨c, rfl⟩
    have h1 : p ∣ (p * c) ^ (t * (p - 1) * k + 1) := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_right p c) _
    have h2 : p ∣ p * c := dvd_mul_right p c
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  · have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hx0 : (x : ZMod p) ≠ 0 := by
      intro h0
      exact hpx ((ZMod.natCast_eq_zero_iff x p).mp h0)
    have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hexp : t * (p - 1) * k + 1 = (p - 1) * (t * k) + 1 := by ring
    rw [hexp, Nat.cast_pow, pow_succ, pow_mul, hflt, one_pow, one_mul]

private lemma rsa_decrypt_correct {p q pub x d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hpub : Nat.Prime pub) (hp_lt : p < pub) (hq_lt : q < pub)
    (hx : x < p * q) (hd1 : 1 < d) (hdN : d < p * q) (hdvd : d ∣ p * q) :
    let φ := (d - 1) * (p * q / d - 1)
    let priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
    (x ^ pub % (p * q)) ^ priv % (p * q) = x := by
  dsimp only
  have hφ : (d - 1) * (p * q / d - 1) = (p - 1) * (q - 1) :=
    totient_from_divisor hp hq hd1 hdN hdvd
  rw [hφ]
  set φ := (p - 1) * (q - 1)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hφ2 : 2 ≤ φ := by
    have : 3 ≤ p ∨ 3 ≤ q := by omega
    rcases this with hp3 | hq3
    · exact le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by omega))
    · exact le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul (by omega) (by omega))
  have hcop1 : Nat.Coprime pub (p - 1) := by
    rw [hpub.coprime_iff_not_dvd]
    intro hdvd1
    have hle := Nat.le_of_dvd (by omega) hdvd1
    omega
  have hcop2 : Nat.Coprime pub (q - 1) := by
    rw [hpub.coprime_iff_not_dvd]
    intro hdvd2
    have hle := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hcop : Nat.Coprime pub φ := hcop1.mul_right hcop2
  set priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
  have hφ_pos_z : (0 : ℤ) < (φ : ℤ) := by exact_mod_cast (by omega : 0 < φ)
  have hmod_nonneg : 0 ≤ Nat.gcdA pub φ % (φ : ℤ) := Int.emod_nonneg _ (ne_of_gt hφ_pos_z)
  have hpriv_cast : (priv : ℤ) = Nat.gcdA pub φ % (φ : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hbez : (1 : ℤ) = (pub : ℤ) * Nat.gcdA pub φ + (φ : ℤ) * Nat.gcdB pub φ := by
    have h := Nat.gcd_eq_gcd_ab pub φ
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hmul_mod_z : ((pub * priv : ℕ) : ℤ) % (φ : ℤ) = 1 := by
    rw [Nat.cast_mul, hpriv_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : ((pub : ℤ) * Nat.gcdA pub φ + (φ : ℤ) * Nat.gcdB pub φ) % (φ : ℤ) =
        ((pub : ℤ) * Nat.gcdA pub φ) % (φ : ℤ) := by
      rw [Int.add_mul_emod_self_left]
    rw [← h1, ← hbez]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (by omega : 1 < φ))
  have hmul_mod : (pub * priv) % φ = 1 := by
    have : (((pub * priv) % φ : ℕ) : ℤ) = (1 : ℤ) := by
      rw [Int.natCast_emod]; exact hmul_mod_z
    exact_mod_cast this
  set t := (pub * priv) / φ
  have hexp : pub * priv = t * φ + 1 := by
    have hdm : φ * t + 1 = pub * priv := by
      rw [← hmul_mod]
      exact Nat.div_add_mod (pub * priv) φ
    rw [← hdm, mul_comm]
  have hmod_p : x ^ (pub * priv) ≡ x [MOD p] := by
    rw [hexp]
    simpa [φ, mul_assoc] using pow_modEq_self_of_prime (p := p) (t := t) (k := q - 1) (x := x) hp
  have hmod_q : x ^ (pub * priv) ≡ x [MOD q] := by
    rw [hexp]
    have hswap : t * ((p - 1) * (q - 1)) + 1 = t * (q - 1) * (p - 1) + 1 := by ring
    rw [hswap]
    exact pow_modEq_self_of_prime (p := q) (t := t) (k := p - 1) (x := x) hq
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hmod_pq : x ^ (pub * priv) ≡ x [MOD p * q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq).mp ⟨hmod_p, hmod_q⟩
  have hstep1 : (x ^ pub % (p * q)) ^ priv ≡ (x ^ pub) ^ priv [MOD p * q] :=
    (Nat.mod_modEq (x ^ pub) (p * q)).pow priv
  rw [← pow_mul] at hstep1
  have hfin : (x ^ pub % (p * q)) ^ priv ≡ x [MOD p * q] := hstep1.trans hmod_pq
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hx] using hfin

private lemma bertrand_Ico_card_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card := by
  have hne : 2 ^ m ≠ 0 := by positivity
  obtain ⟨r, hrp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) hne
  have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
  rw [hpow] at hle
  have hr_ne : r ≠ 2 ^ (m + 1) := by
    intro heq
    rw [heq] at hrp
    have h2dvd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    rcases hrp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · have : 4 ≤ 2 ^ (m + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hr_mem : r ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hrp⟩
  exact Finset.card_pos.mpr ⟨r, hr_mem⟩

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : Nonempty (EvalsToInTime f a b m)) (hle : m ≤ m') :
    Nonempty (EvalsToInTime f a b m') :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans hle⟩

private lemma evals_step_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : Nonempty (EvalsToInTime f b c m)) :
    Nonempty (EvalsToInTime f a c (m + 1)) :=
  hrest.map fun e =>
    ⟨⟨e.steps + 1, by
      rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from hstep]
      exact e.evals_in_steps⟩, Nat.add_le_add_right e.steps_le_m 1⟩

private lemma evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    Nonempty (EvalsToInTime f a (some b) 1) :=
  ⟨⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩⟩

private lemma evals_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : Nonempty (EvalsToInTime f a (some b) m₁)) (h₂ : Nonempty (EvalsToInTime f b c m₂)) :
    Nonempty (EvalsToInTime f a c (m₁ + m₂)) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact evals_mono ⟨EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂⟩ (by omega)

private lemma tm2_comp_poly {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hg.tm.K := hg.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hg.tm.Λ := hg.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  letI : Fintype hg.tm.σ := hg.tm.σFin
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec
      (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n)
      (fun _ _ _ n => n)
      (fun _ _ n => n)
      (fun _ _ _ n₁ n₂ => max n₁ n₂)
      (fun _ => 0)
      0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (Function.update S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
      · simp only [Function.update_of_ne hk] at h; omega
    | peek k' fn q ih =>
      intro v S k
      exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (Function.update S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
      · simp only [Function.update_of_ne hk] at h; exact h
    | load fn q ih =>
      intro v S k
      exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k
      dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
    | goto fn =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := Finset.univ.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
    | succ n ih =>
      intro c c' h k
      rw [Function.iterate_succ_apply] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs
              subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP :=
                Finset.le_sup (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (Finset.mem_univ l)
              dsimp only
              omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := Polynomial.X + Polynomial.C maxP * hf.time
  have hout_len : ∀ a : α, (eb (f a)).length ≤ outPoly.eval (ea a).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
        (eb (f a)).length := by
      simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk k).length ≤
          (ea a).length := by
      intro k
      unfold initList; dsimp only
      split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval (ea a).length :=
      Nat.mul_le_mul_left _ h.steps_le_m
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let comb : (Unit → List βΓ) → (∀ k, List (hg.tm.Γ k)) → (∀ k, List (hf.tm.Γ k)) →
      ∀ k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K,
        List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁) :=
    fun Su S₂ S₁ k => match k with
      | Sum.inl (Sum.inl u) => Su u
      | Sum.inl (Sum.inr k₂) => S₂ k₂
      | Sum.inr k₁ => S₁ k₁
  have hcomb_u : ∀ Su S₂ S₁, comb Su S₂ S₁ (Sum.inl (Sum.inl ())) = Su () := fun _ _ _ => rfl
  have hcomb_1 : ∀ Su S₂ S₁ (k₁ : hf.tm.K), comb Su S₂ S₁ (Sum.inr k₁) = S₁ k₁ := fun _ _ _ _ => rfl
  have hupd_u : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (v : List βΓ),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inl ())) v =
        comb (fun _ => v) S₂ S₁ := by
    intro d Su S₂ S₁ v; funext k
    rcases k with (u | k₂) | k₁
    · cases u; rw [@Function.update_self _ _ d]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_2 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₂ : hg.tm.K) (v : List (hg.tm.Γ k₂)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v =
        comb Su (Function.update S₂ k₂ v) S₁ := by
    intro d Su S₂ S₁ k₂ v; funext k
    rcases k with (u | k₂') | k₁
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₂' = k₂
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂')) v (Sum.inl (Sum.inr k₂')) = v :=
          @Function.update_self _ _ d (Sum.inl (Sum.inr k₂')) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₂' v S₂).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v (Sum.inl (Sum.inr k₂')) =
            comb Su S₂ S₁ (Sum.inl (Sum.inr k₂')) :=
          @Function.update_of_ne _ _ d (Sum.inl (Sum.inr k₂')) (Sum.inl (Sum.inr k₂)) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₂).symm
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_1 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₁ : hf.tm.K) (v : List (hf.tm.Γ k₁)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inr k₁) v =
        comb Su S₂ (Function.update S₁ k₁ v) := by
    intro d Su S₂ S₁ k₁ v; funext k
    rcases k with (u | k₂) | k₁'
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₁' = k₁
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁') v (Sum.inr k₁') = v :=
          @Function.update_self _ _ d (Sum.inr k₁') v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₁' v S₁).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁) v (Sum.inr k₁') =
            comb Su S₂ S₁ (Sum.inr k₁') :=
          @Function.update_of_ne _ _ d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₁).symm
  let lift1 : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inl (fn s.2)))
      (goto (fun _ => Sum.inr (Sum.inl false)))
  let lift2 : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inl (Sum.inr k)) (fun s => fn s.1.2) r)
      (fun k fn _ r => peek (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun k fn _ r => pop (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun fn _ r => load (fun s => ((s.1.1, fn s.1.2), s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.1.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inr (Sum.inr (fn s.1.2))))
      (load (fun s => ((none, s.1.2), s.2)) halt)
  have hstep1 : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (vc : Option βΓ × hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift1 q) (vc, v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₁ S₁
        ⟨some ((res.l.map Sum.inl).getD (Sum.inr (Sum.inl false))), (vc, res.var), comb Su S₂ res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]; exact ih vc v₁ Su S₂ _
    | peek k fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁ (S₁ k).head?) Su S₂ S₁
    | pop k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]
      exact ih vc (fn v₁ (S₁ k).head?) Su S₂ _
    | load fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁) Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]
      cases fn v₁
      · exact ih₂ vc v₁ Su S₂ S₁
      · exact ih₁ vc v₁ Su S₂ S₁
    | goto fn => intro vc v₁ Su S₂ S₁; rfl
    | halt => intro vc v₁ Su S₂ S₁; rfl
  have hstep2 : ∀ (q : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift2 q) ((b, v₂), v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₂ S₂
        ⟨res.l.map (fun l => Sum.inr (Sum.inr l)),
         ((if res.l.isSome then b else none, res.var), v₁),
         comb Su res.stk S₁⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]; exact ih b v₂ v₁ Su _ S₁
    | peek k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂ (S₂ k).head?) v₁ Su S₂ S₁
    | pop k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]
      exact ih b (fn v₂ (S₂ k).head?) v₁ Su _ S₁
    | load fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂) v₁ Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]
      cases fn v₂
      · exact ih₂ b v₂ v₁ Su S₂ S₁
      · exact ih₁ b v₂ v₁ Su S₂ S₁
    | goto fn => intro b v₂ v₁ Su S₂ S₁; rfl
    | halt => intro b v₂ v₁ Su S₂ S₁; rfl
  let prog : (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ)
    | Sum.inl l₁ => lift1 (hf.tm.m l₁)
    | Sum.inr (Sum.inl false) =>
      pop (Sum.inr hf.tm.k₁) (fun s o => ((o.map hf.outputAlphabet, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inl ())) (fun s => s.1.1.getD default) <| goto (fun _ => Sum.inr (Sum.inl false)))
          (goto (fun _ => Sum.inr (Sum.inl true)))
    | Sum.inr (Sum.inl true) =>
      pop (Sum.inl (Sum.inl ())) (fun s o => ((o, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inr hg.tm.k₀)) (fun s => hg.inputAlphabet.invFun (s.1.1.getD default)) <|
            goto (fun _ => Sum.inr (Sum.inl true)))
          (goto (fun _ => Sum.inr (Sum.inr hg.tm.main)))
    | Sum.inr (Sum.inr l₂) => lift2 (hg.tm.m l₂)
  have hrun1 : ∀ (steps : ℕ) (vc : Option βΓ × hg.tm.σ) Su S₂ (l : hf.tm.Λ) (v v_end : hf.tm.σ)
      (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (vc, v_end), comb Su S₂ S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro vc Su S₂ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro vc Su S₂ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
          some (TM2.stepAux (lift1 (hf.tm.m l)) (vc, v) (comb Su S₂ S)) := rfl
      rw [hhost, hstep1]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [Option.map_some, Option.getD_some]
          exact ih vc Su S₂ l1 v' v_end S' S_end heq
  have hrun2 : ∀ (steps : ℕ) (b : Option βΓ) (v₁ : hf.tm.σ) Su S₁ (l : hg.tm.Λ) (v v_end : hg.tm.σ)
      (S S_end : ∀ k, List (hg.tm.Γ k)),
      (flip bind hg.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
        some ⟨none, ((none, v_end), v₁), comb Su S_end S₁⟩ := by
    intro steps
    induction steps with
    | zero => intro b v₁ Su S₁ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro b v₁ Su S₁ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hg.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hg.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
          some (TM2.stepAux (lift2 (hg.tm.m l)) ((b, v), v₁) (comb Su S S₁)) := rfl
      rw [hhost, hstep2]
      cases hres : TM2.stepAux (hg.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hg.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hg.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l2 =>
          simp only [Option.map_some, Option.isSome_some, ↓reduceIte]
          exact ih b v₁ Su S₁ l2 v' v_end S' S_end heq
  let s1 : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  let s2 : ∀ (l : List (hg.tm.Γ hg.tm.k₀)) (k : hg.tm.K), List (hg.tm.Γ k) :=
    fun l k => if h : k = hg.tm.k₀ then h ▸ l else []
  have hrev : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (acc : List βΓ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁), comb (fun _ => acc) (fun _ => []) (s1 xs)⟩
        (some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
          comb (fun _ => (xs.map hf.outputAlphabet).reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
            comb (fun _ => acc) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs10 : s1 [] hf.tm.k₁ = [] := by simp [s1]
        rw [hs10]
        simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rw [hupd_1 _]
        have hs1_eq : Function.update (s1 []) hf.tm.k₁ [] = fun _ => [] := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 (x :: xs))⟩ =
          some ⟨some (Sum.inr (Sum.inl false)), ((some (hf.outputAlphabet x), v₂), v₁),
            comb (fun _ => hf.outputAlphabet x :: acc) (fun _ => []) (s1 xs)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs1c : s1 (x :: xs) hf.tm.k₁ = x :: xs := by simp [s1]
        rw [hs1c]
        simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          Option.getD_some]
        rw [hupd_1 _, hupd_u _]
        have hs1_eq : Function.update (s1 (x :: xs)) hf.tm.k₁ xs = s1 xs := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update, s1]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      have hrest := ih (hf.outputAlphabet x :: acc) (some (hf.outputAlphabet x)) v₂ v₁
      have hcat : (xs.map hf.outputAlphabet).reverse ++ hf.outputAlphabet x :: acc =
          ((x :: xs).map hf.outputAlphabet).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hcopy : ∀ (ys : List βΓ) (acc : List (hg.tm.Γ hg.tm.k₀)) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁), comb (fun _ => ys) (s2 acc) (fun _ => [])⟩
        (some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
          comb (fun _ => []) (s2 ((ys.map hg.inputAlphabet.invFun).reverse ++ acc)) (fun _ => [])⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => []) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
            comb (fun _ => []) (s2 acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_u _]
      simpa using evals_one hst
    | cons y ys ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => y :: ys) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((some y, v₂), v₁),
            comb (fun _ => ys) (s2 (hg.inputAlphabet.invFun y :: acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_u _, hupd_2 _]
        have hs2a : s2 acc hg.tm.k₀ = acc := by simp [s2]
        have hs2_eq : Function.update (s2 acc) hg.tm.k₀ (hg.inputAlphabet.invFun y :: s2 acc hg.tm.k₀) =
            s2 (hg.inputAlphabet.invFun y :: acc) := by
          rw [hs2a]
          funext k
          by_cases hk : k = hg.tm.k₀
          · subst hk; simp [Function.update, s2]
          · rw [Function.update_of_ne hk]; simp [s2, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inr (Sum.inl true))) ((some y, v₂), v₁)
          (comb (fun _ => ys) S (fun _ => [])))) hs2_eq
      have hrest := ih (hg.inputAlphabet.invFun y :: acc) (some y) v₂ v₁
      have hcat : (ys.map hg.inputAlphabet.invFun).reverse ++ hg.inputAlphabet.invFun y :: acc =
          ((y :: ys).map hg.inputAlphabet.invFun).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  let Tpoly : Polynomial ℕ :=
    hf.time + Polynomial.C 2 * outPoly + Polynomial.C 2 + hg.time.comp outPoly
  let tmC : FinTM2 := {
    K := (Unit ⊕ hg.tm.K) ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inr hf.tm.k₀
    k₁ := Sum.inl (Sum.inr hg.tm.k₁)
    Γ := fun k => match k with
      | Sum.inl (Sum.inl _) => βΓ
      | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
      | Sum.inr k₁ => hf.tm.Γ k₁
    Λ := hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ
    main := Sum.inl hf.tm.main
    ΛFin := inferInstance
    σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
    initialState := ((none, hg.tm.initialState), hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := hf.tm.Γk₀Fin
    m := prog
  }
  exact {
    tm := tmC
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := Tpoly
    outputsFun := fun a => Classical.choice (by
      have h1 := hf.outputsFun a
      have h2 := hg.outputsFun (f a)
      have hev1 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩
          (some ⟨some (Sum.inr (Sum.inl false)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk⟩)
          (hf.time.eval (ea a).length)) :=
        ⟨⟨⟨h1.steps, hrun1 h1.steps (none, hg.tm.initialState) (fun _ => []) (fun _ => [])
          hf.tm.main hf.tm.initialState hf.tm.initialState _ _ h1.evals_in_steps⟩, h1.steps_le_m⟩⟩
      have hstk_halt1 : (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk =
          s1 (List.map hf.outputAlphabet.invFun (eb (f a))) := by
        funext k; unfold haltList; dsimp only [s1]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_halt1] at hev1
      have hrev1 := hrev (List.map hf.outputAlphabet.invFun (eb (f a))) [] none hg.tm.initialState hf.tm.initialState
      have hmap1 : (List.map hf.outputAlphabet.invFun (eb (f a))).map hf.outputAlphabet = eb (f a) := by
        simp [List.map_map]
      rw [hmap1, List.append_nil, List.length_map] at hrev1
      have hcopy1 := hcopy (eb (f a)).reverse [] none hg.tm.initialState hf.tm.initialState
      have hmap2 : ((eb (f a)).reverse.map hg.inputAlphabet.invFun).reverse =
          List.map hg.inputAlphabet.invFun (eb (f a)) := by
        rw [← List.map_reverse, List.reverse_reverse]
      rw [hmap2, List.append_nil, List.length_reverse] at hcopy1
      have hs2_nil : s2 [] = fun _ => [] := by
        funext k; simp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hs2_nil] at hcopy1
      have hstk_init2 : s2 (List.map hg.inputAlphabet.invFun (eb (f a))) =
          (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk := by
        funext k; unfold initList; dsimp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_init2] at hcopy1
      have hev2 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk (fun _ => [])⟩
          (some ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩)
          (hg.time.eval (eb (f a)).length)) :=
        ⟨⟨⟨h2.steps, hrun2 h2.steps none hf.tm.initialState (fun _ => []) (fun _ => [])
          hg.tm.main hg.tm.initialState hg.tm.initialState _ _ h2.evals_in_steps⟩, h2.steps_le_m⟩⟩
      have hcomb_init :
          initList tmC (List.map hf.inputAlphabet.invFun (ea a)) =
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩ := by
        unfold initList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₁ = hf.tm.k₀
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inr.injEq, ↓reduceDIte]
      have hcomb_halt :
          haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a)))) =
          ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => [])
              (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₂ = hg.tm.k₁
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inl.injEq, Sum.inr.injEq, ↓reduceDIte]
        · rfl
      have hchain := evals_trans (evals_trans (evals_trans hev1 hrev1) hcopy1) hev2
      have hlen_le := hout_len a
      have hg_le : hg.time.eval (eb (f a)).length ≤ (hg.time.comp outPoly).eval (ea a).length := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono hg.time hlen_le
      have htime : hf.time.eval (ea a).length + ((eb (f a)).length + 1) + ((eb (f a)).length + 1) +
          hg.time.eval (eb (f a)).length ≤ Tpoly.eval (ea a).length := by
        simp only [Tpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have hres := evals_mono hchain htime
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmC (List.map hf.inputAlphabet.invFun (ea a)))
        (some (haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
        (Tpoly.eval (ea a).length))
      rw [hcomb_init, hcomb_halt]
      exact hres)
  }

private lemma tm2_factor_with_ctx
    (factor : ℕ × List Bool × List Bool → List Bool)
    (hf : TM2ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
      id factor) :
    Nonempty (TM2ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
          p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some)
      (fun q : List Bool × List Bool × List Bool × List Bool =>
        q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++
          q.2.2.1.map some ++ [none] ++ q.2.2.2.map some)
      (fun p => (p.2.1, p.2.2.1, p.2.2.2.1, factor (p.1, p.2.1, p.2.2.2.2)))) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec
      (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n)
      (fun _ _ _ n => n)
      (fun _ _ n => n)
      (fun _ _ _ n₁ n₂ => max n₁ n₂)
      (fun _ => 0)
      0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (Function.update S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
      · simp only [Function.update_of_ne hk] at h; omega
    | peek k' fn q ih =>
      intro v S k; exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (Function.update S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
      · simp only [Function.update_of_ne hk] at h; exact h
    | load fn q ih =>
      intro v S k; exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k
      dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
    | goto fn => intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt => intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := Finset.univ.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
    | succ n ih =>
      intro c c' h k
      rw [Function.iterate_succ_apply] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs
              subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP :=
                Finset.le_sup (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (Finset.mem_univ l)
              dsimp only
              omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := Polynomial.X + Polynomial.C maxP * hf.time
  have hout_len : ∀ a : ℕ × List Bool × List Bool,
      (factor a).length ≤ outPoly.eval
        (List.replicate a.1 (some true) ++ [none] ++ a.2.1.map some ++ [none] ++ a.2.2.map some).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (factor a))).stk hf.tm.k₁).length =
        (factor a).length := by
      simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (List.map hf.inputAlphabet.invFun
          (List.replicate a.1 (some true) ++ [none] ++ a.2.1.map some ++ [none] ++ a.2.2.map some))).stk k).length ≤
          (List.replicate a.1 (some true) ++ [none] ++ a.2.1.map some ++ [none] ++ a.2.2.map some).length := by
      intro k
      unfold initList; dsimp only
      split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    dsimp only [id] at hlen
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval
        (List.replicate a.1 (some true) ++ [none] ++ a.2.1.map some ++ [none] ++ a.2.2.map some).length :=
      Nat.mul_le_mul_left _ h.steps_le_m
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let stk4 : List (Option Bool) → List (Option Bool) → List (Option Bool) → List (Option Bool) →
      Fin 4 → List (Option Bool) :=
    fun a b c d i => match i.val with
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d
  have hs0 : ∀ a b c d, stk4 a b c d 0 = a := fun _ _ _ _ => rfl
  have hs1 : ∀ a b c d, stk4 a b c d 1 = b := fun _ _ _ _ => rfl
  have hs2 : ∀ a b c d, stk4 a b c d 2 = c := fun _ _ _ _ => rfl
  have hs3 : ∀ a b c d, stk4 a b c d 3 = d := fun _ _ _ _ => rfl
  have hu0 : ∀ a b c d v, Function.update (stk4 a b c d) 0 v = stk4 v b c d := by
    intro a b c d v; funext i; fin_cases i <;> rfl
  have hu1 : ∀ a b c d v, Function.update (stk4 a b c d) 1 v = stk4 a v c d := by
    intro a b c d v; funext i; fin_cases i <;> rfl
  have hu2 : ∀ a b c d v, Function.update (stk4 a b c d) 2 v = stk4 a b v d := by
    intro a b c d v; funext i; fin_cases i <;> rfl
  have hu3 : ∀ a b c d v, Function.update (stk4 a b c d) 3 v = stk4 a b c v := by
    intro a b c d v; funext i; fin_cases i <;> rfl
  let comb : (Fin 4 → List (Option Bool)) → (∀ k, List (hf.tm.Γ k)) →
      ∀ k : Fin 4 ⊕ hf.tm.K,
        List (match k with
          | Sum.inl _ => Option Bool
          | Sum.inr k₁ => hf.tm.Γ k₁) :=
    fun S₀ S₁ k => match k with
      | Sum.inl i => S₀ i
      | Sum.inr k₁ => S₁ k₁
  have hcomb_l : ∀ S₀ S₁ (i : Fin 4), comb S₀ S₁ (Sum.inl i) = S₀ i := fun _ _ _ => rfl
  have hcomb_r : ∀ S₀ S₁ (k₁ : hf.tm.K), comb S₀ S₁ (Sum.inr k₁) = S₁ k₁ := fun _ _ _ => rfl
  have hupd_l : ∀ (d : DecidableEq (Fin 4 ⊕ hf.tm.K)) S₀ S₁ (i : Fin 4) (v : List (Option Bool)),
      @Function.update (Fin 4 ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl _ => Option Bool
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb S₀ S₁) (Sum.inl i) v =
        comb (Function.update S₀ i v) S₁ := by
    intro d S₀ S₁ i v; funext k
    rcases k with j | k₁
    · by_cases h : j = i
      · subst h
        have hl : @Function.update _ _ d (comb S₀ S₁) (Sum.inl j) v (Sum.inl j) = v :=
          @Function.update_self _ _ d (Sum.inl j) v (comb S₀ S₁)
        rw [hl]; exact (Function.update_self j v S₀).symm
      · have hl : @Function.update _ _ d (comb S₀ S₁) (Sum.inl i) v (Sum.inl j) =
            comb S₀ S₁ (Sum.inl j) :=
          @Function.update_of_ne _ _ d (Sum.inl j) (Sum.inl i) (by simp [h]) v (comb S₀ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₀).symm
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_r : ∀ (d : DecidableEq (Fin 4 ⊕ hf.tm.K)) S₀ S₁ (k₁ : hf.tm.K) (v : List (hf.tm.Γ k₁)),
      @Function.update (Fin 4 ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl _ => Option Bool
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb S₀ S₁) (Sum.inr k₁) v =
        comb S₀ (Function.update S₁ k₁ v) := by
    intro d S₀ S₁ k₁ v; funext k
    rcases k with j | k₁'
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₁' = k₁
      · subst h
        have hl : @Function.update _ _ d (comb S₀ S₁) (Sum.inr k₁') v (Sum.inr k₁') = v :=
          @Function.update_self _ _ d (Sum.inr k₁') v (comb S₀ S₁)
        rw [hl]; exact (Function.update_self k₁' v S₁).symm
      · have hl : @Function.update _ _ d (comb S₀ S₁) (Sum.inr k₁) v (Sum.inr k₁') =
            comb S₀ S₁ (Sum.inr k₁') :=
          @Function.update_of_ne _ _ d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb S₀ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₁).symm
  let lift1 : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
          | Sum.inl _ => Option Bool
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inr (fn s.2)))
      (goto (fun _ => Sum.inl 6))
  have hstep1 : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (b : Option (Option Bool)) (v₁ : hf.tm.σ)
      S₀ S₁,
      TM2.stepAux (lift1 q) (b, v₁) (comb S₀ S₁) =
        let res := TM2.stepAux q v₁ S₁
        ⟨some ((res.l.map Sum.inr).getD (Sum.inl 6)), (b, res.var), comb S₀ res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro b v₁ S₀ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_r _]; exact ih b v₁ S₀ _
    | peek k fn q ih =>
      intro b v₁ S₀ S₁; exact ih b (fn v₁ (S₁ k).head?) S₀ S₁
    | pop k fn q ih =>
      intro b v₁ S₀ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_r _]
      exact ih b (fn v₁ (S₁ k).head?) S₀ _
    | load fn q ih =>
      intro b v₁ S₀ S₁; exact ih b (fn v₁) S₀ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro b v₁ S₀ S₁; dsimp only [lift1, TM2.stepAux]
      cases fn v₁
      · exact ih₂ b v₁ S₀ S₁
      · exact ih₁ b v₁ S₀ S₁
    | goto fn => intro b v₁ S₀ S₁; rfl
    | halt => intro b v₁ S₀ S₁; rfl
  let stmt0 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 0) (fun s o => (o, s.2)) <|
      branch (fun s => (s.1.getD none).isSome)
        (push (Sum.inl 2) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 0))
        (push (Sum.inl 2) (fun _ => none) <| goto (fun _ => Sum.inl 1))
  let stmt1 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 0) (fun s o => (o, s.2)) <|
      branch (fun s => (s.1.getD none).isSome)
        (push (Sum.inl 2) (fun s => s.1.getD none) <|
          push (Sum.inl 3) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 1))
        (push (Sum.inl 2) (fun _ => none) <|
          push (Sum.inl 3) (fun _ => none) <| goto (fun _ => Sum.inl 2))
  let stmt2 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 0) (fun s o => (o, s.2)) <|
      branch (fun s => (s.1.getD none).isSome)
        (push (Sum.inl 3) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 2))
        (push (Sum.inl 3) (fun _ => none) <| goto (fun _ => Sum.inl 3))
  let stmt3 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 0) (fun s o => (o, s.2)) <|
      branch (fun s => (s.1.getD none).isSome)
        (push (Sum.inl 3) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 3))
        (push (Sum.inl 3) (fun _ => none) <| goto (fun _ => Sum.inl 4))
  let stmt4 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 0) (fun s o => (o, s.2)) <|
      branch (fun s => s.1.isSome)
        (push (Sum.inl 2) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 4))
        (goto (fun _ => Sum.inl 5))
  let stmt5 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 2) (fun s o => (o, s.2)) <|
      branch (fun s => s.1.isSome)
        (push (Sum.inr hf.tm.k₀) (fun s => hf.inputAlphabet.invFun (s.1.getD none)) <|
          goto (fun _ => Sum.inl 5))
        (goto (fun _ => Sum.inr hf.tm.main))
  let stmt6 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inr hf.tm.k₁) (fun s o => (o.map (fun c => some (hf.outputAlphabet c)), s.2)) <|
      branch (fun s => s.1.isSome)
        (push (Sum.inl 3) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 6))
        (goto (fun _ => Sum.inl 7))
  let stmt7 : TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
      | Sum.inl _ => Option Bool | Sum.inr k₁ => hf.tm.Γ k₁)
      (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ) :=
    pop (Sum.inl 3) (fun s o => (o, s.2)) <|
      branch (fun s => s.1.isSome)
        (push (Sum.inl 1) (fun s => s.1.getD none) <| goto (fun _ => Sum.inl 7))
        halt
  let prog : Fin 8 ⊕ hf.tm.Λ →
      TM2.Stmt (fun k : Fin 4 ⊕ hf.tm.K => match k with
          | Sum.inl _ => Option Bool
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (Fin 8 ⊕ hf.tm.Λ) (Option (Option Bool) × hf.tm.σ)
    | Sum.inl i => match i.val with
      | 0 => stmt0
      | 1 => stmt1
      | 2 => stmt2
      | 3 => stmt3
      | 4 => stmt4
      | 5 => stmt5
      | 6 => stmt6
      | _ => stmt7
    | Sum.inr l => lift1 (hf.tm.m l)
  have hp0 : prog (Sum.inl 0) = stmt0 := rfl
  have hp1 : prog (Sum.inl 1) = stmt1 := rfl
  have hp2 : prog (Sum.inl 2) = stmt2 := rfl
  have hp3 : prog (Sum.inl 3) = stmt3 := rfl
  have hp4 : prog (Sum.inl 4) = stmt4 := rfl
  have hp5 : prog (Sum.inl 5) = stmt5 := rfl
  have hp6 : prog (Sum.inl 6) = stmt6 := rfl
  have hp7 : prog (Sum.inl 7) = stmt7 := rfl
  have hrun1 : ∀ (steps : ℕ) (b : Option (Option Bool)) S₀ (l : hf.tm.Λ) (v v_end : hf.tm.σ)
      (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr l), (b, v), comb S₀ S⟩) =
        some ⟨some (Sum.inl 6), (b, v_end), comb S₀ S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro b S₀ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro b S₀ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr l), (b, v), comb S₀ S⟩) =
          some (TM2.stepAux (lift1 (hf.tm.m l)) (b, v) (comb S₀ S)) := rfl
      rw [hhost, hstep1]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [Option.map_some, Option.getD_some]
          exact ih b S₀ l1 v' v_end S' S_end heq
  let s0 : ∀ (l : List (hf.tm.Γ hf.tm.k₀)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₀ then h ▸ l else []
  let s1 : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  have hph0 : ∀ (m : ℕ) (rest f_acc : List (Option Bool)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 0), (b, v), comb (stk4 (List.replicate m (some true) ++ [none] ++ rest) [] f_acc []) (fun _ => [])⟩
        (some ⟨some (Sum.inl 1), (some none, v),
          comb (stk4 rest [] (none :: List.replicate m (some true) ++ f_acc) []) (fun _ => [])⟩)
        (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro rest f_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 0), (b, v),
          comb (stk4 (none :: rest) [] f_acc []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 1), (some none, v),
            comb (stk4 rest [] (none :: f_acc) []) (fun _ => [])⟩ := by
        simp only [TM2.step, hp0, stmt0, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_none, cond_false]
        rw [hupd_l _, hu0, hupd_l _, hu2]; rfl
      simpa using evals_one hst
    | succ m ih =>
      intro rest f_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 0), (b, v),
          comb (stk4 (some true :: (List.replicate m (some true) ++ [none] ++ rest)) [] f_acc []) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 0), (some (some true), v),
            comb (stk4 (List.replicate m (some true) ++ [none] ++ rest) [] (some true :: f_acc) []) (fun _ => [])⟩ := by
        simp only [TM2.step, hp0, stmt0, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_some, cond_true]
        rw [hupd_l _, hu0, hupd_l _, hu2]; rfl
      have hrest := ih rest (some true :: f_acc) (some (some true)) v
      have hcat : none :: List.replicate m (some true) ++ some true :: f_acc =
          none :: List.replicate (m + 1) (some true) ++ f_acc := by
        simp [List.replicate_succ', List.cons_append, List.append_assoc]
      rw [hcat] at hrest
      simpa [List.replicate_succ, List.cons_append] using evals_step_trans hst hrest
  have hph1 : ∀ (xs : List Bool) (rest f_acc c_acc : List (Option Bool)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 1), (b, v), comb (stk4 (xs.map some ++ [none] ++ rest) [] f_acc c_acc) (fun _ => [])⟩
        (some ⟨some (Sum.inl 2), (some none, v),
          comb (stk4 rest [] (none :: (xs.map some).reverse ++ f_acc) (none :: (xs.map some).reverse ++ c_acc))
            (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro rest f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 1), (b, v),
          comb (stk4 (none :: rest) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 2), (some none, v),
            comb (stk4 rest [] (none :: f_acc) (none :: c_acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, hp1, stmt1, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_none, cond_false]
        rw [hupd_l _, hu0, hupd_l _, hu2, hupd_l _, hu3]; rfl
      simpa using evals_one hst
    | cons x xs ih =>
      intro rest f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 1), (b, v),
          comb (stk4 (some x :: (xs.map some ++ [none] ++ rest)) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 1), (some (some x), v),
            comb (stk4 (xs.map some ++ [none] ++ rest) [] (some x :: f_acc) (some x :: c_acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, hp1, stmt1, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_some, cond_true]
        rw [hupd_l _, hu0, hupd_l _, hu2, hupd_l _, hu3]; rfl
      have hrest := ih rest (some x :: f_acc) (some x :: c_acc) (some (some x)) v
      have hcat1 : none :: (xs.map some).reverse ++ some x :: f_acc =
          none :: ((x :: xs).map some).reverse ++ f_acc := by
        simp [List.reverse_cons, List.append_assoc]
      have hcat2 : none :: (xs.map some).reverse ++ some x :: c_acc =
          none :: ((x :: xs).map some).reverse ++ c_acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat1, hcat2] at hrest
      simpa [List.map_cons, List.cons_append] using evals_step_trans hst hrest
  have hph2 : ∀ (xs : List Bool) (rest f_acc c_acc : List (Option Bool)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 2), (b, v), comb (stk4 (xs.map some ++ [none] ++ rest) [] f_acc c_acc) (fun _ => [])⟩
        (some ⟨some (Sum.inl 3), (some none, v),
          comb (stk4 rest [] f_acc (none :: (xs.map some).reverse ++ c_acc)) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro rest f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 2), (b, v),
          comb (stk4 (none :: rest) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 3), (some none, v),
            comb (stk4 rest [] f_acc (none :: c_acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, hp2, stmt2, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_none, cond_false]
        rw [hupd_l _, hu0, hupd_l _, hu3]; rfl
      simpa using evals_one hst
    | cons x xs ih =>
      intro rest f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 2), (b, v),
          comb (stk4 (some x :: (xs.map some ++ [none] ++ rest)) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 2), (some (some x), v),
            comb (stk4 (xs.map some ++ [none] ++ rest) [] f_acc (some x :: c_acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, hp2, stmt2, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_some, cond_true]
        rw [hupd_l _, hu0, hupd_l _, hu3]; rfl
      have hrest := ih rest f_acc (some x :: c_acc) (some (some x)) v
      have hcat : none :: (xs.map some).reverse ++ some x :: c_acc =
          none :: ((x :: xs).map some).reverse ++ c_acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      simpa [List.map_cons, List.cons_append] using evals_step_trans hst hrest
  have hph3 : ∀ (xs : List Bool) (rest f_acc c_acc : List (Option Bool)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 3), (b, v), comb (stk4 (xs.map some ++ [none] ++ rest) [] f_acc c_acc) (fun _ => [])⟩
        (some ⟨some (Sum.inl 4), (some none, v),
          comb (stk4 rest [] f_acc (none :: (xs.map some).reverse ++ c_acc)) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro rest f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 3), (b, v),
          comb (stk4 (none :: rest) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 4), (some none, v),
            comb (stk4 rest [] f_acc (none :: c_acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, hp3, stmt3, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_none, cond_false]
        rw [hupd_l _, hu0, hupd_l _, hu3]; rfl
      simpa using evals_one hst
    | cons x xs ih =>
      intro rest f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 3), (b, v),
          comb (stk4 (some x :: (xs.map some ++ [none] ++ rest)) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 3), (some (some x), v),
            comb (stk4 (xs.map some ++ [none] ++ rest) [] f_acc (some x :: c_acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, hp3, stmt3, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.getD_some, Option.isSome_some, cond_true]
        rw [hupd_l _, hu0, hupd_l _, hu3]; rfl
      have hrest := ih rest f_acc (some x :: c_acc) (some (some x)) v
      have hcat : none :: (xs.map some).reverse ++ some x :: c_acc =
          none :: ((x :: xs).map some).reverse ++ c_acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      simpa [List.map_cons, List.cons_append] using evals_step_trans hst hrest
  have hph4 : ∀ (xs : List (Option Bool)) (f_acc c_acc : List (Option Bool)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 4), (b, v), comb (stk4 xs [] f_acc c_acc) (fun _ => [])⟩
        (some ⟨some (Sum.inl 5), (none, v),
          comb (stk4 [] [] (xs.reverse ++ f_acc) c_acc) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 4), (b, v),
          comb (stk4 [] [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 5), (none, v),
            comb (stk4 [] [] f_acc c_acc) (fun _ => [])⟩ := by
        simp only [TM2.step, hp4, stmt4, TM2.stepAux, hcomb_l, hs0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_l _, hu0]
      simpa using evals_one hst
    | cons x xs ih =>
      intro f_acc c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 4), (b, v),
          comb (stk4 (x :: xs) [] f_acc c_acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 4), (some x, v),
            comb (stk4 xs [] (x :: f_acc) c_acc) (fun _ => [])⟩ := by
        simp only [TM2.step, hp4, stmt4, TM2.stepAux, hcomb_l, hs0, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_l _, hu0, hupd_l _, hu2]; rfl
      have hrest := ih (x :: f_acc) c_acc (some x) v
      have hcat : xs.reverse ++ x :: f_acc = (x :: xs).reverse ++ f_acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hph5 : ∀ (ys : List (Option Bool)) (c_acc : List (Option Bool))
      (acc : List (hf.tm.Γ hf.tm.k₀)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 5), (b, v), comb (stk4 [] [] ys c_acc) (s0 acc)⟩
        (some ⟨some (Sum.inr hf.tm.main), (none, v),
          comb (stk4 [] [] [] c_acc) (s0 ((ys.map hf.inputAlphabet.invFun).reverse ++ acc))⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro c_acc acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 5), (b, v),
          comb (stk4 [] [] [] c_acc) (s0 acc)⟩ =
          some ⟨some (Sum.inr hf.tm.main), (none, v),
            comb (stk4 [] [] [] c_acc) (s0 acc)⟩ := by
        simp only [TM2.step, hp5, stmt5, TM2.stepAux, hcomb_l, hs2, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_l _, hu2]
      simpa using evals_one hst
    | cons y ys ih =>
      intro c_acc acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 5), (b, v),
          comb (stk4 [] [] (y :: ys) c_acc) (s0 acc)⟩ =
          some ⟨some (Sum.inl 5), (some y, v),
            comb (stk4 [] [] ys c_acc) (s0 (hf.inputAlphabet.invFun y :: acc))⟩ := by
        simp only [TM2.step, hp5, stmt5, TM2.stepAux, hcomb_l, hs2, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_l _, hu2, hupd_r _]
        have hs0a : s0 acc hf.tm.k₀ = acc := by simp [s0]
        have hs0_eq : Function.update (s0 acc) hf.tm.k₀ (hf.inputAlphabet.invFun y :: s0 acc hf.tm.k₀) =
            s0 (hf.inputAlphabet.invFun y :: acc) := by
          rw [hs0a]
          funext k
          by_cases hk : k = hf.tm.k₀
          · subst hk; simp [Function.update, s0]
          · rw [Function.update_of_ne hk]; simp [s0, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inl 5)) (some y, v)
          (comb (stk4 [] [] ys c_acc) S))) hs0_eq
      have hrest := ih c_acc (hf.inputAlphabet.invFun y :: acc) (some y) v
      have hcat : (ys.map hf.inputAlphabet.invFun).reverse ++ hf.inputAlphabet.invFun y :: acc =
          ((y :: ys).map hf.inputAlphabet.invFun).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hph6 : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (c_acc : List (Option Bool))
      (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 6), (b, v), comb (stk4 [] [] [] c_acc) (s1 xs)⟩
        (some ⟨some (Sum.inl 7), (none, v),
          comb (stk4 [] [] [] ((xs.map (fun c => some (hf.outputAlphabet c))).reverse ++ c_acc))
            (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 6), (b, v),
          comb (stk4 [] [] [] c_acc) (s1 [])⟩ =
          some ⟨some (Sum.inl 7), (none, v),
            comb (stk4 [] [] [] c_acc) (fun _ => [])⟩ := by
        simp only [TM2.step, hp6, stmt6, TM2.stepAux, hcomb_r]
        have hs10 : s1 [] hf.tm.k₁ = [] := by simp [s1]
        rw [hs10]
        simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rw [hupd_r _]
        have hs1_eq : Function.update (s1 []) hf.tm.k₁ [] = fun _ => [] := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      simpa using evals_one hst
    | cons x xs ih =>
      intro c_acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 6), (b, v),
          comb (stk4 [] [] [] c_acc) (s1 (x :: xs))⟩ =
          some ⟨some (Sum.inl 6), (some (some (hf.outputAlphabet x)), v),
            comb (stk4 [] [] [] (some (hf.outputAlphabet x) :: c_acc)) (s1 xs)⟩ := by
        simp only [TM2.step, hp6, stmt6, TM2.stepAux, hcomb_r]
        have hs1c : s1 (x :: xs) hf.tm.k₁ = x :: xs := by simp [s1]
        rw [hs1c]
        simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          Option.getD_some]
        rw [hupd_r _, hupd_l _, hu3]
        have hs1_eq : Function.update (s1 (x :: xs)) hf.tm.k₁ xs = s1 xs := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update, s1]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inl 6)) (some (some (hf.outputAlphabet x)), v)
          (comb (stk4 [] [] [] (some (hf.outputAlphabet x) :: c_acc)) S))) hs1_eq
      have hrest := ih (some (hf.outputAlphabet x) :: c_acc) (some (some (hf.outputAlphabet x))) v
      have hcat : (xs.map (fun c => some (hf.outputAlphabet c))).reverse ++ some (hf.outputAlphabet x) :: c_acc =
          ((x :: xs).map (fun c => some (hf.outputAlphabet c))).reverse ++ c_acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hph7 : ∀ (ys acc : List (Option Bool)) (b : Option (Option Bool)) (v : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inl 7), (b, v), comb (stk4 [] acc [] ys) (fun _ => [])⟩
        (some ⟨none, (none, v), comb (stk4 [] (ys.reverse ++ acc) [] []) (fun _ => [])⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 7), (b, v),
          comb (stk4 [] acc [] []) (fun _ => [])⟩ =
          some ⟨none, (none, v), comb (stk4 [] acc [] []) (fun _ => [])⟩ := by
        simp only [TM2.step, hp7, stmt7, TM2.stepAux, hcomb_l, hs3, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_l _, hu3]
      simpa using evals_one hst
    | cons y ys ih =>
      intro acc b v
      have hst : TM2.step prog ⟨some (Sum.inl 7), (b, v),
          comb (stk4 [] acc [] (y :: ys)) (fun _ => [])⟩ =
          some ⟨some (Sum.inl 7), (some y, v),
            comb (stk4 [] (y :: acc) [] ys) (fun _ => [])⟩ := by
        simp only [TM2.step, hp7, stmt7, TM2.stepAux, hcomb_l, hs3, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_l _, hu3, hupd_l _, hu1]; rfl
      have hrest := ih (y :: acc) (some y) v
      have hcat : ys.reverse ++ y :: acc = (y :: ys).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  let Tpoly : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + hf.time + Polynomial.C 2 * outPoly
  let tmC : FinTM2 := {
    K := Fin 4 ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inl 0
    k₁ := Sum.inl 1
    Γ := fun k => match k with
      | Sum.inl _ => Option Bool
      | Sum.inr k₁ => hf.tm.Γ k₁
    Λ := Fin 8 ⊕ hf.tm.Λ
    main := Sum.inl 0
    ΛFin := inferInstance
    σ := Option (Option Bool) × hf.tm.σ
    initialState := (none, hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := inferInstance
    m := prog
  }
  exact {
    tm := tmC
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl (Option Bool)
    time := Tpoly
    outputsFun := fun p => Classical.choice (by
      rcases p with ⟨m, N_b, pub_b, y_b, r_b⟩
      set encIn := List.replicate m (some true) ++ [none] ++ N_b.map some ++ [none] ++
        pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some
      set encF := List.replicate m (some true) ++ [none] ++ N_b.map some ++ [none] ++ r_b.map some
      set d_b := factor (m, N_b, r_b)
      set encOut := N_b.map some ++ [none] ++ pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ d_b.map some
      set ctxRev := none :: (y_b.map some).reverse ++ (none :: (pub_b.map some).reverse ++
        (none :: (N_b.map some).reverse ++ []))
      have h0 := hph0 m (N_b.map some ++ [none] ++ pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some)
        [] none hf.tm.initialState
      have h1 := hph1 N_b (pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some)
        (none :: List.replicate m (some true) ++ []) [] (some none) hf.tm.initialState
      have h2 := hph2 pub_b (y_b.map some ++ [none] ++ r_b.map some)
        (none :: (N_b.map some).reverse ++ (none :: List.replicate m (some true) ++ []))
        (none :: (N_b.map some).reverse ++ []) (some none) hf.tm.initialState
      have h3 := hph3 y_b (r_b.map some)
        (none :: (N_b.map some).reverse ++ (none :: List.replicate m (some true) ++ []))
        (none :: (pub_b.map some).reverse ++ (none :: (N_b.map some).reverse ++ []))
        (some none) hf.tm.initialState
      have h4 := hph4 (r_b.map some)
        (none :: (N_b.map some).reverse ++ (none :: List.replicate m (some true) ++ []))
        ctxRev (some none) hf.tm.initialState
      have hfRev_eq : (r_b.map some).reverse ++
          (none :: (N_b.map some).reverse ++ (none :: List.replicate m (some true) ++ [])) = encF.reverse := by
        simp [encF, List.reverse_append, List.reverse_replicate, List.append_assoc]
      rw [hfRev_eq] at h4
      have h5 := hph5 encF.reverse ctxRev [] none hf.tm.initialState
      have hs0_nil : s0 [] = fun _ => [] := by
        funext k; simp only [s0]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hs0_nil] at h5
      have hmap_in : (encF.reverse.map hf.inputAlphabet.invFun).reverse ++ [] =
          List.map hf.inputAlphabet.invFun encF := by
        rw [List.append_nil, ← List.map_reverse, List.reverse_reverse]
      rw [hmap_in, List.length_reverse] at h5
      have hstk_init_f : s0 (List.map hf.inputAlphabet.invFun encF) =
          (initList hf.tm (List.map hf.inputAlphabet.invFun encF)).stk := by
        funext k; unfold initList; dsimp only [s0]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_init_f] at h5
      have hf_out := hf.outputsFun (m, N_b, r_b)
      have h6_run : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inr hf.tm.main), (none, hf.tm.initialState),
            comb (stk4 [] [] [] ctxRev) (initList hf.tm (List.map hf.inputAlphabet.invFun encF)).stk⟩
          (some ⟨some (Sum.inl 6), (none, hf.tm.initialState),
            comb (stk4 [] [] [] ctxRev) (haltList hf.tm (List.map hf.outputAlphabet.invFun d_b)).stk⟩)
          (hf.time.eval encF.length)) :=
        ⟨⟨⟨hf_out.steps, hrun1 hf_out.steps none (stk4 [] [] [] ctxRev)
          hf.tm.main hf.tm.initialState hf.tm.initialState _ _ hf_out.evals_in_steps⟩, hf_out.steps_le_m⟩⟩
      have hstk_halt_f : (haltList hf.tm (List.map hf.outputAlphabet.invFun d_b)).stk =
          s1 (List.map hf.outputAlphabet.invFun d_b) := by
        funext k; unfold haltList; dsimp only [s1]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_halt_f] at h6_run
      have h6 := hph6 (List.map hf.outputAlphabet.invFun d_b) ctxRev none hf.tm.initialState
      have hmap_out : ((List.map hf.outputAlphabet.invFun d_b).map (fun c => some (hf.outputAlphabet c))).reverse ++ ctxRev =
          encOut.reverse := by
        have hm1 : (List.map hf.outputAlphabet.invFun d_b).map (fun c => some (hf.outputAlphabet c)) =
            d_b.map some := by
          simp [List.map_map, Function.comp_def]
        rw [hm1]
        simp [encOut, ctxRev, List.reverse_append, List.append_assoc]
      rw [hmap_out, List.length_map] at h6
      have h7 := hph7 encOut.reverse [] none hf.tm.initialState
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h7
      have hencIn_assoc : encIn =
          List.replicate m (some true) ++ [none] ++
            (N_b.map some ++ [none] ++ pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some) := by
        simp [encIn, List.append_assoc]
      have h1_assoc : N_b.map some ++ [none] ++
          (pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some) =
          N_b.map some ++ [none] ++ pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some := by
        simp [List.append_assoc]
      have h2_assoc : pub_b.map some ++ [none] ++ (y_b.map some ++ [none] ++ r_b.map some) =
          pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some := by
        simp [List.append_assoc]
      rw [h1_assoc] at h1
      rw [h2_assoc] at h2
      have hchain := evals_trans (evals_trans (evals_trans (evals_trans (evals_trans
        (evals_trans (evals_trans (evals_trans h0 h1) h2) h3) h4) h5) h6_run) h6) h7
      have hlen_in : encIn.length = m + 1 + N_b.length + 1 + pub_b.length + 1 + y_b.length + 1 + r_b.length := by
        simp [encIn]; omega
      have hlen_f : encF.length = m + 1 + N_b.length + 1 + r_b.length := by
        simp [encF]; omega
      have hlen_out : encOut.length = N_b.length + 1 + pub_b.length + 1 + y_b.length + 1 + d_b.length := by
        simp [encOut]; omega
      have hlen_f_le : encF.length ≤ encIn.length := by omega
      have hhf_le : hf.time.eval encF.length ≤ hf.time.eval encIn.length :=
        poly_eval_mono hf.time hlen_f_le
      have hd_le : d_b.length ≤ outPoly.eval encIn.length :=
        (hout_len (m, N_b, r_b)).trans (poly_eval_mono outPoly hlen_f_le)
      have htime : (m + 1) + (N_b.length + 1) + (pub_b.length + 1) + (y_b.length + 1) +
          ((r_b.map some).length + 1) + (encF.length + 1) + hf.time.eval encF.length +
          (d_b.length + 1) + (encOut.length + 1) ≤ Tpoly.eval encIn.length := by
        simp only [Tpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, List.length_map]
        omega
      have hinit : initList tmC (List.map (Equiv.refl (Option Bool)).invFun encIn) =
          ⟨some (Sum.inl 0), (none, hf.tm.initialState),
            comb (stk4 (List.replicate m (some true) ++ [none] ++
              (N_b.map some ++ [none] ++ pub_b.map some ++ [none] ++ y_b.map some ++ [none] ++ r_b.map some))
              [] [] []) (fun _ => [])⟩ := by
        rw [← hencIn_assoc]
        unfold initList; congr 1; funext k
        rcases k with i | k₁
        · fin_cases i <;> simp [tmC, comb, stk4]
        · rfl
      have hhalt : haltList tmC (List.map (Equiv.refl (Option Bool)).invFun encOut) =
          ⟨none, (none, hf.tm.initialState),
            comb (stk4 [] encOut [] []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k
        rcases k with i | k₁
        · fin_cases i <;> simp [tmC, comb, stk4]
        · rfl
      have hres := evals_mono hchain htime
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmC (List.map (Equiv.refl (Option Bool)).invFun encIn))
        (some (haltList tmC (List.map (Equiv.refl (Option Bool)).invFun encOut)))
        (Tpoly.eval encIn.length))
      rw [hinit, hhalt]
      exact hres)
  }

/-- Given `(N, pub, y, d)` encoded as four bitstrings, RSA trapdoor decryption using a
nontrivial divisor `d` of `N` is computable in polynomial time on `TM2`. -/
def H1 : Prop :=
  let encDec := fun q : List Bool × List Bool × List Bool × List Bool =>
    q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++
      q.2.2.1.map some ++ [none] ++ q.2.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let rsaDec : List Bool × List Bool × List Bool × List Bool → List Bool := fun q =>
    let N := val q.1
    let pub := val q.2.1
    let y := val q.2.2.1
    let d := val q.2.2.2
    if 1 < d ∧ d < N ∧ d ∣ N then
      let φ := (d - 1) * (N / d - 1)
      let priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
      Computability.encodeNat (y ^ priv % N)
    else []
  Nonempty (TM2ComputableInPolyTime encDec id rsaDec)

/-- Average-case hardness of inverting RSA (`x ↦ x ^ pub % (p * q)`) for uniform distinct
primes `p, q < 2^m`, uniform prime public exponent `pub ∈ [2^m, 2^(m + 1))`, and uniform
message `x < p * q`. -/
def H2 : Prop :=
  let encRSA := fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ e : ℕ, ∀ (rsaInv : ℕ × List Bool × List Bool × List Bool × List Bool → List Bool)
      (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encRSA id rsaInv) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      1 / (m : ℚ) ^ e ≤
        (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          (((Finset.range (pq.1 * pq.2)).filter fun x =>
            val (rsaInv (m, Computability.encodeNat (pq.1 * pq.2),
              Computability.encodeNat pub,
              Computability.encodeNat (x ^ pub % (pq.1 * pq.2)),
              List.ofFn r)) ≠ x).card : ℚ) /
            ((pq.1 * pq.2 : ℕ) : ℚ)) /
          ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H2 := by
  rintro ⟨hdec⟩ ⟨e, hrsa⟩
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let encDec := fun q : List Bool × List Bool × List Bool × List Bool =>
    q.1.map some ++ [none] ++ q.2.1.map some ++ [none] ++
      q.2.2.1.map some ++ [none] ++ q.2.2.2.map some
  let encRSA := fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let rsaDec : List Bool × List Bool × List Bool × List Bool → List Bool := fun q =>
    let N := val q.1
    let pub := val q.2.1
    let y := val q.2.2.1
    let d := val q.2.2.2
    if 1 < d ∧ d < N ∧ d ∣ N then
      let φ := (d - 1) * (N / d - 1)
      let priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
      Computability.encodeNat (y ^ priv % N)
    else []
  refine ⟨e + 1, fun factor coins ⟨hfac⟩ => ?_⟩
  let rsaInv : ℕ × List Bool × List Bool × List Bool × List Bool → List Bool :=
    fun p => rsaDec (p.2.1, p.2.2.1, p.2.2.2.1, factor (p.1, p.2.1, p.2.2.2.2))
  have hrsaInv_poly : Nonempty (TM2ComputableInPolyTime encRSA id rsaInv) := by
    obtain ⟨hw⟩ := tm2_factor_with_ctx factor hfac
    exact tm2_comp_poly hw hdec
  obtain ⟨M, hM⟩ := hrsa rsaInv coins hrsaInv_poly
  refine ⟨max M 2, fun m hm => ?_⟩
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hrsa_m := hM m hmM
  set P : Finset ℕ := (Finset.range (2 ^ m)).filter Nat.Prime
  set PP : Finset (ℕ × ℕ) := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
  set E : Finset ℕ := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have h2P : 2 ∈ P := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2, Nat.prime_two⟩
  have h3P : 3 ∈ P := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2, Nat.prime_three⟩
  have hP2 : 2 ≤ P.card := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({2, 3} : Finset ℕ).card := by decide
      _ ≤ P.card := Finset.card_le_card hsub
  have hPP_card : PP.card + P.card = P.card * P.card := by
    have hdisj : Disjoint PP (P.image fun p => (p, p)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [PP, Finset.mem_filter, Finset.mem_product] at hx1
      simp only [Finset.mem_image] at hx2
      rcases hx2 with ⟨p, _, rfl⟩
      exact hx1.2 rfl
    have hunion : PP ∪ P.image (fun p => (p, p)) = P ×ˢ P := by
      ext ⟨p, q⟩
      simp only [PP, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro (⟨h, _⟩ | ⟨r, hr, heq⟩)
        · exact h
        · injection heq with h1 h2; subst h1; subst h2; exact ⟨hr, hr⟩
      · rintro ⟨hp, hq⟩
        by_cases heq : p = q
        · right; subst heq; exact ⟨p, hp, rfl⟩
        · left; exact ⟨⟨hp, hq⟩, heq⟩
    have himg : (P.image fun p => (p, p)).card = P.card :=
      Finset.card_image_of_injective P (fun a b h => congrArg Prod.fst h)
    rw [← Finset.card_product, ← hunion, Finset.card_union_of_disjoint hdisj, himg]
  have hPP_pos : 0 < PP.card := by
    have : 2 * P.card ≤ P.card * P.card := Nat.mul_le_mul_right P.card hP2
    omega
  have hP2_le_2PP : P.card * P.card ≤ 2 * PP.card := by
    have : 2 * P.card ≤ P.card * P.card := Nat.mul_le_mul_right P.card hP2
    omega
  have hE_pos : 0 < E.card := bertrand_Ico_card_pos m (by omega)
  set FailFac : Finset (ℕ × ℕ × (Fin (coins.eval m) → Bool)) :=
    (P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
      let d := val (factor (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
      ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)
  have hterm_le : ∀ pq ∈ PP, ∀ pub ∈ E, ∀ r : Fin (coins.eval m) → Bool,
      (((Finset.range (pq.1 * pq.2)).filter fun x =>
        val (rsaInv (m, Computability.encodeNat (pq.1 * pq.2),
          Computability.encodeNat pub,
          Computability.encodeNat (x ^ pub % (pq.1 * pq.2)),
          List.ofFn r)) ≠ x).card : ℚ) /
        ((pq.1 * pq.2 : ℕ) : ℚ) ≤
      if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0 := by
    intro pq hpq pub hpub r
    have hpq' := Finset.mem_filter.mp hpq
    have hp_mem := (Finset.mem_product.mp hpq'.1).1
    have hq_mem := (Finset.mem_product.mp hpq'.1).2
    have hne : pq.1 ≠ pq.2 := hpq'.2
    have hp : Nat.Prime pq.1 := (Finset.mem_filter.mp hp_mem).2
    have hq : Nat.Prime pq.2 := (Finset.mem_filter.mp hq_mem).2
    have hp_lt2m : pq.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hq_lt2m : pq.2 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
    have hpub_p : Nat.Prime pub := (Finset.mem_filter.mp hpub).2
    have h2m_le_pub : 2 ^ m ≤ pub := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpub).1).1
    have hp_lt : pq.1 < pub := lt_of_lt_of_le hp_lt2m h2m_le_pub
    have hq_lt : pq.2 < pub := lt_of_lt_of_le hq_lt2m h2m_le_pub
    have hN_pos : (0 : ℚ) < ((pq.1 * pq.2 : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hp.pos hq.pos)
    by_cases hfail : (pq.1, pq.2, r) ∈ FailFac
    · rw [if_pos hfail, div_le_one hN_pos]
      have hcard_le : ((Finset.range (pq.1 * pq.2)).filter fun x =>
          val (rsaInv (m, Computability.encodeNat (pq.1 * pq.2),
            Computability.encodeNat pub,
            Computability.encodeNat (x ^ pub % (pq.1 * pq.2)),
            List.ofFn r)) ≠ x).card ≤ pq.1 * pq.2 :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
      exact_mod_cast hcard_le
    · rw [if_neg hfail]
      have hd_good : let d := val (factor (m, Computability.encodeNat (pq.1 * pq.2), List.ofFn r))
          1 < d ∧ d < pq.1 * pq.2 ∧ d ∣ pq.1 * pq.2 := by
        by_contra hbad
        apply hfail
        simp only [FailFac, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨⟨hp_mem, hq_mem⟩, hbad⟩
      have hempty : ((Finset.range (pq.1 * pq.2)).filter fun x =>
          val (rsaInv (m, Computability.encodeNat (pq.1 * pq.2),
            Computability.encodeNat pub,
            Computability.encodeNat (x ^ pub % (pq.1 * pq.2)),
            List.ofFn r)) ≠ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Finset.mem_range] at hx
        push Not
        dsimp only [rsaInv, rsaDec, val]
        rw [val_encodeNat (pq.1 * pq.2), val_encodeNat pub, val_encodeNat (x ^ pub % (pq.1 * pq.2))]
        rw [if_pos hd_good, val_encodeNat]
        exact rsa_decrypt_correct hp hq hne hpub_p hp_lt hq_lt hx hd_good.1 hd_good.2.1 hd_good.2.2
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hsum_le :
      (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
        (((Finset.range (pq.1 * pq.2)).filter fun x =>
          val (rsaInv (m, Computability.encodeNat (pq.1 * pq.2),
            Computability.encodeNat pub,
            Computability.encodeNat (x ^ pub % (pq.1 * pq.2)),
            List.ofFn r)) ≠ x).card : ℚ) /
          ((pq.1 * pq.2 : ℕ) : ℚ)) ≤
      (E.card : ℚ) * (FailFac.card : ℚ) := by
    have hstep1 :
        (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          (((Finset.range (pq.1 * pq.2)).filter fun x =>
            val (rsaInv (m, Computability.encodeNat (pq.1 * pq.2),
              Computability.encodeNat pub,
              Computability.encodeNat (x ^ pub % (pq.1 * pq.2)),
              List.ofFn r)) ≠ x).card : ℚ) /
            ((pq.1 * pq.2 : ℕ) : ℚ)) ≤
        ∑ pq ∈ PP, ∑ _pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0 :=
      Finset.sum_le_sum fun pq hpq =>
        Finset.sum_le_sum fun pub hpub =>
          Finset.sum_le_sum fun r _ => hterm_le pq hpq pub hpub r
    have hconst :
        (∑ pq ∈ PP, ∑ _pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0) =
        (E.card : ℚ) *
          (∑ pq ∈ PP, ∑ r : Fin (coins.eval m) → Bool,
            if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hsub_PP : PP ⊆ P ×ˢ P := Finset.filter_subset _ _
    have hnonneg : ∀ pq ∈ P ×ˢ P,
        (0 : ℚ) ≤ ∑ r : Fin (coins.eval m) → Bool,
          if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0 := by
      intro pq _
      exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
    have hle_P :
        (∑ pq ∈ PP, ∑ r : Fin (coins.eval m) → Bool,
          if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0) ≤
        (∑ pq ∈ P ×ˢ P, ∑ r : Fin (coins.eval m) → Bool,
          if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_PP fun pq hpq _ => hnonneg pq hpq
    have heq_card :
        (∑ pq ∈ P ×ˢ P, ∑ r : Fin (coins.eval m) → Bool,
          if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0) = (FailFac.card : ℚ) := by
      rw [← Finset.sum_product']
      have hbij :
          (∑ x ∈ (P ×ˢ P) ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool)),
            if (x.1.1, x.1.2, x.2) ∈ FailFac then (1 : ℚ) else 0) =
          (∑ t ∈ P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool)),
            if t ∈ FailFac then (1 : ℚ) else 0) := by
        refine Finset.sum_nbij (fun x => (x.1.1, x.1.2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_product, Finset.mem_univ, and_true] at hx ⊢
          exact ⟨hx.1, hx.2⟩
        · intro x₁ _ x₂ _ h
          rcases x₁ with ⟨⟨a₁, b₁⟩, c₁⟩
          rcases x₂ with ⟨⟨a₂, b₂⟩, c₂⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at ht
          refine ⟨((t.1, t.2.1), t.2.2), ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
          exact ⟨ht.1, ht.2⟩
        · intro x _; rfl
      rw [hbij, Finset.sum_boole]
      have hfilt : (P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter
          (fun t => t ∈ FailFac) = FailFac := by
        ext t
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun ht => (Finset.mem_filter.mp ht).1
      rw [hfilt]
    calc _ ≤ (E.card : ℚ) *
          (∑ pq ∈ PP, ∑ r : Fin (coins.eval m) → Bool,
            if (pq.1, pq.2, r) ∈ FailFac then (1 : ℚ) else 0) := by
          rw [← hconst]; exact hstep1
      _ ≤ (E.card : ℚ) * (FailFac.card : ℚ) := by
          rw [← heq_card]
          exact mul_le_mul_of_nonneg_left hle_P (Nat.cast_nonneg _)
  have hden_rsa_pos : (0 : ℚ) < ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hPP_pos hE_pos) (Nat.two_pow_pos _))
  have hden_fac_pos : (0 : ℚ) < ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.card) (by omega : 0 < P.card))
      (Nat.two_pow_pos _))
  have hE_ne : (E.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hE_pos)
  have hPP_pos_q : (0 : ℚ) < (PP.card : ℚ) := Nat.cast_pos.mpr hPP_pos
  have h2c_pos_q : (0 : ℚ) < (2 : ℚ) ^ coins.eval m := by positivity
  have hrsa_upper :
      1 / (m : ℚ) ^ e ≤ (FailFac.card : ℚ) / ((PP.card : ℚ) * (2 : ℚ) ^ coins.eval m) := by
    have h1 := hrsa_m.trans (div_le_div_of_nonneg_right hsum_le (le_of_lt hden_rsa_pos))
    have hcast : ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ) =
        (E.card : ℚ) * ((PP.card : ℚ) * (2 : ℚ) ^ coins.eval m) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; ring
    rw [hcast, mul_div_mul_left _ _ hE_ne] at h1
    exact h1
  have hP2_le_2PP_q : (P.card : ℚ) * (P.card : ℚ) ≤ 2 * (PP.card : ℚ) := by
    exact_mod_cast hP2_le_2PP
  have hfactor2 :
      (FailFac.card : ℚ) / ((PP.card : ℚ) * (2 : ℚ) ^ coins.eval m) ≤
      2 * ((FailFac.card : ℚ) / ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ)) := by
    have hcast_fac : ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ) =
        (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval m := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; rfl
    rw [hcast_fac, mul_div_assoc', div_le_div_iff₀ (mul_pos hPP_pos_q h2c_pos_q)
      (by rw [← hcast_fac]; exact hden_fac_pos)]
    have hFail_nn : (0 : ℚ) ≤ (FailFac.card : ℚ) := Nat.cast_nonneg _
    have hle : (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval m ≤
        2 * ((PP.card : ℚ) * (2 : ℚ) ^ coins.eval m) := by
      nlinarith
    nlinarith
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
  have hme_pos : (0 : ℚ) < (m : ℚ) ^ e := by positivity
  have hpow_step : 1 / (m : ℚ) ^ (e + 1) ≤ (1 / 2 : ℚ) * (1 / (m : ℚ) ^ e) := by
    rw [pow_succ, show (1 / 2 : ℚ) * (1 / (m : ℚ) ^ e) = 1 / (2 * (m : ℚ) ^ e) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hfinal := hrsa_upper.trans hfactor2
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1
