import OMAStatements.S_mo_61300
import Mathlib

open OMA.S_mo_61300
open scoped BigOperators

namespace OMA.Mo61300

private theorem sum_nat {n : ℕ} (a : Fin n → ℕ) :
    sumNat a = ∑ i, a i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
      rw [sumNat, Fin.sum_univ_succ, ih]
      rfl

private theorem sum_fin {R : Type} [AddCommMonoid R] {n : ℕ} (a : Fin n → R) :
    sumFin a = ∑ i, a i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      rw [sumFin, Fin.sum_univ_succ, ih]
      rfl

private theorem shift {R : Type} [CommRing R] (d p e m Δ : ℕ)
    (hp : 2 ≤ p) (hΔ : Δ < p ^ e) (hr : ∀ x : R, x ^ p = 0 → x = 0)
    (ξ : (Fin (d + 1) → ℕ) → R) (hξ : IsTopCechClass d m ξ) :
    IsTopCechClass d (p ^ e * m - Δ) (frobShiftTopCech d p e Δ ξ) ∧
      ((∀ b, frobShiftTopCech d p e Δ ξ b = 0) → ∀ a, ξ a = 0) := by
  let q := p ^ e
  have hq : 0 < q := by dsimp [q]; positivity
  let decode (b : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :=
    (b i + if i = 0 then Δ else 0) / q
  have eval (b : Fin (d + 1) → ℕ) :
      frobShiftTopCech d p e Δ ξ b =
        if (b 0 + Δ) % q = 0 ∧ (∀ i : Fin d, b i.succ % q = 0)
        then ξ (decode b) ^ q else 0 := by
    unfold frobShiftTopCech
    change (if _ then ξ _ ^ q else 0) = _
    congr 2
    apply congrArg ξ
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [decode]
      rfl
    · simp [decode]
      rfl
  constructor
  · intro b hb
    rw [eval]
    split_ifs with hd <;> try rfl
    by_cases ha : IsNegBasis d m (decode b)
    · exfalso
      have hentry (i : Fin (d + 1)) :
          q * decode b i = b i + if i = 0 then Δ else 0 := by
        apply Nat.mul_div_cancel'
        apply Nat.dvd_of_mod_eq_zero
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hd.1
        · simpa using hd.2 j
      apply hb
      refine ⟨fun i => ?_, ?_⟩
      · have hi := Nat.mul_le_mul_left q (ha.1 i)
        rw [mul_one, hentry] at hi
        split at hi <;> omega
      · have hs : q * m = (∑ i, b i) + Δ := by
          calc
            q * m = q * ∑ i, decode b i := by rw [← sum_nat, ha.2]
            _ = ∑ i, q * decode b i := Finset.mul_sum ..
            _ = ∑ i, (b i + if i = 0 then Δ else 0) :=
              Finset.sum_congr rfl fun i _ => hentry i
            _ = _ := by rw [Finset.sum_add_distrib]; simp
        rw [sum_nat]
        change (∑ i, b i) = q * m - Δ
        omega
    · rw [hξ _ ha, zero_pow hq.ne']
  · intro hz a
    by_cases ha : IsNegBasis d m a
    · let b (i : Fin (d + 1)) := q * a i - if i = 0 then Δ else 0
      have hentry (i : Fin (d + 1)) :
          b i + (if i = 0 then Δ else 0) = q * a i := by
        have hi := Nat.mul_le_mul_left q (ha.1 i)
        rw [mul_one] at hi
        dsimp [b]
        split <;> omega
      have hzero : b 0 + Δ = q * a 0 := by simpa using hentry 0
      have hsucc (i : Fin d) : b i.succ = q * a i.succ := by simpa using hentry i.succ
      have hd : (b 0 + Δ) % q = 0 ∧ (∀ i : Fin d, b i.succ % q = 0) := by
        simp [hzero, hsucc]
      have hdecode : decode b = a := by
        funext i
        dsimp [decode]
        rw [hentry]
        simp [Nat.mul_div_cancel_left _ hq]
      have hpow (k : ℕ) (x : R) : x ^ (p ^ k) = 0 → x = 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, pow_mul]
            exact fun h => ih (hr _ h)
      have hh := hz b
      rw [eval, if_pos hd, hdecode] at hh
      exact hpow e _ hh
    · exact hξ a ha

private theorem tr0 (x y z : ℕ) : tripleNat x y z ⟨0, by decide⟩ = x := rfl
private theorem tr1 (x y z : ℕ) : tripleNat x y z ⟨1, by decide⟩ = y := rfl
private theorem tr2 (x y z : ℕ) : tripleNat x y z ⟨2, by decide⟩ = z := rfl

private theorem triple_eta (a : Fin 3 → ℕ) : tripleNat (a 0) (a 1) (a 2) = a := by
  funext i
  fin_cases i <;> rfl

private theorem basis (m x y z : ℕ) :
    IsNegBasis 2 m (tripleNat x y z) ↔
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x + y + z = m := by
  have hs : sumNat (tripleNat x y z) = x + y + z := by
    change x + (y + (z + 0)) = _
    omega
  unfold IsNegBasis
  rw [hs]
  constructor
  · intro ⟨h, hm⟩
    exact ⟨h 0, h 1, h 2, hm⟩
  · intro ⟨hx, hy, hz, hm⟩
    refine ⟨fun i => ?_, hm⟩
    fin_cases i <;> assumption

private theorem quintic_detect {R : Type} [CommRing R]
    (hr : ∀ x : R, x ^ 2 = 0 → x = 0) (m : ℕ) (ξ : (Fin 3 → ℕ) → R)
    (h : ∀ b, frobFermatQuintic m ξ b = 0) {x y z : ℕ}
    (hb : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x + y + z = m + 5)
    (hl : 3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) : ξ (tripleNat x y z) = 0 := by
  obtain ⟨hx, hy, hz, hs⟩ := hb
  apply hr
  rcases hl with hL | hL | hL
  · have hh := h (tripleNat (2*x-5) (2*y) (2*z))
    have h₀ : (2*x-5+5)/2 = x := by omega
    have h₁ : 2*y/2 = y := by omega
    have h₂ : 2*z/2 = z := by omega
    simpa (disch := omega) only [frobFermatQuintic, tr0, tr1, tr2, h₀, h₁, h₂,
      zero_add, add_zero, if_pos, if_neg] using hh
  · have hh := h (tripleNat (2*x) (2*y-5) (2*z))
    have h₀ : 2*x/2 = x := by omega
    have h₁ : (2*y-5+5)/2 = y := by omega
    have h₂ : 2*z/2 = z := by omega
    simpa (disch := omega) only [frobFermatQuintic, tr0, tr1, tr2, h₀, h₁, h₂,
      zero_add, add_zero, if_pos, if_neg] using hh
  · have hh := h (tripleNat (2*x) (2*y) (2*z-5))
    have h₀ : 2*x/2 = x := by omega
    have h₁ : 2*y/2 = y := by omega
    have h₂ : (2*z-5+5)/2 = z := by omega
    simpa (disch := omega) only [frobFermatQuintic, tr0, tr1, tr2, h₀, h₁, h₂,
      zero_add, add_zero, if_pos, if_neg] using hh

private theorem quintic_zero {R : Type} [CommRing R] (m : ℕ) (ξ : (Fin 3 → ℕ) → R)
    (h : ∀ x y z, (3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) → ξ (tripleNat x y z) = 0) :
    ∀ b, frobFermatQuintic m ξ b = 0 := by
  intro b
  simp only [frobFermatQuintic]
  split
  · rename_i hb
    obtain ⟨hx, hy, hz, _⟩ := hb
    change 1 ≤ b 0 at hx
    change 1 ≤ b 1 at hy
    change 1 ≤ b 2 at hz
    have h₀ : ξ (tripleNat ((b 0 + 5) / 2) (b 1 / 2) (b 2 / 2)) = 0 :=
      h _ _ _ (Or.inl (by omega))
    have h₁ : ξ (tripleNat (b 0 / 2) ((b 1 + 5) / 2) (b 2 / 2)) = 0 :=
      h _ _ _ (Or.inr (Or.inl (by omega)))
    have h₂ : ξ (tripleNat (b 0 / 2) (b 1 / 2) ((b 2 + 5) / 2)) = 0 :=
      h _ _ _ (Or.inr (Or.inr (by omega)))
    simp [h₀, h₁, h₂]
  · rfl

private theorem center_large {x y z : ℕ} (h : 3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) :
    tripleNat x y z ≠ tripleNat 2 2 2 := by
  intro he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  change x = 2 at h₀
  change y = 2 at h₁
  change z = 2 at h₂
  omega

private theorem quintic {R : Type} [CommRing R] (h2 : (2 : R) = 0) (h01 : (1 : R) ≠ 0)
    (hr : ∀ x : R, x ^ 2 = 0 → x = 0) :
    (∀ x y z : R, 5 * x ^ 4 = 0 → 5 * y ^ 4 = 0 → 5 * z ^ 4 = 0 →
      x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∃ ξ0 : (Fin 3 → ℕ) → R,
      IsTopCechClass 2 6 ξ0 ∧
      (∃ a, ξ0 a ≠ 0) ∧
      (∀ b, frobFermatQuintic 1 ξ0 b = 0) ∧
      (∀ ξ : (Fin 3 → ℕ) → R, IsTopCechClass 2 6 ξ →
        ((∀ b, frobFermatQuintic 1 ξ b = 0) ↔ ∃ c : R, ∀ a, ξ a = c * ξ0 a))) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ ξ : (Fin 3 → ℕ) → R, IsTopCechClass 2 (m + 5) ξ →
      (∀ b, frobFermatQuintic m ξ b = 0) → ∀ a, ξ a = 0) := by
  classical
  have h5 : (5 : R) = 1 := by calc
    (5 : R) = 2 * 2 + 1 := by ring
    _ = 1 := by simp [h2]
  have h4 (x : R) (h : 5 * x ^ 4 = 0) : x = 0 := by
    apply hr
    apply hr
    simpa [h5, ← pow_mul] using h
  refine ⟨fun x y z hx hy hz => ⟨h4 x hx, h4 y hy, h4 z hz⟩, ?_, ?_⟩
  · let t := tripleNat 2 2 2
    let ξ₀ (a : Fin 3 → ℕ) : R := if a = t then 1 else 0
    have ht : IsNegBasis 2 6 t := (basis 6 2 2 2).2 (by decide)
    have hzero (x y z : ℕ) (h : 3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) :
        ξ₀ (tripleNat x y z) = 0 := if_neg (center_large h)
    refine ⟨ξ₀, ?_, ⟨t, by simpa [ξ₀] using h01⟩, quintic_zero 1 ξ₀ hzero, ?_⟩
    · intro a ha
      apply if_neg
      intro he
      exact ha (he.symm ▸ ht)
    · intro ξ hξ
      constructor
      · intro hz
        refine ⟨ξ t, fun a => ?_⟩
        by_cases he : a = t
        · simp [he, ξ₀]
        · suffices ξ a = 0 by simpa [ξ₀, he]
          by_cases ha : IsNegBasis 2 6 a
          · rw [← triple_eta a] at he ha ⊢
            have hh := (basis 6 _ _ _).1 ha
            apply quintic_detect hr 1 ξ hz hh
            by_contra hn
            have hx : a 0 = 2 := by omega
            have hy : a 1 = 2 := by omega
            have hz' : a 2 = 2 := by omega
            exact he (by simp [hx, hy, hz', t])
          · exact hξ a ha
      · rintro ⟨c, hc⟩
        apply quintic_zero
        intro x y z h
        rw [hc, hzero x y z h, mul_zero]
  · intro m hm ξ hξ hz a
    by_cases ha : IsNegBasis 2 (m + 5) a
    · rw [← triple_eta a] at ha ⊢
      have hh := (basis (m + 5) _ _ _).1 ha
      exact quintic_detect hr m ξ hz hh (by omega)
    · exact hξ a ha

private theorem cubic {R : Type} [CommRing R] (hr : ∀ x : R, x ^ 2 = 0 → x = 0) :
    (∀ ξ : (Fin 3 → ℕ) → R, IsTopCechClass 2 3 ξ →
      ∀ b, frobPlaneCubic (1 : R) 1 1 0 ξ b = 0) ∧
    (∀ ξ : (Fin 3 → ℕ) → R, IsTopCechClass 2 3 ξ →
      (∀ b, frobPlaneCubic (1 : R) 1 1 1 ξ b = 0) → ∀ a, ξ a = 0) := by
  have htr (a : Fin 3 → ℕ) (h : IsNegBasis 2 3 a) : a = tripleNat 1 1 1 := by
    rw [← triple_eta a] at h ⊢
    obtain ⟨hx, hy, hz, hs⟩ := (basis 3 _ _ _).1 h
    congr 1 <;> omega
  constructor
  · intro ξ _ b
    by_cases h : IsNegBasis 2 3 b
    · rw [htr b h]
      simp only [frobPlaneCubic, tr0, tr1, tr2]
      norm_num
    · simp only [frobPlaneCubic]
      split
      · rename_i hb
        exfalso
        apply h
        rw [← triple_eta b, basis]
        exact hb
      · rfl
  · intro ξ hξ hz a
    by_cases ha : IsNegBasis 2 3 a
    · rw [htr a ha]
      apply hr
      have hh := hz (tripleNat 1 1 1)
      simp only [frobPlaneCubic, tr0, tr1, tr2] at hh
      norm_num at hh
      exact hh
    · exact hξ a ha

private theorem iterate (V : ℕ → Type) (z : ∀ k, V k)
    (F : ∀ k, V k → V (k + 1)) (h : ∀ k, F k (z k) = z (k + 1))
    (e₁ e₂ : ℕ) (he : e₁ ≤ e₂) (x : V 0)
    (hx : iterMap V F e₁ x = z e₁) : iterMap V F e₂ x = z e₂ := by
  induction he with
  | refl => exact hx
  | @step k _ ih => rw [iterMap, ih, h]

private theorem pairing {R : Type} [CommRing R] {n m : ℕ}
    (M : Fin m → Fin n → R) (φ : R → R) (η : Fin m → R) (ξ : Fin n → R) :
    sumFin (fun i => η i * semilinearFrob M φ ξ i) =
      sumFin (fun j => cartierTrace M η j * φ (ξ j)) := by
  simp only [semilinearFrob, cartierTrace, sum_fin, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by ring

private theorem trace_injective {R : Type} [CommRing R] {n m : ℕ}
    (M : Fin m → Fin n → R) (φ : R → R) (hφ : ∀ x : R, φ x = 0 → x = 0)
    (hs : ∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w)
    (ξ : Fin n → R) (hξ : ∀ i, semilinearFrob M φ ξ i = 0) (j : Fin n) : ξ j = 0 := by
  let w (k : Fin n) : R := if k = j then 1 else 0
  obtain ⟨η, hη⟩ := hs w
  have hh := pairing M φ η ξ
  rw [hη] at hh
  apply hφ
  simpa [hξ, sum_fin, w, ite_mul] using hh.symm

end OMA.Mo61300

open OMA.Mo61300 in
theorem OMA.solution : type_of% @OMA.S_mo_61300.main := by
  refine ⟨@shift, @quintic, @cubic, iterate, fun R _ n m M φ => ?_⟩
  refine ⟨pairing M φ, trace_injective M φ, ?_⟩
  rintro _ hφ ⟨ξ, ⟨j, hj⟩, hξ⟩ hs
  exact hj (trace_injective M φ hφ hs ξ hξ j)
