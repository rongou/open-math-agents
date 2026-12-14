import OMAStatements.S_oeis_a327568
import Mathlib

namespace OMA.P327568
open Matrix

private lemma n2 (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) : (B ^ (2 ^ 2) - B) * (B ^ (2 ^ 2) - B) = 0 := by
  revert B; decide

private lemma field_bound {p : ℕ} [hp : Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (hA : IsUnit A) :
    A ^ (p * (p ^ 2 - 1)) = 1 := by
  have hp2 := hp.out.two_le
  have hN : (A ^ (p ^ 2) - A) * (A ^ (p ^ 2) - A) = 0 := by
    by_cases h2 : p = 2
    · subst h2; exact n2 A
    · obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := hp.out.eq_two_or_odd.elim (fun h => absurd h h2) fun _ => ⟨p / 2, by omega⟩
      have h2ne : (2 : ZMod p) ≠ 0 := fun h =>
        h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
      set t := A.trace; set Δ := t ^ 2 - 4 * A.det
      set δ : Matrix (Fin 2) (Fin 2) (ZMod p) := t • 1 - (2 : ZMod p) • A; set η := Δ ^ k
      have dsq : δ * δ = Δ • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [δ, Δ, t, mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
      have F2 : δ ^ p = t • 1 - (2 : ZMod p) • A ^ p := by
        rw [sub_pow_char_of_commute (p := p) (h := ((Commute.one_left A).smul_left t).smul_right 2),
          smul_pow, smul_pow, one_pow, ZMod.pow_card, ZMod.pow_card]
      have F3 : δ ^ p = η • δ := by
        rw [congrArg (δ ^ ·) hk, pow_succ, pow_mul, pow_two, dsq, smul_pow, one_pow, smul_mul_assoc, one_mul]
      set u := A ^ p - A
      have G1 : (2 : ZMod p) • u = (1 - η) • δ := by
        have : η • δ = t • 1 - (2 : ZMod p) • A ^ p := F3.symm.trans F2
        rw [sub_smul, one_smul, this, smul_sub]; dsimp [u, δ]; abel
      have hNu : A ^ (p ^ 2) - A = u ^ p + u := by
        have : u ^ p = (A ^ p) ^ p - A ^ p := sub_pow_char_of_commute (p := p) (h := (Commute.refl A).pow_left p)
        rw [this, pow_two, pow_mul]; dsimp [u]; abel
      have G2 : (2 : ZMod p) • u ^ p = ((1 - η) * η) • δ := by
        rw [← show ((2 : ZMod p) • u) ^ p = (2 : ZMod p) • u ^ p by rw [smul_pow, ZMod.pow_card],
          G1, smul_pow, ZMod.pow_card, F3, smul_smul]
      have G3 : (2 : ZMod p) • (A ^ (p ^ 2) - A) = ((1 - η) * (1 + η)) • δ := by
        rw [hNu, smul_add, G2, G1, ← add_smul]; congr 1; ring
      have hs : ((1 - η) * (1 + η)) * ((1 - η) * (1 + η)) * Δ = 0 := by
        have h3 : (1 - η) * (1 + η) * Δ = Δ - Δ ^ p := by rw [congrArg (Δ ^ ·) hk]; ring
        rw [ZMod.pow_card, sub_self] at h3; rw [mul_assoc, h3, mul_zero]
      have G4 : ((2 : ZMod p) * 2) • ((A ^ (p ^ 2) - A) * (A ^ (p ^ 2) - A)) = 0 := by
        rw [← smul_mul_smul_comm, G3, smul_mul_smul_comm, dsq, smul_smul, hs, zero_smul]
      exact (smul_eq_zero.mp G4).resolve_left (mul_ne_zero h2ne h2ne)
  have hNp : (A ^ (p ^ 2) - A) ^ p = 0 := by
    rw [congrArg ((A ^ (p ^ 2) - A) ^ ·) (show p = 2 + (p - 2) by omega), pow_add, pow_two, hN, zero_mul]
  rw [sub_pow_char_of_commute (p := p) (h := (Commute.refl A).pow_left _), sub_eq_zero, ← pow_mul] at hNp
  obtain ⟨g, rfl⟩ := hA
  have e : p ^ 2 * p = p * (p ^ 2 - 1) + p := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    obtain ⟨m, hm⟩ : ∃ m, p ^ 2 = m + 1 := ⟨p ^ 2 - 1, by omega⟩; rw [hm]; simp; ring
  have h3 : g ^ (p * (p ^ 2 - 1)) * g ^ p = 1 * g ^ p := by
    rw [← pow_add, ← e, one_mul]; exact Units.ext (by simpa using hNp)
  simpa using congrArg Units.val (mul_right_cancel h3)

private lemma powC {S : Type*} [Ring S] (p : ℕ) (z W : S) (hz : z = 1 + (p : S) * W) :
    ∀ k : ℕ, ∃ W', z ^ (p ^ k) = 1 + (p : S) ^ (k + 1) * W'
  | 0 => ⟨W, by simpa using hz⟩
  | k + 1 => by
      obtain ⟨W1, hW1⟩ := powC p z W hz k
      let y := z ^ (p ^ k)
      have hy : y = 1 + (p : S) * ((p : S) ^ k * W1) := by dsimp [y]; rw [hW1, pow_succ', mul_assoc]
      have hpow : ∀ j : ℕ, ∃ V, y ^ j = 1 + (p : S) * V := fun j => by
        induction j with
        | zero => exact ⟨0, by simp⟩
        | succ j ih => obtain ⟨V, hV⟩ := ih; exact ⟨(p : S) ^ k * W1 + V + V * ((p : S) * ((p : S) ^ k * W1)), by rw [pow_succ, hV, hy]; noncomm_ring⟩
      have hsum : ∀ n : ℕ, ∃ U, ∑ j ∈ Finset.range n, y ^ j = (n : S) + (p : S) * U := fun n => by
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ih =>
          obtain ⟨U, hU⟩ := ih; obtain ⟨V, hV⟩ := hpow n
          exact ⟨U + V, by rw [Finset.sum_range_succ, hU, hV]; push_cast; noncomm_ring⟩
      obtain ⟨U, hU⟩ := hsum p
      refine ⟨W1 * (1 + U), ?_⟩
      have h2 : y ^ p = 1 + (y - 1) * ∑ j ∈ Finset.range p, y ^ j := by rw [mul_geom_sum]; abel
      have h3 : y - 1 = (p : S) ^ (k + 1) * W1 := by dsimp [y]; rw [hW1]; abel
      have hc : W1 * (p : S) = (p : S) * W1 := (Nat.cast_commute p W1).eq.symm
      rw [pow_succ, pow_mul, h2, hU, h3,
        show (p : S) ^ (k + 1) * W1 * ((p : S) + (p : S) * U) = (p : S) ^ (k + 1) * (W1 * (p : S)) * (1 + U) by noncomm_ring,
        hc, pow_succ (p : S) (k + 1)]; noncomm_ring

end OMA.P327568

open Matrix OMA.P327568 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327568.main := fun p e hp he => by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set φ := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one fun g => ?_) ?_
  · set A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
    have h1 : φ.mapMatrix (A ^ (p * (p ^ 2 - 1)) - 1) = 0 := by
      rw [map_sub, map_pow, map_one, field_bound _ (g.isUnit.map φ.mapMatrix), sub_self]
    have h2 : ∀ i j, ∃ s : ZMod (p ^ e),
        (A ^ (p * (p ^ 2 - 1)) - 1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j = (p : ZMod (p ^ e)) * s := fun i j => by
      set r := (A ^ (p * (p ^ 2 - 1)) - 1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) i j
      have hr : ((r.val : ℕ) : ZMod (p ^ e)) = r := ZMod.natCast_zmod_val r
      have h0 : φ r = 0 := by
        have h := congrFun (congrFun h1 i) j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at h; exact h
      rw [← hr, map_natCast, ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0; exact ⟨m, by rw [← hr, hm]; push_cast; ring⟩
    choose Y hY using h2
    have h3 : A ^ (p * (p ^ 2 - 1)) = 1 + (p : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * Matrix.of Y := by
      have : A ^ (p * (p ^ 2 - 1)) - 1 = (p : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) * Matrix.of Y := by
        rw [← nsmul_eq_mul]; ext i j; rw [Matrix.smul_apply, nsmul_eq_mul, hY i j]; rfl
      rw [← this]; abel
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨W, hW⟩ := powC p _ _ h3 e'
    have h0 : (p : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (e' + 1)))) ^ (e' + 1) = 0 := by
      rw [← Nat.cast_pow]; exact CharP.cast_eq_zero _ _
    rw [h0, zero_mul, add_zero, ← pow_mul, show p * (p ^ 2 - 1) * p ^ e' = (p ^ 2 - 1) * p ^ (e' + 1) by ring] at hW
    exact Units.ext (by simpa [A] using hW)
  · have hcop : Nat.Coprime (p ^ 2 - 1) (p ^ e) := Nat.Coprime.pow_right e <|
      Nat.coprime_comm.mp <| hp.coprime_iff_not_dvd.mpr fun h => by
        have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
        have h3 := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) h
        rw [show p ^ 2 - (p ^ 2 - 1) = 1 by omega] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · have hcard : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 (by norm_num)
      haveI : Finite (GaloisField p 2) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
      obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p 2)ˣ)
      have hcu : Nat.card (GaloisField p 2)ˣ = p ^ 2 - 1 := by rw [Nat.card_units, hcard]
      let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2) (GaloisField.finrank p (by norm_num))
      set g0 := Algebra.leftMulMatrix b (γ : GaloisField p 2)
      let N : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)) := Matrix.of fun i j => ((g0 i j).val : ZMod (p ^ e))
      have hN : φ.mapMatrix N = g0 := by ext i j; simp [N, RingHom.mapMatrix_apply]
      have hdet : IsUnit N.det := by
        have hr : ((N.det.val : ℕ) : ZMod (p ^ e)) = N.det := ZMod.natCast_zmod_val _
        have h0 : φ N.det ≠ 0 := by
          rw [RingHom.map_det, hN]; exact ((isUnit_iff_isUnit_det g0).mp (γ.isUnit.map (Algebra.leftMulMatrix b))).ne_zero
        rw [← hr, map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h0
        rw [← hr, ZMod.isUnit_iff_coprime]; exact (hp.coprime_iff_not_dvd.mpr h0).symm.pow_right e
      obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det N).mpr hdet
      have h2 : N ^ Monoid.exponent (GL (Fin 2) (ZMod (p ^ e))) = 1 := by
        rw [← hu, ← Units.val_pow_eq_pow_val, Monoid.pow_exponent_eq_one u]; rfl
      have hk : g0 ^ Monoid.exponent (GL (Fin 2) (ZMod (p ^ e))) = 1 := by rw [← hN, ← map_pow, h2, map_one]
      rw [← map_pow, ← map_one (Algebra.leftMulMatrix b)] at hk
      rw [← hcu, ← hγ]; exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using Algebra.leftMulMatrix_injective b hk))
    · have upow : ∀ k : ℕ, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) ^ k = !![1, (k : ZMod (p ^ e)); 0, 1] := fun k => by
        induction k with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ k ih => rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]; ring
      obtain ⟨u, hu⟩ : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) := by
        rw [isUnit_iff_isUnit_det, det_fin_two_of]; simp
      have h2 := congrArg (fun v : GL (Fin 2) (ZMod (p ^ e)) => (v : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e))) 0 1)
        (Monoid.pow_exponent_eq_one u)
      simp only [Units.val_pow_eq_pow_val, hu, upow] at h2
      exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h2)
