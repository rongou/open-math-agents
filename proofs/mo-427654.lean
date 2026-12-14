import OMAStatements.S_mo_427654
import Mathlib

-- Problem: mo-427654
-- Upstream: https://mathoverflow.net/questions/427654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_427654

open OMA.S_mo_427654
open scoped Matrix

variable {K L : ℕ} {R : Type} [CommRing R]

theorem kron_mul (A C : Matrix (Fin K) (Fin K) R) (B D : Matrix (Fin L) (Fin L) R) :
    kron A B * kron C D = kron (A * C) (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

theorem kron_one : kron (1 : Matrix (Fin K) (Fin K) R) (1 : Matrix (Fin L) (Fin L) R) = 1 :=
  Matrix.one_kronecker_one

theorem conjugate (A B : Matrix (Fin L) (Fin L) R)
    (C U W : Matrix (Fin K) (Fin K) R) (μ : Fin K → R)
    (h : W * U = 1) (hC : W * C * U = Matrix.diagonal μ) :
    kron W (1 : Matrix (Fin L) (Fin L) R) * (kron 1 A + kron C B) *
      kron U (1 : Matrix (Fin L) (Fin L) R) = blockDiag (fun k => A + μ k • B) := by
  rw [mul_add, add_mul, kron_mul, kron_mul, kron_mul, kron_mul,
    mul_one, one_mul, one_mul, h, hC]
  simp only [mul_one]
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases hij : i = j <;> simp [kron, blockDiag, Matrix.one_apply, Matrix.diagonal_apply, hij]

theorem block_mul (A B : Fin K → Matrix (Fin L) (Fin L) R) :
    blockDiag A * blockDiag B = blockDiag (fun i => A i * B i) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiag, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have hh (k : Fin K) : k = i → k ≠ j := by aesop
    simp only [hij, if_false]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hki : i = k
    · simp [hki, hh k hki.symm]
    · simp [hki]

theorem block_diagonal (d : Fin K → Fin L → R) :
    blockDiag (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun idx : Fin K × Fin L => d idx.1 idx.2) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  simp [blockDiag, Matrix.diagonal_apply, Prod.mk.injEq]
  split <;> simp_all

theorem decomp (A B : Matrix (Fin L) (Fin L) R) :
      blockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (pathAdj K R) B ∧
      periodicBlockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (cycleAdj K R) B := by
  constructor
  · ext ⟨i,p⟩ ⟨j,q⟩
    by_cases h : i = j
    · subst j
      simp [blockTridiag, kron, pathAdj, Matrix.one_apply]
    · simp [blockTridiag, kron, pathAdj, Matrix.one_apply, h]
  · ext ⟨i,p⟩ ⟨j,q⟩
    simp only [periodicBlockTridiag, kron, cycleAdj, Matrix.of_apply, Matrix.add_apply,
      Matrix.one_apply, add_mul]
    split <;> split <;> split <;> simp_all [add_assoc]

theorem fourier_inverse (ω t : R) (hK : 0 < K) (hω : ω ^ K = 1)
    (ht : t * (K : R) = 1)
    (hs : ∀ d : ℕ, 0 < d → d < K → ∑ j : Fin K, ω ^ (d * j.val) = 0) :
    (t • dftMatrix K (ω ^ (K - 1))) * dftMatrix K ω = 1 := by
  ext i j
  let c := (K - 1) * i.val + j.val
  let d := c % K
  have hci : (K - 1) * i.val + i.val = K * i.val := by
    calc
      _ = (K - 1 + 1) * i.val := by rw [Nat.add_mul, one_mul]
      _ = _ := by congr 1; omega
  have hc0 : Nat.ModEq K ((K - 1) * i.val + i.val) 0 := by
    rw [hci]
    simp [Nat.ModEq]
  have hd : d = 0 ↔ i = j := by
    constructor
    · intro hz
      have hc : Nat.ModEq K ((K - 1) * i.val + j.val) 0 := by
        change c % K = 0 % K
        simpa [d] using hz
      have hh := Nat.ModEq.add_left_cancel' ((K - 1) * i.val) (hc0.trans hc.symm)
      apply Fin.ext
      change i.val % K = j.val % K at hh
      simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh
    · intro hh
      subst j
      simpa [c, d, Nat.ModEq] using hc0
  have hp (k : Fin K) : (t * (ω ^ (K - 1)) ^ (i.val * k.val)) * ω ^ (k.val * j.val) =
      t * ω ^ (d * k.val) := by
    rw [mul_assoc, ← pow_mul, ← pow_add]
    congr 1
    calc
      _ = ω ^ (c * k.val) := by congr 1; dsimp [c]; ring
      _ = ω ^ (d * k.val) := by rw [pow_mul, pow_mul, pow_eq_pow_mod c hω]
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dftMatrix, Matrix.of_apply, hp,
    ← Finset.mul_sum, Matrix.one_apply]
  by_cases hij : i = j
  · have hdz := hd.mpr hij
    simp [hdz, hij, ht]
  · have hdp : 0 < d := Nat.pos_of_ne_zero (fun hz => hij (hd.mp hz))
    have hdl : d < K := Nat.mod_lt _ hK
    simp [hij, hs d hdp hdl]

theorem fourier_cycle (ω : R) (hK : 0 < K) (hω : ω ^ K = 1) :
    cycleAdj K R * dftMatrix K ω = dftMatrix K ω *
      Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
  ext i k
  let a : Fin K := ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩
  let b : Fin K := ⟨(i.val + (K - 1)) % K, Nat.mod_lt _ hK⟩
  have ha (j : Fin K) : (i.val + 1) % K = j.val ↔ j = a := by
    rw [Fin.ext_iff]
    exact eq_comm
  have hb0 : (b.val + 1) % K = i.val := by
    change (((i.val + (K - 1)) % K) + 1) % K = i.val
    rw [Nat.mod_add_mod]
    have hh : i.val + (K - 1) + 1 = i.val + K := by omega
    rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hb (j : Fin K) : (j.val + 1) % K = i.val ↔ j = b := by
    constructor
    · intro h
      have hh : Nat.ModEq K (j.val + 1) (b.val + 1) := h.trans hb0.symm
      have he := Nat.ModEq.add_right_cancel' 1 hh
      apply Fin.ext
      exact (Nat.mod_eq_of_lt j.isLt).symm.trans (he.trans (Nat.mod_eq_of_lt b.isLt))
    · rintro rfl
      exact hb0
  have hpa : ω ^ (a.val * k.val) = ω ^ (i.val * k.val) * ω ^ k.val := by
    change ω ^ (((i.val + 1) % K) * k.val) = _
    rw [pow_mul, ← pow_eq_pow_mod (i.val + 1) hω, ← pow_mul, Nat.add_mul, one_mul, pow_add]
  have hpb : ω ^ (b.val * k.val) = ω ^ (i.val * k.val) * ω ^ ((K - 1) * k.val) := by
    change ω ^ (((i.val + (K - 1)) % K) * k.val) = _
    rw [pow_mul, ← pow_eq_pow_mod (i.val + (K - 1)) hω, ← pow_mul, Nat.add_mul, pow_add]
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [cycleAdj, dftMatrix, Matrix.of_apply, ha, hb, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hpa, hpb, mul_add]

end OMA.Aux_mo_427654

open OMA.S_mo_427654 OMA.Aux_mo_427654

theorem OMA.solution : type_of% @OMA.S_mo_427654.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L R _ _ A B hA hB
    have ha (i : Fin K) (p q : Fin L) : star (A i q p) = A i p q :=
      congrFun (congrFun (hA i) p) q
    have hb (p q : Fin L) : star (B q p) = B p q :=
      congrFun (congrFun hB p) q
    constructor
    · ext ⟨i,p⟩ ⟨j,q⟩
      by_cases h : i = j
      · subst j
        simp [adjoint, blockTridiag, ha]
      · simp only [adjoint, blockTridiag, Matrix.of_apply, h, Ne.symm h, if_false]
        by_cases hn : i.val + 1 = j.val ∨ j.val + 1 = i.val
        · have hn' := Or.symm hn
          simp [hn, hn', hb]
        · have hn' : ¬(j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun hh => hn hh.symm
          simp [hn, hn']
    · ext ⟨i,p⟩ ⟨j,q⟩
      by_cases h : i = j
      · subst j
        simp only [adjoint, periodicBlockTridiag, Matrix.of_apply, if_true, star_add, ha]
        split <;> simp_all
      · simp only [adjoint, periodicBlockTridiag, Matrix.of_apply, h, Ne.symm h, if_false,
          star_add, star_zero, zero_add]
        by_cases h₁ : (i.val + 1) % K = j.val <;>
          by_cases h₂ : (j.val + 1) % K = i.val <;> simp_all [add_comm]
  · intro K L R _ A hL hA i j p q h
    by_cases hij : i = j
    · subst j
      simp only [blockTridiag, Matrix.of_apply, if_true]
      apply hA i
      omega
    · simp only [blockTridiag, Matrix.of_apply, hij, if_false]
      split
      · rename_i hnear
        rw [Matrix.one_apply]
        by_cases hpq : p = q
        · subst q
          rcases hnear with hn | hn
          · rw [← hn, Nat.add_mul] at h
            omega
          · rw [← hn, Nat.add_mul] at h
            omega
        · simp [hpq]
      · rfl
  · intro K L R _ A B
    exact decomp A B
  · intro K L R _ A B C U W μ V Vinv lam h hC hV hD
    dsimp only
    have hc := conjugate A B C U W μ h hC
    have hI : blockDiag (fun k => Vinv k * V k) = (1 : Matrix (Fin K × Fin L) (Fin K × Fin L) R) := by
      simp only [hV]
      rw [← kron_one (K := K) (L := L) (R := R)]
      ext ⟨i,p⟩ ⟨j,q⟩
      by_cases h : i = j <;> simp [blockDiag, kron, Matrix.one_apply, h]
    refine ⟨?_, hc, ?_⟩
    · rw [mul_assoc, ← mul_assoc (kron W _) (kron U _), kron_mul, h, mul_one, kron_one,
        one_mul, block_mul, hI]
    · calc
        _ = blockDiag Vinv *
              (kron W (1 : Matrix (Fin L) (Fin L) R) * (kron 1 A + kron C B) *
                kron U (1 : Matrix (Fin L) (Fin L) R)) * blockDiag V := by
                  simp only [mul_assoc]
        _ = _ := by
          rw [hc, block_mul, block_mul]
          simp only [hD]
          exact block_diagonal lam
  · intro K L R _ ω t A B hK hω ht hs
    dsimp only
    have h := fourier_inverse ω t hK hω ht hs
    have hc := fourier_cycle ω hK hω
    have hD : (t • dftMatrix K (ω ^ (K - 1))) * cycleAdj K R * dftMatrix K ω =
        Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
      rw [mul_assoc, hc, ← mul_assoc, h, one_mul]
    refine ⟨h, hD, ?_⟩
    rw [(decomp A B).2]
    exact conjugate A B (cycleAdj K R) (dftMatrix K ω) (t • dftMatrix K (ω ^ (K - 1))) _ h hD
  · intro K L R _ m hm0 hmK A B
    dsimp only
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [blockTridiag, splitBlockTridiag, interfaceCoupling, Matrix.of_apply,
      Matrix.add_apply, Fin.ext_iff]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> first | omega | simp_all
  · intro K L R _ hK A B
    dsimp only
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [periodicBlockTridiag, blockTridiag, interfaceCoupling, Matrix.of_apply,
      Matrix.add_apply, Fin.ext_iff]
    have hi := i.isLt
    have hj := j.isLt
    have step (a b : Fin K) : (a.val + 1) % K = b.val ↔ a.val + 1 = b.val ∨
        (a.val = K - 1 ∧ b.val = 0) := by
      have ha := a.isLt
      have hb := b.isLt
      by_cases h : a.val + 1 < K
      · rw [Nat.mod_eq_of_lt h]
        omega
      · have hh : a.val + 1 = K := by omega
        rw [hh, Nat.mod_self]
        omega
    simp only [step]
    split_ifs <;> first | omega | simp_all
  · intro N r R _ Q Qinv d Z Zstar S lam dInv x hQi hQ hd he
    dsimp only
    let y := Qinv.mulVec x
    let U := Qinv * Z
    let V := Zstar * Q
    let w := S.mulVec (V.mulVec y)
    change x = Q.mulVec y ∧ (∀ α, y α = -(dInv α * (U.mulVec w) α)) ∧
      (1 + S * V * Matrix.diagonal dInv * U).mulVec w = 0
    have hx : Q.mulVec y = x := by
      simp [y, hQ]
    have he' : (Matrix.diagonal d).mulVec y + U.mulVec w = lam • y := by
      calc
        _ = Qinv.mulVec ((Q * Matrix.diagonal d * Qinv + Z * S * Zstar).mulVec x) := by
          rw [Matrix.add_mulVec, Matrix.mulVec_add]
          congr 1
          · simp only [y, ← Matrix.mulVec_mulVec]
            rw [Matrix.mulVec_mulVec _ Qinv Q, hQi, Matrix.one_mulVec]
          · simp only [U, w, V, ← Matrix.mulVec_mulVec]
            rw [hx]
        _ = _ := by rw [he, Matrix.mulVec_smul]
    have hy (α : Fin N) : y α = -(dInv α * (U.mulVec w) α) := by
      have hh := congrFun he' α
      simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hh
      calc
        y α = dInv α * ((d α - lam) * y α) := by
          rw [← mul_assoc, mul_comm (dInv α), hd α, one_mul]
        _ = -(dInv α * (U.mulVec w) α) := by
          have hsub : (d α - lam) * y α = -(U.mulVec w) α := by
            linear_combination hh
          rw [hsub, mul_neg]
    refine ⟨hx.symm, hy, ?_⟩
    have hy' : y = - (Matrix.diagonal dInv).mulVec (U.mulVec w) := by
      funext α
      simpa only [Pi.neg_apply, Matrix.mulVec_diagonal] using hy α
    have hw : w = - S.mulVec (V.mulVec ((Matrix.diagonal dInv).mulVec (U.mulVec w))) := by
      calc
        w = S.mulVec (V.mulVec y) := rfl
        _ = _ := by rw [hy', Matrix.mulVec_neg, Matrix.mulVec_neg]
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact eq_neg_iff_add_eq_zero.mp hw
  · intro K L R _ A lam v w hv hw hK h0
    let M := blockTridiag A (1 : Matrix (Fin L) (Fin L) R)
    let u := v - w
    have hu : M.mulVec u = lam • u := by
      change M.mulVec (v - w) = lam • (v - w)
      rw [Matrix.mulVec_sub, hv, hw, smul_sub]
    have hz : ∀ n : ℕ, ∀ hn : n < K, ∀ p : Fin L, u (⟨n, hn⟩, p) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn p
        by_cases hn0 : n = 0
        · subst n
          exact sub_eq_zero.mpr (h0 p)
        · let i : Fin K := ⟨n - 1, by omega⟩
          let j : Fin K := ⟨n, hn⟩
          have hi : i.val + 1 = j.val := by dsimp [i, j]; omega
          have hrow := congrFun hu (i,p)
          change (∑ a : Fin K × Fin L, M (i,p) a * u a) = lam * u (i,p) at hrow
          have hprev : u (i,p) = 0 := ih (n - 1) (by omega) i.isLt p
          rw [hprev, mul_zero] at hrow
          have hentry : M (i,p) (j,p) = 1 := by
            have hij : i ≠ j := by intro he; rw [he] at hi; omega
            simp [M, blockTridiag, hij, hi, Matrix.one_apply]
          rw [Finset.sum_eq_single (j,p)] at hrow
          · rw [hentry, one_mul] at hrow
            exact hrow
          · intro a ha hne
            rcases a with ⟨k,q⟩
            by_cases hk : k.val < n
            · rw [ih k.val hk k.isLt q, mul_zero]
            · have hik : i ≠ k := by
                intro he
                have he' := congrArg Fin.val he
                dsimp [i] at he'
                omega
              by_cases hkn : k.val = n
              · have hkj : k = j := Fin.ext hkn
                subst k
                have hpq : p ≠ q := by
                  intro he
                  subst q
                  exact hne rfl
                simp [M, blockTridiag, hik, hi, Matrix.one_apply, hpq]
              · have hnot : ¬(i.val + 1 = k.val ∨ k.val + 1 = i.val) := by
                  dsimp [i]
                  omega
                simp [M, blockTridiag, hik, hnot]
          · simp
    funext a
    rcases a with ⟨i,p⟩
    exact sub_eq_zero.mp (hz i.val i.isLt p)
  · intro L R _ h A hh
    let H : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1
    change kron (h • H) (1 : Matrix (Fin L) (Fin L) R) * kron H 1 = 1 ∧
      kron (h • H) (1 : Matrix (Fin L) (Fin L) R) *
        blockTridiag (fun _ : Fin 2 => A) 1 * kron H 1 =
        blockDiag (fun k : Fin 2 => if k.val = 0 then A + 1 else A - 1) ∧
      kron (h • H) (1 : Matrix (Fin L) (Fin L) R) *
        periodicBlockTridiag (fun _ : Fin 2 => A) 1 * kron H 1 =
        blockDiag (fun k : Fin 2 => if k.val = 0 then A + (2 : R) • 1 else A - (2 : R) • 1)
    have hH : (h • H) * H = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination hh
    have hp : (h • H) * pathAdj 2 R * H =
        Matrix.diagonal (fun k : Fin 2 => if k.val = 0 then (1 : R) else -1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, pathAdj, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination hh | linear_combination -hh
    have hc : (h • H) * cycleAdj 2 R * H =
        Matrix.diagonal (fun k : Fin 2 => if k.val = 0 then (2 : R) else -2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, cycleAdj, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination 2 * hh | linear_combination -2 * hh
    refine ⟨?_, ?_, ?_⟩
    · rw [kron_mul, hH, mul_one, kron_one]
    · rw [(decomp A (1 : Matrix (Fin L) (Fin L) R)).1, conjugate A 1 _ _ _ _ hH hp]
      congr 1
      funext k
      fin_cases k <;> simp [sub_eq_add_neg]
    · rw [(decomp A (1 : Matrix (Fin L) (Fin L) R)).2, conjugate A 1 _ _ _ _ hH hc]
      congr 1
      funext k
      fin_cases k <;> simp [sub_eq_add_neg]
