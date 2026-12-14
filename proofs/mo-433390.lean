import OMAStatements.S_mo_433390
import Mathlib

open scoped TensorProduct

open TensorProduct

theorem OMA.mo433390_charP.{w1, w2} (p : ℕ) [hp : Fact p.Prime] (R : Type w1) [CommRing R]
    [CharP R p] (A : Type w2) [CommRing A] [Algebra R A] [Nontrivial A] : CharP A p := by
  have h0 : (p : A) = 0 := by
    rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]
  have hd : ringChar A ∣ p := (ringChar.spec A p).1 h0
  rcases hp.out.eq_one_or_self_of_dvd _ hd with h | h
  · exact absurd h CharP.ringChar_ne_one
  · exact h ▸ ringChar.charP A

theorem OMA.mo433390_helper.{w1, w2} (p : ℕ) [Fact p.Prime] (R : Type w1) [CommRing R]
    [CharP R p] (S : Type w2) [CommRing S] [Algebra R S] :
    letI : Algebra R (PerfectClosure R p) := (PerfectClosure.of R p).toAlgebra
    IsHomeomorph (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] PerfectClosure R p)) := by
  let _ : Algebra R (PerfectClosure R p) := (PerfectClosure.of R p).toAlgebra
  set f : S →+* S ⊗[R] PerfectClosure R p := Algebra.TensorProduct.includeLeftRingHom
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    rcases subsingleton_or_nontrivial (S ⊗[R] PerfectClosure R p) with hT | hT
    · exact ⟨1, one_pos, 0, Subsingleton.elim _ _⟩
    have := OMA.mo433390_charP p R (S ⊗[R] PerfectClosure R p)
    suffices h : ∃ m : ℕ, x ^ (p ^ m) ∈ f.range by
      obtain ⟨m, hm⟩ := h
      exact ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m, hm⟩
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp [f]⟩
    | tmul s r =>
      induction r using PerfectClosure.induction_on with
      | _ q =>
        obtain ⟨n, r0⟩ := q
        refine ⟨n, algebraMap R S r0 * s ^ (p ^ n), ?_⟩
        rw [Algebra.TensorProduct.tmul_pow, PerfectClosure.mk_pow]
        have : PerfectClosure.mk R p (n, r0 ^ p ^ n) = algebraMap R (PerfectClosure R p) r0 := by
          have key : ∀ k : ℕ, ∀ x : R, PerfectClosure.mk R p (k, x ^ p ^ k) =
              PerfectClosure.mk R p (0, x) := by
            intro k
            induction k with
            | zero => intro x; simp
            | succ k ih =>
              intro x
              rw [pow_succ, pow_mul, PerfectClosure.mk_succ_pow, ih]
          rw [key]; rfl
        rw [this]
        show (algebraMap R S r0 * s ^ p ^ n) ⊗ₜ[R] (1 : PerfectClosure R p) = _
        rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [add_pow_char_pow]
      refine f.range.add_mem ?_ ?_
      · rw [pow_add, pow_mul]; exact f.range.pow_mem ha _
      · rw [add_comm, pow_add, pow_mul]; exact f.range.pow_mem hb _
  · intro s hs
    rw [RingHom.mem_ker] at hs
    rw [mem_nilradical]
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact ⟨1, Subsingleton.elim _ _⟩
    have := OMA.mo433390_charP p R S
    let _ : Algebra R (PerfectClosure S p) :=
      ((PerfectClosure.of S p).comp (algebraMap R S)).toAlgebra
    let g0 : PerfectClosure R p →+* PerfectClosure S p :=
      PerfectClosure.lift R p (PerfectClosure S p) ((PerfectClosure.of S p).comp (algebraMap R S))
    have hg0 : ∀ r : R, g0 (PerfectClosure.of R p r) = PerfectClosure.of S p (algebraMap R S r) := by
      intro r
      have := congrArg (fun h : R →+* PerfectClosure S p => h r)
        ((PerfectClosure.lift R p (PerfectClosure S p)).left_inv
          ((PerfectClosure.of S p).comp (algebraMap R S)))
      exact this
    let A1 : S →ₐ[R] PerfectClosure S p :=
      { PerfectClosure.of S p with commutes' := fun r => rfl }
    let A2 : PerfectClosure R p →ₐ[R] PerfectClosure S p :=
      { g0 with commutes' := fun r => hg0 r }
    have h1 := congrArg (Algebra.TensorProduct.productMap A1 A2) hs
    rw [map_zero] at h1
    change Algebra.TensorProduct.productMap A1 A2 (s ⊗ₜ[R] 1) = 0 at h1
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one] at h1
    change PerfectClosure.of S p s = 0 at h1
    rw [PerfectClosure.of_apply, ← PerfectClosure.mk_zero, PerfectClosure.mk_eq_iff] at h1
    obtain ⟨z, hz⟩ := h1
    refine ⟨p ^ z, ?_⟩
    simp only [Prod.snd_zero, iterate_map_zero] at hz
    rw [iterate_frobenius] at hz
    simpa using hz

theorem OMA.solution : type_of% @OMA.S_mo_433390.main :=
  fun p _ R _ _ S _ _ => OMA.mo433390_helper p R S
