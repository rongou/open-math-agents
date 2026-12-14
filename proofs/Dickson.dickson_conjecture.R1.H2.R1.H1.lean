import OMAReductions.R_Dickson_dickson_conjecture_R1_H2_R1
import Mathlib

namespace DicksonW
open Polynomial

lemma lin (f : ℤ[X]) (hf : f.degree = 1) : f = C (f.coeff 1) * X + C (f.coeff 0) :=
  Polynomial.eq_X_add_C_of_degree_le_one (le_of_eq hf)

lemma eval_lin (f : ℤ[X]) (hf : f.degree = 1) (n : ℤ) :
    f.eval n = f.coeff 1 * n + f.coeff 0 := by
  conv_lhs => rw [lin f hf]
  simp

lemma lc_pos (f : ℤ[X]) (hf : f.degree = 1) (hl : 0 < f.leadingCoeff) : 0 < f.coeff 1 := by
  have : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hf
  rwa [Polynomial.leadingCoeff, this] at hl

lemma cop (f : ℤ[X]) (hf : f.degree = 1) (hi : Irreducible f) :
    Nat.Coprime (f.coeff 1).natAbs (f.coeff 0).natAbs := by
  have hnd : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hf
  have hp := hi.isPrimitive (by omega)
  have hdvd : C ((Nat.gcd (f.coeff 1).natAbs (f.coeff 0).natAbs : ℕ) : ℤ) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rcases i with _ | _ | i
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · have h0 : f.coeff (i + 1 + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]
      exact dvd_zero _
  have hu := hp _ hdvd
  rw [Int.isUnit_iff] at hu
  unfold Nat.Coprime
  omega

end DicksonW

open Polynomial in
theorem OMA.solution : OMA.R_Dickson_dickson_conjecture_R1_H2_R1.H1 := by
  intro h fs hfs hsch hcard
  classical
  have hpos : ∀ f ∈ fs, 0 < f.coeff 1 := fun f hf =>
    DicksonW.lc_pos f (hfs f hf).1 (hfs f hf).2.2.2
  have hval : ∀ f ∈ fs, ((f.coeff 1).natAbs : ℤ) = f.coeff 1 := fun f hf =>
    Int.natAbs_of_nonneg (hpos f hf).le
  have h1 : ∀ ab ∈ (fs.image (fun f : ℤ[X] => ((f.coeff 1).natAbs, f.coeff 0)) : Finset (ℕ × ℤ)),
      0 < ab.1 ∧ Nat.Coprime ab.1 ab.2.natAbs := by
    intro ab hab
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hab
    exact ⟨Int.natAbs_pos.mpr (hpos f hf).ne', DicksonW.cop f (hfs f hf).1 (hfs f hf).2.2.1⟩
  have h2 : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧
      ∀ ab ∈ (fs.image (fun f : ℤ[X] => ((f.coeff 1).natAbs, f.coeff 0)) : Finset (ℕ × ℤ)),
        ¬ (p : ℤ) ∣ (ab.1 : ℤ) * (r : ℤ) + ab.2 := by
    intro p hp
    obtain ⟨n, hn⟩ := hsch p hp
    refine ⟨n % p, Nat.mod_lt _ hp.pos, ?_⟩
    intro ab hab hd
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hab
    apply hn f hf
    rw [DicksonW.eval_lin f (hfs f hf).1]
    simp only at hd
    rw [hval f hf] at hd
    have e : (n : ℤ) = ((n % p : ℕ) : ℤ) + p * ((n / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div n p).symm
    rw [e]
    have : f.coeff 1 * (((n % p : ℕ) : ℤ) + p * ((n / p : ℕ) : ℤ)) + f.coeff 0 =
        (f.coeff 1 * ((n % p : ℕ) : ℤ) + f.coeff 0) + p * (f.coeff 1 * ((n / p : ℕ) : ℤ)) := by
      ring
    rw [this]
    exact dvd_add hd (dvd_mul_right _ _)
  have h3 : 2 ≤ ((fs.image (fun f : ℤ[X] => ((f.coeff 1).natAbs, f.coeff 0)) : Finset (ℕ × ℤ))).card := by
    rw [Finset.card_image_of_injOn]
    · exact hcard
    intro f hf g hg hfg
    have hf' := Finset.mem_coe.mp hf
    have hg' := Finset.mem_coe.mp hg
    simp only [Prod.mk.injEq] at hfg
    have e1 : f.coeff 1 = g.coeff 1 := by rw [← hval f hf', ← hval g hg', hfg.1]
    rw [DicksonW.lin f (hfs f hf').1, DicksonW.lin g (hfs g hg').1, e1, hfg.2]
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hall⟩ := h _ h1 h2 h3 (N + 1)
  refine ⟨n, ?_, by omega⟩
  show ∀ f ∈ fs, _
  intro f hf
  obtain ⟨q, hq, hqe⟩ := hall _ (Finset.mem_image_of_mem _ hf)
  simp only at hqe
  rw [DicksonW.eval_lin f (hfs f hf).1, ← hval f hf, hqe]
  simpa using hq
