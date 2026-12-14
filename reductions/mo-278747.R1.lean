import OMAStatements.S_mo_278747

/-!
# Parity Reduction for Computability of Represented Integers (MathOverflow 278747)

Credit: @bigdegenenergy

We split the computability of `OMA.S_mo_278747.HasRepresentation` by parity:
* `H1`: No odd positive integer has a representation `a/(b+c) + b/(a+c) + c/(a+b) = n`
  in positive integers `a, b, c` (the theorem of Bremner and MacLeod, 2014).
* `H2`: Membership in the represented positive integers restricted to even arguments `2 * k`
  is computable (the complementary open problem on positive even integers).

Given `H1` and `H2`, membership in `HasRepresentation` many-one reduces via the primitive
recursive map `n ↦ if n % 2 = 0 then n / 2 else 0` to `k ↦ HasRepresentation (2 * k)`,
since `HasRepresentation 0` is false (`¬ (0 < 0)`) and `HasRepresentation n` is false for all
odd `n` by `H1`.
-/

namespace OMA.R_mo_278747_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → ¬ OMA.S_mo_278747.HasRepresentation n

def H2 : Prop :=
  ComputablePred (fun k : ℕ => OMA.S_mo_278747.HasRepresentation (2 * k))

lemma primrec_half_even :
    Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 0) := by
  have hmod : Primrec (fun n : ℕ => n % 2) :=
    Primrec.nat_mod.comp Primrec.id (Primrec.const 2)
  have heq : PrimrecPred (fun n : ℕ => n % 2 = 0) :=
    Primrec.eq.comp hmod (Primrec.const 0)
  have hdiv : Primrec (fun n : ℕ => n / 2) :=
    Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  exact Primrec.ite heq hdiv (Primrec.const 0)

lemma hasRepresentation_iff_reduced (h1 : H1) (n : ℕ) :
    OMA.S_mo_278747.HasRepresentation (2 * (if n % 2 = 0 then n / 2 else 0)) ↔
      OMA.S_mo_278747.HasRepresentation n := by
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    have hmul : 2 * (n / 2) = n := by omega
    rw [hmul]
  · simp only [hn, ↓reduceIte, mul_zero]
    have hodd : Odd n := ⟨n / 2, by omega⟩
    have hnot0 : ¬ OMA.S_mo_278747.HasRepresentation 0 := fun h0 => Nat.lt_irrefl 0 h0.1
    exact ⟨fun h0 => absurd h0 hnot0, fun hrep => absurd hrep (h1 n hodd)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_278747.main := by
  intro h1 h2
  have hred :
      (fun n : ℕ => OMA.S_mo_278747.HasRepresentation (2 * (if n % 2 = 0 then n / 2 else 0))) ≤₀
        (fun k : ℕ => OMA.S_mo_278747.HasRepresentation (2 * k)) :=
    ManyOneReducible.mk
      (fun k : ℕ => OMA.S_mo_278747.HasRepresentation (2 * k))
      primrec_half_even.to_comp
  have hcomp :
      ComputablePred
        (fun n : ℕ => OMA.S_mo_278747.HasRepresentation (2 * (if n % 2 = 0 then n / 2 else 0))) :=
    ComputablePred.computable_of_manyOneReducible hred h2
  exact ComputablePred.of_eq hcomp (hasRepresentation_iff_reduced h1)

end OMA.R_mo_278747_R1
