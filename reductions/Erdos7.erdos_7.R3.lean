import FormalConjectures.ErdosProblems.«7»

-- Reduction Erdos7.erdos_7.R3 of Erdős Problem 7
-- Credit: @markbentzjr
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Harrington--Sun--Wong's repeated-prime route

Harrington, Sun and Wong, *Covering systems with odd moduli* (arXiv:2104.00602),
Theorem 3.2, prove that an odd distinct covering exists if, for some odd prime `p`,
there is a covering whose moduli are odd, square-free, distinct and greater than `1`,
except that `p` occurs exactly twice.

This reduction separates that published transformation from the finite construction problem:

* `H1` is the finite repeated-prime witness (`τ_p ≤ 2` in the paper's notation).
* `H2` is the normalization input to Theorem 3.2: Hammer--Harrington--Marotta's residue-swapping
  lemma puts the two classes modulo `p` at `0` and `1` without changing the moduli.
* `H3` is the first part of Theorem 3.2: deleting the factor `p` from the lifted classes gives,
  for every nontrivial residue `ξ mod p`, a covering family `C_ξ`.
* `H4` is the constructive power-branch transformation in the second part of Theorem 3.2.

The finite witness sought by `H1` is the genuinely new mathematical object.  The other three
steps are formalizations of short published arguments.
-/

namespace OMA.R_Erdos7_erdos_7_R3

/-- A finite repeated-prime witness exists.  In the paper's notation this is `τ_p ≤ 2`
for some odd prime `p`.  The two occurrences of `p` must be genuinely different congruence
classes: writing the same class with congruent residues does not count as using `p` twice. -/
def H1 : Prop :=
  let IsDoubleCover : ℕ → Finset (ℕ × ℤ) → Prop := fun p F =>
    p.Prime ∧ 3 ≤ p ∧
      (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
      (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
      ((F.filter fun c => c.1 = p).card = 2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)
  ∃ p : ℕ, ∃ F : Finset (ℕ × ℤ), IsDoubleCover p F

/-- The residue-swapping normalization of Hammer--Harrington--Marotta, as used at the
start of Harrington--Sun--Wong's Theorem 3.2: the two classes modulo `p` become `0` and `1`,
while every modulus is unchanged. -/
def H2 : Prop :=
  let IsDoubleCover : ℕ → Finset (ℕ × ℤ) → Prop := fun p F =>
    p.Prime ∧ 3 ≤ p ∧
      (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
      (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
      ((F.filter fun c => c.1 = p).card = 2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)
  ∀ p : ℕ, ∀ F : Finset (ℕ × ℤ), IsDoubleCover p F →
    ∃ F' : Finset (ℕ × ℤ), IsDoubleCover p F' ∧
      (p, (0 : ℤ)) ∈ F' ∧ (p, (1 : ℤ)) ∈ F'

/-- The CRT extraction of the fiber coverings `C_ξ` from the normalized double cover.

The existential output consists of the base family `B` whose moduli are prime to `p` and,
for every residue `ξ`, the family `L ξ` obtained by deleting the factor `p` from the lifted
classes congruent to `ξ` modulo `p`.  Only `2 ≤ ξ` matters; the families at `0` and `1`
may be empty.  The final clauses record the distinctness needed after the power-branch construction: base moduli are distinct, and lifted coprime cores are distinct across all residues.  A base core may equal a lifted core, since the latter is multiplied by a positive power of `p` in the final system. -/
def H3 : Prop :=
  let IsDoubleCover : ℕ → Finset (ℕ × ℤ) → Prop := fun p F =>
    p.Prime ∧ 3 ≤ p ∧
      (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
      (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
      ((F.filter fun c => c.1 = p).card = 2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)
  let IsNormalizedDoubleCover : ℕ → Finset (ℕ × ℤ) → Prop := fun p F =>
    IsDoubleCover p F ∧ (p, (0 : ℤ)) ∈ F ∧ (p, (1 : ℤ)) ∈ F
  let FiberData : ℕ → Prop := fun p =>
    ∃ B : Finset (ℕ × ℤ), ∃ L : Fin p → Finset (ℕ × ℤ),
      p.Prime ∧ 3 ≤ p ∧
        (∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
          (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨
            ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2) ∧
        (∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d) ∧
        (∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d)
  ∀ p : ℕ, ∀ F : Finset (ℕ × ℤ), IsNormalizedDoubleCover p F → FiberData p

/-- The constructive power-branch transformation.  From the fiber coverings it builds one
covering whose positive moduli are odd, distinct, and greater than one. -/
def H4 : Prop :=
  let FiberData : ℕ → Prop := fun p =>
    ∃ B : Finset (ℕ × ℤ), ∃ L : Fin p → Finset (ℕ × ℤ),
      p.Prime ∧ 3 ≤ p ∧
        (∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
          (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨
            ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2) ∧
        (∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d) ∧
        (∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d)
  ∀ p : ℕ, FiberData p →
    ∃ S : Finset ℕ, ∃ a : ℕ → ℤ,
      (∀ d ∈ S, 1 < d ∧ Odd d) ∧
        ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - a d

lemma integer_cover (S : Finset ℕ) (r : ℕ → ℤ)
    (valid : ∀ d ∈ S, 1 < d ∧ Odd d)
    (cover : ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - r d) :
    ∃ C : StrictCoveringSystem ℤ, ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  classical
  let I : S → Ideal ℤ := fun i => Ideal.span {(i.val : ℤ)}
  have gen (i : S) : (i.val : ℤ) ∈ I i := Ideal.subset_span (Set.mem_singleton _)
  have proper (i : S) : I i ≠ ⊤ := by
    intro heq
    have hmem : (1 : ℤ) ∈ I i := by rw [heq]; trivial
    have hInt : (i.val : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hmem
    have hNat : i.val ∣ 1 := by exact_mod_cast hInt
    exact (ne_of_gt (valid i i.property).1) (Nat.dvd_one.mp hNat)
  refine ⟨{
    ι := S
    residue := fun i => r i
    moduli := I
    unionCovers := ?_
    ne_bot := ?_
    ne_top := proper
    injective_moduli := ?_
  }, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨d, hd, hdiv⟩ := cover z
    refine Set.mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩
    refine ⟨r d, rfl, z - r d, Ideal.mem_span_singleton.mpr hdiv, ?_⟩
    change r d + (z - r d) = z
    omega
  · intro i heq
    have hmem := gen i
    rw [heq] at hmem
    have hz : (i.val : ℤ) = 0 := hmem
    have hn : i.val = 0 := by exact_mod_cast hz
    have := (valid i i.property).1
    omega
  · intro i j heq
    apply Subtype.ext
    have hi : (i.val : ℤ) ∈ I j := heq ▸ gen i
    have hj : (j.val : ℤ) ∈ I i := heq.symm ▸ gen j
    have hij : (i.val : ℤ) ∣ (j.val : ℤ) := Ideal.mem_span_singleton.mp hj
    have hji : (j.val : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp hi
    exact Nat.dvd_antisymm (by exact_mod_cast hij) (by exact_mod_cast hji)
  · intro i
    refine ⟨?_, proper i⟩
    intro hle
    have hInt : (2 : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp (hle (gen i))
    have hNat : 2 ∣ i.val := by exact_mod_cast hInt
    obtain ⟨k, hk⟩ := (valid i i.property).2
    obtain ⟨l, hl⟩ := hNat
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos7.erdos_7 := by
  intro h1 h2 h3 h4
  obtain ⟨p, F, hF⟩ := h1
  obtain ⟨F', hF'⟩ := h2 p F hF
  obtain ⟨S, a, hvalid, hcover⟩ := h4 p (h3 p F' hF')
  exact integer_cover S a hvalid hcover

end OMA.R_Erdos7_erdos_7_R3
