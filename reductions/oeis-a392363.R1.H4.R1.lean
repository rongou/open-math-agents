import OMAReductions.R_oeis_a392363_R1

/-!
# Finite rooted certificates for the exceptional polyiamond sizes

For n = 9, 11, 12, 13, 14 the OEIS A392363 table reports the sizes
19, 27, 32, 37, 42. These numbers are not used as assumptions. To certify
the required window, it suffices to test connected hosts at two specific
sizes per n. H1 places each connected pattern or host in a proven finite
coordinate box, and H2 lets a smaller host grow to the tested size. The
placement relation is the original triangular-lattice graph isomorphism.
-/
namespace OMA.R_oeis_a392363_R1_H4_R1
open OMA.S_oeis_a392363
open scoped Classical

/-- Root a connected k-cell shape inside the box of coordinate radius k-1. -/
def H1 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPoly P → ∃ f : G ≃g G,
    let k := P.card
    let Q := P.map f.toEquiv.toEmbedding
    IsPoly Q ∧ (0, 0) ∈ Q ∧ Q ⊆ Finset.Icc (1 - (k : ℤ), 1 - (k : ℤ)) ((k : ℤ) - 1, (k : ℤ) - 1)

/-- A connected host can grow to any prescribed larger size. -/
def H2 : Prop :=
  ∀ S : Finset (ℤ × ℤ), IsPoly S → ∀ k : ℕ, S.card ≤ k →
    ∃ T : Finset (ℤ × ℤ), S ⊆ T ∧ IsPoly T ∧ T.card = k

/-- One rooted host at size t-1 covers every rooted pattern in the finite catalogue. -/
def H3 : Prop :=
  let box (k : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 - (k : ℤ), 1 - (k : ℤ)) ((k : ℤ) - 1, (k : ℤ) - 1)
  ∀ n : ℕ, (n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) →
    let t := (n^2+2*n+4)/5
    ∃ S ∈ (box (t-1)).powersetCard (t-1), IsPoly S ∧ (0,0) ∈ S ∧
      ∀ P ∈ (box n).powersetCard n, IsPoly P → (0,0) ∈ P →
        ∃ f : G ≃g G, ∀ x ∈ P, f x ∈ S

/-- Every rooted host at the single size t-4 misses a rooted n-cell pattern. -/
def H4 : Prop :=
  let box (k : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 - (k : ℤ), 1 - (k : ℤ)) ((k : ℤ) - 1, (k : ℤ) - 1)
  ∀ n : ℕ, (n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) →
    let t := (n^2+2*n+4)/5
    ∀ S ∈ (box (t-4)).powersetCard (t-4), IsPoly S → (0,0) ∈ S →
      ∃ P ∈ (box n).powersetCard n, IsPoly P ∧ (0,0) ∈ P ∧
        ¬ ∃ f : G ≃g G, ∀ x ∈ P, f x ∈ S

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a392363_R1.H4 := by
  classical
  intro root grow upper lower n _ _ hn
  let t := (n^2+2*n+4)/5
  have ht : 4 ≤ t := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  let good : Set ℕ := {k | ∃ S : Finset (ℤ × ℤ), S.card = k ∧ IsPoly S ∧
    ∀ P : Finset (ℤ × ℤ), P.card = n → IsPoly P → ∃ f : G ≃g G, ∀ x ∈ P, f x ∈ S}
  change t ≤ sInf good + 3 ∧ sInf good + 1 ≤ t
  obtain ⟨U,hU,pU,_,covers⟩ := upper n hn
  have hgood : t-1 ∈ good := by
    refine ⟨U,(Finset.mem_powersetCard.mp hU).2,pU,?_⟩
    intro P hP poly
    obtain ⟨f,pQ,zQ,bQ⟩ := root P poly
    obtain ⟨g,hg⟩ := covers (P.map f.toEquiv.toEmbedding)
      (Finset.mem_powersetCard.mpr ⟨by simpa only [hP] using bQ,by simpa using hP⟩) pQ zQ
    exact ⟨f.trans g,fun x hx => hg _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)⟩
  have hmin := Nat.sInf_mem (show good.Nonempty from ⟨_,hgood⟩)
  obtain ⟨M,hM,pM,cm⟩ := hmin
  refine ⟨?_, by have := Nat.sInf_le hgood; omega⟩
  by_contra! bad
  have small : M.card ≤ t-4 := by omega
  obtain ⟨T,sub,pT,hT⟩ := grow M pM _ small
  obtain ⟨g,pZ,zZ,bZ⟩ := root T pT
  obtain ⟨P,hP,poly,_,miss⟩ := lower n hn (T.map g.toEquiv.toEmbedding)
    (Finset.mem_powersetCard.mpr ⟨by simpa only [hT] using bZ,by simpa using hT⟩) pZ zZ
  obtain ⟨f,hf⟩ := cm P (Finset.mem_powersetCard.mp hP).2 poly
  exact miss ⟨f.trans g,fun x hx => Finset.mem_map.mpr ⟨f x,sub (hf x hx),rfl⟩⟩

end OMA.R_oeis_a392363_R1_H4_R1
