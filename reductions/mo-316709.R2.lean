import OMAStatements.S_mo_316709

/-!
# Reduction R2 of mo-316709 (Sun's disjoint-coset conjecture)

Credit: @bigdegenenergy

We split the conjecture by the number `k` of cosets.
* `H1` is the classical case `k = 2` (Sun, Remark 1.5 of the 2006 paper), and it is provable now.
  Two disjoint left cosets `aA`, `bB` of finite-index subgroups have indices with gcd at least 2.
  Proof idea: if `gcd([G:A],[G:B]) = 1`, then `[G : A ⊓ B]` is divisible by both indices and is at most
  their product (`Subgroup.index_inf_le`). So `[A : A ⊓ B] = [G : B]`, and `A` acts transitively on
  `G ⧸ B`. Hence `G = A B`, and `a⁻¹ b = x y` with `x ∈ A`, `y ∈ B` gives `a x = b y⁻¹ ∈ aA ∩ bB`.
* `H2` is the complementary open remainder, `k ≥ 3`. For general groups only `k ≤ 5` is known.

Both hypotheses are stated for groups `G : Type`. This loses nothing. Every instance of the conjecture
factors through the finite group `G ⧸ N`, where `N` is the normal core of `⨅ i, H i`. That group can be
carried onto `Fin n`. The quotient map is surjective with kernel inside every `H i`, so it preserves the
indices (`Subgroup.index_comap_of_surjective`) and the disjointness of the cosets. `main` does this
transfer and then combines the two cases: either `k = 2` (use `H1` with `i = 0`, `j = 1`) or `2 < k`
(use `H2`).
-/

namespace OMA.R_mo_316709_R2

open scoped Pointwise

/-- The case `k = 2` (provable now). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (A B : Subgroup G) (a b : G), A.index ≠ 0 → B.index ≠ 0 →
    Disjoint (a • (A : Set G)) (b • (B : Set G)) → 2 ≤ Nat.gcd A.index B.index

/-- The open remainder `k ≥ 3`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ), 2 < k →
    ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
      (∀ i, (H i).index ≠ 0) →
      Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
      ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index

theorem main : H1 → H2 → type_of% @OMA.S_mo_316709.main := by
  intro h1 h2 G _ k hk H a hfin hdisj
  have hfi : ∀ i, (H i).FiniteIndex := fun i => ⟨hfin i⟩
  have : (⨅ i, H i).FiniteIndex := Subgroup.finiteIndex_iInf hfi
  obtain ⟨n, ⟨e0⟩⟩ : ∃ n, Nonempty (G ⧸ (⨅ i, H i).normalCore ≃ Fin n) :=
    Finite.exists_equiv_fin _
  let e : G ⧸ (⨅ i, H i).normalCore ≃ {m : ℕ // m < n} := e0.trans Fin.equivSubtype
  letI : Group {m : ℕ // m < n} := e.symm.group
  let ψ := e.symm.mulEquiv
  let φ : G →* {m : ℕ // m < n} := ψ.symm.toMonoidHom.comp (QuotientGroup.mk' _)
  have hφ : Function.Surjective φ :=
    ψ.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker : ∀ i, φ.ker ≤ H i := by
    intro i x hx
    rw [MonoidHom.mem_ker] at hx
    have hx' : (QuotientGroup.mk' (⨅ i, H i).normalCore x) = 1 := by
      have := congrArg ψ hx
      simpa [φ] using this
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx'
    exact (Subgroup.normalCore_le _).trans (iInf_le _ i) hx'
  have hcomap : ∀ i, ((H i).map φ).comap φ = H i := by
    intro i
    rw [Subgroup.comap_map_eq]
    exact sup_eq_left.mpr (hker i)
  have hidx : ∀ i, ((H i).map φ).index = (H i).index := by
    intro i
    rw [← Subgroup.index_comap_of_surjective _ hφ, hcomap]
  have hdisj' : Pairwise (fun i j => Disjoint (φ (a i) • ((H i).map φ : Set {m : ℕ // m < n}))
      (φ (a j) • ((H j).map φ : Set {m : ℕ // m < n}))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨g, rfl⟩ := hφ x
    have key : ∀ l, φ g ∈ φ (a l) • ((H l).map φ : Set {m : ℕ // m < n}) → g ∈ a l • (H l : Set G) := by
      intro l hl
      rw [mem_leftCoset_iff, SetLike.mem_coe] at hl ⊢
      rw [← hcomap l, Subgroup.mem_comap, map_mul, map_inv]
      exact hl
    exact Set.disjoint_left.mp (hdisj hij) (key i hxi) (key j hxj)
  rcases Nat.lt_or_ge 2 k with hk2 | hk2
  · obtain ⟨i, j, hij, hg⟩ := h2 {m : ℕ // m < n} k hk2 (fun i => (H i).map φ) (fun i => φ (a i))
      (fun i => by rw [hidx]; exact hfin i) hdisj'
    refine ⟨i, j, hij, ?_⟩
    rw [← hidx i, ← hidx j]
    exact hg
  · obtain rfl : k = 2 := by omega
    refine ⟨0, 1, by decide, ?_⟩
    have := h1 {m : ℕ // m < n} ((H 0).map φ) ((H 1).map φ) (φ (a 0)) (φ (a 1))
      (by rw [hidx]; exact hfin 0) (by rw [hidx]; exact hfin 1) (hdisj' (by decide))
    rw [hidx, hidx] at this
    exact this

end OMA.R_mo_316709_R2
