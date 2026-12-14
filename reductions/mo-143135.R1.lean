import OMAStatements.S_mo_143135

/-!
# Star-shaped Følner sequences: reduction R1 for mo-143135

Credit: @bigdegenenergy

Write `B r = {g | dist 1 g ≤ r}` for the word-metric ball in the Cayley graph of `S`.
We split on the *slow growth* condition

  `SG : ∀ ε > 0, ∀ N, ∃ n ≥ N, |B (n+1)| ≤ (1 + ε) |B n|`,

i.e. `liminf |B (n+1)| / |B n| = 1`. Every group of sub-exponential growth satisfies it
(otherwise `|B n|` would eventually grow like `(1+ε)^n`), and so does every finite group.

* H1 (provable now, the classical case): if `SG` holds then balls work. The ball `B r` is
  star-shaped around `1`. If `y ∈ B r`, a geodesic from `y` to `1` only passes through
  vertices `v` with `dist v 1 ≤ dist y 1 ≤ r`. The inner vertex boundary of `B (r+1)` lies in
  the sphere `B (r+1) \ B r`, so `|∂B (r+1)| / |B (r+1)| ≤ (|B (r+1)| - |B r|) / |B (r+1)| ≤ ε`
  along the radii given by `SG`. Taking `ε = 1/(k+1)` gives a Følner sequence of balls
  with star center `1`. This needs no Følner hypothesis.
* H2 (open remainder): an amenable group (one with a Følner sequence) that does *not* satisfy
  `SG`, so it has exponential growth (e.g. lamplighter or solvable Baumslag–Solitar groups),
  still has a star-shaped Følner sequence.

Combination: by excluded middle on `SG` for the given `G` and `S`.
-/

namespace OMA.R_mo_143135_R1

/-- Slow ball growth (liminf of `|B (n+1)| / |B n|` is `1`) implies a star-shaped Følner
sequence (balls centred at `1`). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n + 1}.ncard : ℕ) : ℝ) ≤
        (1 + ε) * (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n}.ncard : ℕ) : ℝ)) →
    ∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F ∧
      ∀ n, ∃ x, OMA.S_mo_143135.IsStarCenter S (F n) x

/-- Open remainder: amenable groups whose balls do not grow slowly (exponential growth). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    (∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F) →
    ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n + 1}.ncard : ℕ) : ℝ) ≤
        (1 + ε) * (({g : G | (OMA.S_mo_143135.cayley S).dist 1 g ≤ n}.ncard : ℕ) : ℝ)) →
    ∃ F : ℕ → Finset G, OMA.S_mo_143135.IsFolnerSeq S F ∧
      ∀ n, ∃ x, OMA.S_mo_143135.IsStarCenter S (F n) x

theorem main : H1 → H2 → type_of% @OMA.S_mo_143135.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  intro G _ S hS hF
  exact (Classical.em _).elim (h1 G S hS) (h2 G S hS hF)

end OMA.R_mo_143135_R1
