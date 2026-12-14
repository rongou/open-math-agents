import OMAStatements.S_mo_423223

/-!
Reduction of mo-423223 (Krenn: C(n) = 2 for even n = 2m ≥ 6).
Credit: @bigdegenenergy

H1 (provable now): the lower bound. For every m ≥ 3 there is a two-colour
monochrome-edge-only monochromatic graph on 2m vertices. Take colour 0 on the matching
{2j, 2j+1} and colour 1 on the complementary matching {2j+1, 2j+2 mod 2m}, all weights 1.
Together they form a Hamiltonian cycle, and an even cycle has exactly two perfect matchings.
For a colouring x, a matching contributes only when all its edges agree with x. So the
all-0 colouring has weight 1, the all-1 colouring has weight 1, and every other colouring
has weight 0.
H2 (open remainder, the known C(6) = 2 upper bound): no such graph on 6 vertices has more than 2 colours.
H3 (open remainder): for every m ≥ 4 (n ≥ 8), no such graph has more than 2 colours.
Combination: IsGreatest = membership (H1) plus upper bound (H2 if m = 3, H3 if m ≥ 4).
-/

namespace OMA.R_mo_423223_R1

def H1 : Prop := ∀ m : ℕ, 3 ≤ m → 2 ∈ OMA.S_mo_423223.colourCounts m

def H2 : Prop := ∀ c : ℕ, c ∈ OMA.S_mo_423223.colourCounts 3 → c ≤ 2

def H3 : Prop := ∀ m : ℕ, 4 ≤ m → ∀ c : ℕ, c ∈ OMA.S_mo_423223.colourCounts m → c ≤ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_423223.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  intro m hm
  refine ⟨h1 m hm, ?_⟩
  intro c hc
  rcases Nat.lt_or_ge m 4 with h | h
  · have hm3 : m = 3 := by omega
    subst hm3
    exact h2 c hc
  · exact h3 m h c hc

end OMA.R_mo_423223_R1
