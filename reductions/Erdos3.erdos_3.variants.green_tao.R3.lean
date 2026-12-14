import FormalConjectures.ErdosProblems.«3»

/-!
# Erdős Problem 3 (Green–Tao form): an integer core for `r₄(N) ≪ N (log N)^(-c)`

The target asks for a real `c > 0` with a real power of the natural logarithm. `H2` is the integer
core with `c = 1/k`: natural `k ≥ 1`, `C`, `N₀` with `r₄(N)^k log₂ N ≤ C^k N^k` for `N ≥ N₀`,
where `log₂ = Nat.log 2`. `H1` is the bridge: for `N ≥ 3`, `log N < (log₂ N + 1) log 2 ≤ 2 log₂ N`,
so `(r₄(N) (log N)^(1/k))^k ≤ 2 (C N)^k ≤ (2 C N)^k`, i.e. `r₄(N) ≤ 2C N (log N)^(-1/k)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R3

open Asymptotics Filter

/-- Bridge: the integer `k`-th power bound gives the real `(log N)^(-1/k)` bound. -/
def H1 : Prop :=
  (∃ k C N₀ : ℕ, 0 < k ∧ ∀ N : ℕ, N₀ ≤ N → Erdos3.r 4 N ^ k * Nat.log 2 N ≤ C ^ k * N ^ k) →
    ∃ c > (0 : ℝ),
      (fun N ↦ (Erdos3.r 4 N : ℝ)) ≪ fun N : ℕ ↦ (N : ℝ) * Real.log N ^ (-c)

/-- Integer core: `r₄(N)^k log₂ N ≤ C^k N^k` for large `N`, for some `k ≥ 1`. -/
def H2 : Prop :=
  ∃ k C N₀ : ℕ, 0 < k ∧ ∀ N : ℕ, N₀ ≤ N → Erdos3.r 4 N ^ k * Nat.log 2 N ≤ C ^ k * N ^ k

theorem main : H1 → H2 → type_of% @Erdos3.erdos_3.variants.green_tao := fun h1 h2 => h1 h2

end OMA.R_Erdos3_erdos_3_variants_green_tao_R3
