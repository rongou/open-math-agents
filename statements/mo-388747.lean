import Mathlib

namespace OMA.S_mo_388747

-- k-th Betti number of a chain complex of finite-dimensional K-vector spaces
-- with differentials d_k : V_{k+1} -> V_k.
noncomputable def bettiNum (K : Type) [Field K]
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    (d : (k : ℕ) → V (k + 1) →ₗ[K] V k) : ℕ → ℕ
  | 0 => Module.finrank K (V 0 ⧸ LinearMap.range (d 0))
  | k + 1 =>
      Module.finrank K
        (LinearMap.ker (d k) ⧸
          (LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype)

-- Rank of an integer matrix after base change to a field F.
noncomputable def matRankOver (F : Type) [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Module.finrank F (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F))))

-- Betti numbers of an integral chain complex of free Z-modules of ranks c_k
-- with boundary matrices d_k : Z^{c_{k+1}} -> Z^{c_k}, tensored with a field F.
noncomputable def bettiOver (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ) (k : ℕ) : ℕ :=
  bettiNum F (fun n => Fin (c n) → F)
    (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → F))) k

-- p-torsion rank created in degree k by the boundary matrix d_k : Z^{c_{k+1}} -> Z^{c_k}.
noncomputable def torsRank (p : ℕ) [Fact p.Prime] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ) (k : ℕ) : ℕ :=
  matRankOver ℚ (d k) - matRankOver (ZMod p) (d k)

-- Minimal Morse chain complex of the Klein bottle: c = (1, 2, 1, 0, ...), d_1 = (2, 0)^T.
def kleinRanks : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

def kleinDiff : (k : ℕ) → Matrix (Fin (kleinRanks k)) (Fin (kleinRanks (k + 1))) ℤ
  | 1 => Matrix.of fun i _ => if i.val = 0 then 2 else 0
  | _ => 0

-- Minimal Morse chain complex of the lens space L(5, 3): c = (1, 1, 1, 1, 0, ...), d_1 = (5).
def lens5Ranks : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 0

def lens5Diff : (k : ℕ) → Matrix (Fin (lens5Ranks k)) (Fin (lens5Ranks (k + 1))) ℤ
  | 1 => Matrix.of fun _ _ => 5
  | _ => 0

-- Mixed (2, 3)-torsion integral chain complex: c = (0, 1, 2, 1, 0, ...),
-- d_1 = [2, 0] : Z^2 -> Z^1, d_2 = [0, 3]^T : Z^1 -> Z^2, with H_1 = Z/2Z and H_2 = Z/3Z.
def mixedRanks : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ => 0

def mixedDiff : (k : ℕ) → Matrix (Fin (mixedRanks k)) (Fin (mixedRanks (k + 1))) ℤ
  | 1 => Matrix.of fun _ j => if j.val = 0 then 2 else 0
  | 2 => Matrix.of fun i _ => if i.val = 1 then 3 else 0
  | _ => 0

-- Main theorem characterizing ring dependence of weak and strong Morse inequalities:
-- (1) General weak and strong Morse inequalities over any field K, plus Euler
--     characteristic invariance for bounded complexes.
-- (2) Universal dominance of ZMod p over Q (torsion-free Z-rank) for every prime p
--     and every integral chain complex: both weak and strong Morse bounds over ZMod p
--     are always at least as strong as over Q.
-- (3) Concrete manifold benchmarks: Klein bottle (ZMod 2 strictly beats Q and ZMod 5)
--     and lens space L(5, 3) (ZMod 5 strictly beats Q and ZMod 2), establishing
--     incomparability of distinct prime fields.
-- (4) Pitcher's integral torsion-rank Morse inequality for any pair of primes (p, q),
--     plus the mixed (2, 3)-torsion complex showing that integral torsion-rank bounds
--     strictly beat every single prime field ZMod p simultaneously.
theorem main :
    (∀ (K : Type) [Field K] (V : ℕ → Type)
      [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
      (d : (k : ℕ) → V (k + 1) →ₗ[K] V k),
      (∀ k, (d k).comp (d (k + 1)) = 0) →
      (∀ k, bettiNum K V d k ≤ Module.finrank K (V k)) ∧
      (∀ m,
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (Module.finrank K (V k) : ℤ)) -
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiNum K V d k : ℤ)) =
          (Module.finrank K (LinearMap.range (d m)) : ℤ)) ∧
      (∀ N, d N = 0 →
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (V k) : ℤ) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (bettiNum K V d k : ℤ))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (c : ℕ → ℕ)
      (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ),
      (∀ k, d k * d (k + 1) = 0) →
      (∀ k, matRankOver (ZMod p) (d k) ≤ matRankOver ℚ (d k)) ∧
      (∀ k, bettiOver ℚ c d k ≤ bettiOver (ZMod p) c d k ∧
            bettiOver (ZMod p) c d k ≤ c k) ∧
      (∀ m,
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver ℚ c d k : ℤ)) ≤
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver (ZMod p) c d k : ℤ)) ∧
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver (ZMod p) c d k : ℤ)) ≤
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ)))) ∧
    ((∀ k, kleinDiff k * kleinDiff (k + 1) = 0) ∧
      bettiOver ℚ kleinRanks kleinDiff 1 = 1 ∧
      bettiOver (ZMod 2) kleinRanks kleinDiff 1 = 2 ∧
      (∀ [Fact (Nat.Prime 5)], bettiOver (ZMod 5) kleinRanks kleinDiff 1 = 1) ∧
      (∀ k, lens5Diff k * lens5Diff (k + 1) = 0) ∧
      bettiOver ℚ lens5Ranks lens5Diff 1 = 0 ∧
      bettiOver (ZMod 2) lens5Ranks lens5Diff 1 = 0 ∧
      (∀ [Fact (Nat.Prime 5)], bettiOver (ZMod 5) lens5Ranks lens5Diff 1 = 1)) ∧
    ((∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (c : ℕ → ℕ)
        (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ),
        (∀ k, d k * d (k + 1) = 0) →
        ∀ k, bettiOver ℚ c d (k + 1) + torsRank p c d k + torsRank q c d (k + 1) ≤
          c (k + 1)) ∧
      (∀ k, mixedDiff k * mixedDiff (k + 1) = 0) ∧
      (∀ (p : ℕ) [Fact p.Prime], bettiOver (ZMod p) mixedRanks mixedDiff 2 ≤ 1) ∧
      bettiOver ℚ mixedRanks mixedDiff 2 +
        torsRank 2 mixedRanks mixedDiff 1 +
        torsRank 3 mixedRanks mixedDiff 2 = 2) := by
  sorry

end OMA.S_mo_388747
