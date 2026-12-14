import Mathlib.Tactic.Ring

-- Formalization of mo-260631: Ampleness after repeated blow-ups
-- Formalizes the exact intersection-theoretic ampleness criterion for repeated blow-ups
-- X_2 -> X_1 -> X (and general k-step blow-up towers X_k -> ... -> X_1 -> X):
-- 1. Exact intersection numbers of D(n, a, b) = n pi* H - a E_1' - b E_2 with the three
--    canonical fiber curves f_1 (general fiber of pi_1), f_2 (fiber of pi_2), and l'
--    (proper transform of the special fiber over p in c_1 cap c_2 with multiplicity m >= 1):
--    positivity on {f_1, f_2, l'} holds iff b > 0 and a > m * b; in particular
--    D(n, 1, 1) . l' = 1 - m <= 0 for all n, and a <= m * b prevents ampleness for every n.
-- 2. Exact Hartshorne II.7.10(b) inductive decomposition on X_2:
--    D(n, a, b) = b * H_2 + (a - n_2 * b) * pi_2* H_1 + (n - n_1 * a) * pi* H,
--    proving strict positivity on every curve C where H_2 . C > 0 and pi_2* H_1 . C, pi* H . C >= 0
--    for all b > 0, a >= n_2 * b, n >= n_1 * a, with exact threshold H_2 . l' > 0 <-> m < n_2.
-- 3. General k-step iterated blow-up tower X_k -> ... -> X_1 -> X with step thresholds
--    n_1, ..., n_k >= 1: exact telescoping decomposition in the nef/ample basis {pi* H, H_1', ..., H_k},
--    exact tail-product formula for the coefficients of H_k, and strict positivity on all curves
--    under the geometric cone inequalities a_k > 0, a_r >= n_{r+1} a_{r+1}, n >= n_1 a_1.

namespace OMA.S_mo_260631

/-- Intersection pairing (n pi* H - a E_1' - b E_2) . C on X_2,
    where C has intersection numbers (h, e1, e2) = (pi* H . C, E_1' . C, E_2 . C). -/
def pair3 (n a b h e1 e2 : ℤ) : ℤ :=
  n * h - a * e1 - b * e2

/-- General fiber f_1 of pi_1 (over q in c_1 \ c_2): (pi* H . f_1, E_1' . f_1, E_2 . f_1) = (0, -1, 0). -/
def curveF1 : ℤ × ℤ × ℤ :=
  (0, -1, 0)

/-- Fiber f_2 of pi_2 (over c_2'): (pi* H . f_2, E_1' . f_2, E_2 . f_2) = (0, 0, -1). -/
def curveF2 : ℤ × ℤ × ℤ :=
  (0, 0, -1)

/-- Proper transform l' of the special fiber l = pi_1^(-1)(p) meeting c_2' with multiplicity m:
    (pi* H . l', E_1' . l', E_2 . l') = (0, -1, m). -/
def curveLPrime (m : ℤ) : ℤ × ℤ × ℤ :=
  (0, -1, m)

/-- Tail product ∏_{j = r}^{k - 1} steps(j) for a k-step blow-up tower (1 if r ≥ k). -/
def tailProd (steps : ℕ → ℤ) (r : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => if r ≤ k then tailProd steps r k * steps k else 1

/-- Inductively defined ample divisor pairing H_r . C on the k-step blow-up tower:
    H_0 . C = h, H_{r+1} . C = steps(r) * (H_r . C) - e(r). -/
def towerH (steps e : ℕ → ℤ) (h : ℤ) : ℕ → ℤ
  | 0 => h
  | r + 1 => steps r * towerH steps e h r - e r

/-- Sum ∑_{r = 0}^{k - 1} a(r) * e(r) of exceptional-divisor intersections on a k-step tower. -/
def sumProd (a e : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sumProd a e k + a k * e k

/-- Pairing of D = n pi* H - ∑_{r=0}^{k-1} a(r) E_r' with a curve C having
    (pi* H . C = h, E_r' . C = e(r)). -/
def towerPair (n : ℤ) (a e : ℕ → ℤ) (h : ℤ) (k : ℕ) : ℤ :=
  n * h - sumProd a e k

/-- Telescoping nef/ample-basis expansion of D on a k-step tower:
    (n - steps(0) a(0)) H_0 + ∑_{r=0}^{k-2} (a(r) - steps(r+1) a(r+1)) H_{r+1} + a(k-1) H_k. -/
def towerBasisSum (steps a e : ℕ → ℤ) (h : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => a 0 * towerH steps e h 1
  | k + 2 =>
      towerBasisSum steps a e h (k + 1) - a k * towerH steps e h (k + 1) +
        (a k - steps (k + 1) * a (k + 1)) * towerH steps e h (k + 1) +
        a (k + 1) * towerH steps e h (k + 2)

/-- Main theorem for mo-260631 (Ampleness after repeated blow-ups):
    1. Exact necessary ampleness criterion on X_2 via {f_1, f_2, l'}:
       - pair3 n a b on f_1, f_2, l'(m) equals a, b, and a - m * b respectively;
       - strict positivity on all three curves holds iff 0 < b and m * b < a (for m ≥ 1);
       - in particular D(n, 1, 1) . l'(m) = 1 - m ≤ 0 for all n when m ≥ 1, and whenever
         a ≤ m * b we have D(n, a, b) . l'(m) ≤ 0 for every n ∈ ℤ.
    2. Exact Hartshorne II.7.10(b) decomposition & sufficiency on X_2:
       - for all n, a, b, n1, n2 and any curve (h, e1, e2),
         pair3 n a b h e1 e2 = b * pair3 (n2 * n1) n2 1 h e1 e2 +
           (a - n2 * b) * pair3 n1 1 0 h e1 e2 + (n - n1 * a) * h;
       - on l'(m), pair3 (n2 * n1) n2 1 on l'(m) > 0 ↔ m < n2;
       - whenever H_2 . C > 0, pi_2* H_1 . C ≥ 0, pi* H . C ≥ 0, every (n, a, b) with
         0 < b, n2 * b ≤ a, n1 * a ≤ n satisfies pair3 n a b h e1 e2 > 0.
    3. General k-step iterated blow-up tower (k ≥ 1):
       - exact closed-form tail-product formula:
         towerH steps e h k = tailProd steps 0 k * h - sumProd (fun r => tailProd steps (r + 1) k) e k;
       - exact telescoping identity:
         towerPair n a e h k = (n - steps 0 * a 0) * h + towerBasisSum steps a e h k;
       - strict positivity on every curve C where towerH steps e h k > 0 and
         towerH steps e h r ≥ 0 for all r < k, whenever 0 < a (k - 1),
         steps (r + 1) * a (r + 1) ≤ a r (for r + 1 < k), and steps 0 * a 0 ≤ n. -/
theorem main :
    (∀ (n a b m : ℤ),
      pair3 n a b curveF1.1 curveF1.2.1 curveF1.2.2 = a ∧
      pair3 n a b curveF2.1 curveF2.2.1 curveF2.2.2 = b ∧
      pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 = a - m * b ∧
      (1 ≤ m →
        ((0 < pair3 n a b curveF1.1 curveF1.2.1 curveF1.2.2 ∧
          0 < pair3 n a b curveF2.1 curveF2.2.1 curveF2.2.2 ∧
          0 < pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2) ↔
          (0 < b ∧ m * b < a))) ∧
      (1 ≤ m → pair3 n 1 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 ≤ 0) ∧
      (a ≤ m * b → pair3 n a b (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 ≤ 0)) ∧
    (∀ (n a b n1 n2 m h e1 e2 : ℤ),
      pair3 n a b h e1 e2 =
        b * pair3 (n2 * n1) n2 1 h e1 e2 +
        (a - n2 * b) * pair3 n1 1 0 h e1 e2 +
        (n - n1 * a) * h ∧
      (0 < pair3 (n2 * n1) n2 1 (curveLPrime m).1 (curveLPrime m).2.1 (curveLPrime m).2.2 ↔
        m < n2) ∧
      (0 < pair3 (n2 * n1) n2 1 h e1 e2 →
        0 ≤ pair3 n1 1 0 h e1 e2 →
        0 ≤ h →
        0 < b → n2 * b ≤ a → n1 * a ≤ n →
        0 < pair3 n a b h e1 e2)) ∧
    (∀ (k : ℕ), 1 ≤ k →
      ∀ (steps a e : ℕ → ℤ) (n h : ℤ),
        towerH steps e h k =
          tailProd steps 0 k * h - sumProd (fun r => tailProd steps (r + 1) k) e k ∧
        towerPair n a e h k = (n - steps 0 * a 0) * h + towerBasisSum steps a e h k ∧
        (0 < towerH steps e h k →
          (∀ r, r < k → 0 ≤ towerH steps e h r) →
          0 < a (k - 1) →
          (∀ r, r + 1 < k → steps (r + 1) * a (r + 1) ≤ a r) →
          steps 0 * a 0 ≤ n →
          0 < towerPair n a e h k)) := by
  sorry

end OMA.S_mo_260631
