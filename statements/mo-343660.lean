import Mathlib

/-!
# Polynomial norms of the quantum disk weighted shift

Invincible asks for the norm of a polynomial in T and its Hilbert adjoint.
Here T sends the nth unit basis vector of complex square-summable sequences
to sqrt(1-q^(2(n+1))) times the next basis vector. We use the ordering
z^i conjugate(z)^j ↦ T^i (T*)^j. The classical norm M is the maximum
absolute value on the closed unit disk. For 0 < q < 1 the operator norm
is between M and M + (1-q²) times the sum of i*j*|c(i,j)|. Thus the
operator norms converge to M as q tends to one from below.

For fixed q the final clause also computes the norm from finite rectangular
matrices. On a d-entry input, up and back are the two explicit weighted
shifts and energy is a finite sum of squared moduli. Only d+max(i) output
coordinates are needed. The least common upper bound for their largest
singular values over all d is the full operator norm.

Question: https://mathoverflow.net/questions/343660/
@RGerhardt-Pressmind previously pointed out that the qualitative limit
follows from Neshveyev and Tuset, Lemma 5.1, https://arxiv.org/abs/1103.4346.
Lean formalization and quantitative argument by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_343660

section
open Filter Complex
open scoped Topology InnerProductSpace ENNReal
abbrev Hardy := lp (fun _ : ℕ => ℂ) 2


end

section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
def weight (r : ℝ) (n : ℕ) := Real.sqrt (1-r^(n+1))


end

section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap
abbrev e (n : ℕ) : Hardy := lp.single 2 n (1 : ℂ)


end

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
abbrev Support := Finset (ℕ × ℕ)
abbrev Coeff := ℕ × ℕ → ℂ

def symbol (s : Support) (c : Coeff) (z : ℂ) := ∑ p ∈ s, c p * (star z ^ p.2 * z ^ p.1)

def ordered (s : Support) (c : Coeff) (T : E →L[ℂ] E) :=
  ∑ p ∈ s, c p • (T^p.1 * (star T)^p.2)


end

section
open scoped InnerProductSpace
open ContinuousLinearMap
def cost (s : Support) (c : Coeff) : ℝ := ∑ p ∈ s, ‖c p‖ * (p.1:ℝ) * p.2


end

section
open Filter Set
open scoped Topology
def acts (q : ℝ) (A : Hardy →L[ℂ] Hardy) : Prop :=
  ∀ n : ℕ, A (e n) = (Real.sqrt (1-q^(2*(n+1))) : ℂ) • e (n+1)


end

section
open ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
def up (r : ℝ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => (weight r n : ℂ) * a n

def back (r : ℝ) (a : ℕ → ℂ) (n : ℕ) := (weight r n : ℂ) * a (n+1)

def action (r : ℝ) (s : Support) (c : Coeff) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ s, c p * ((up r)^[p.1] (((back r)^[p.2]) a)) n

def clip (d : ℕ) (a : ℕ → ℂ) (n : ℕ) := if n < d then a n else 0

def energy (d : ℕ) (a : ℕ → ℂ) := ∑ n ∈ Finset.range d, ‖a n‖^2


end

open Set Filter
open scoped Topology

theorem main :
    ((∀ q : ℝ, 0 < q → q < 1 → ∃! T : Hardy →L[ℂ] Hardy, acts q T) ∧
    (∀ (s : Support) (c : Coeff), ∃ M : ℝ,
      IsGreatest {v | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ v = ‖symbol s c z‖} M ∧
      ∀ T : ℝ → Hardy →L[ℂ] Hardy, (∀ q : ℝ, 0 < q → q < 1 → acts q (T q)) →
        (∀ q : ℝ, 0 < q → q < 1 → M ≤ ‖ordered s c (T q)‖ ∧
          ‖ordered s c (T q)‖ ≤ M+(1-q^2)*cost s c) ∧
        Tendsto (fun q => ‖ordered s c (T q)‖) (𝓝[<] 1) (𝓝 M))) ∧
    (∀ (q : ℝ) (T : Hardy →L[ℂ] Hardy), 0 < q → q < 1 → acts q T →
      ∀ (s : Support) (c : Coeff),
      IsLeast {B : ℝ | 0 ≤ B ∧ ∀ (d : ℕ) (a : ℕ → ℂ),
        energy (d+s.sup Prod.fst) (action (q^2) s c (clip d a)) ≤ B^2 * energy d a} ‖ordered s c T‖) := by
  sorry

end OMA.S_mo_343660
