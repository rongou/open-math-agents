import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A nonlinear Gaussian quadratic-form moment and tail bound

Source: mohi, https://mathoverflow.net/questions/253709 (2 November 2016).
Credit: @DanielSiwecki (AI-assisted).

Let X be standard Gaussian in R^n, A an n by m real matrix with
operator norm at most K, and f:R^n -> R^m globally L-Lipschitz in
Euclidean norm. Write H(x)=x^T A f(x). For even p>=2 the centered
L^p norm is at most (pi/2)*sqrt(p)*K*(||f(0)||+2*L*sqrt(n+p)).
The tail bound follows by Markov's inequality. This includes
coordinatewise Lipschitz functions (using sqrt(m) times their
common Lipschitz constant) and the ReLU composition in the question.
It does not cover discontinuous sign functions, nor does it claim
the sharp dimension dependence of the classical Hanson-Wright bound.

For justification, first smooth f by convolution, preserving its
Lipschitz bound, and pass to the limit using polynomial growth and
Gaussian integrability. For smooth f, the gradient of H has norm
at most K*(||f(0)||+2*L*||x||). With independent standard Gaussians
X,Y, center by conditional Jensen and integrate the derivative along
X*cos(t)+Y*sin(t), 0<=t<=pi/2. Its velocity is an independent
standard Gaussian at each t. Minkowski therefore bounds the centered
L^p norm by (pi/2)*||N(0,1)||_p * || ||grad H(X)|| ||_p.
The even Gaussian moments give ||N(0,1)||_p<=sqrt(p) and
|| ||X|| ||_p<=sqrt(n+p). This gives the stated explicit bound.
Statement formalisation only; the formal proof remains a target.
-/

namespace OMA.S_mo_253709

open MeasureTheory ProbabilityTheory

abbrev Vec (n : Nat) := Fin n -> Real

noncomputable def euclid (n : Nat) (x : Vec n) : Real :=
  Real.sqrt (Finset.univ.sum (fun i : Fin n => (x i)^2))

noncomputable def mul (n m : Nat) (A : Fin n -> Fin m -> Real)
    (y : Vec m) : Vec n := fun i => Finset.univ.sum (fun j : Fin m => A i j * y j)

noncomputable def hval (n m : Nat) (A : Fin n -> Fin m -> Real)
    (f : Vec n -> Vec m) (x : Vec n) : Real :=
  Finset.univ.sum (fun i : Fin n => x i * mul n m A (f x) i)

noncomputable def law (n : Nat) : Measure (Vec n) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

noncomputable def bound (n m : Nat) (f : Vec n -> Vec m)
    (K L : Real) (p : Nat) : Real :=
  (Real.pi/2)*Real.sqrt (p : Real)*K*
    (euclid m (f (fun _ => 0))+2*L*Real.sqrt ((n : Real)+(p : Real)))

theorem main : forall (n m : Nat) (A : Fin n -> Fin m -> Real)
    (f : Vec n -> Vec m) (K L : Real), 0 <= K -> 0 <= L ->
    (forall y : Vec m, euclid n (mul n m A y) <= K * euclid m y) ->
    (forall x y : Vec n, euclid m (fun i => f x i-f y i) <=
      L * euclid n (fun i => x i-y i)) ->
    let h := hval n m A f
    let mu := law n
    let mean := integral mu h
    Integrable h mu /\
    forall q : Nat, 0 < q ->
      Integrable (fun x => (abs (h x-mean))^(2*q)) mu /\
      integral mu (fun x => (abs (h x-mean))^(2*q)) <= (bound n m f K L (2*q))^(2*q) /\
      forall t : Real, 0 < t ->
        (mu (fun x => t < abs (h x-mean))).toReal <= (bound n m f K L (2*q)/t)^(2*q) := by
  sorry

end OMA.S_mo_253709