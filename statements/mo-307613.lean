import Mathlib

/-!
# The generator and covariance of an Ornstein–Uhlenbeck diffusion

Consider a finite-dimensional real diffusion with linear drift Ax
and infinitesimal noise covariance Q. Coordinates are centered at
the drift's equilibrium when there is a constant offset and an
equilibrium exists. More generally, subtracting the deterministic
mean always leaves the centered covariance unchanged.

The Gaussian transition from x has mean exp(tA)x and covariance
given by the integral of exp(sA) Q exp(sAᵀ) from zero to t.
The right derivative at time zero of its expectation acts on the
coordinate xᵢ by (Ax)ᵢ and on xᵢxⱼ by the product rule plus Qᵢⱼ.
Its symbol on plane waves is i ξ·Ax − (ξ·Qξ)/2. These are the
drift and diffusion terms of the generator Lf = (Ax)·∇f +
tr(Q Hess f)/2, expressed using actual Gaussian integrals.

Starting with centered Gaussian covariance C, integrating the
second moments against the transition gives the time-t covariance.
It satisfies the differential Lyapunov equation. The stationary
equation AC + CAᵀ + Q = 0 has a unique solution when exp(tA)
tends to zero. This solution is positive semidefinite and is the
limit of the accumulated noise covariance. For invertible C, the
precision matrix C⁻¹ satisfies the equivalent equation below.
With C and Q fixed the allowable drifts are exactly
(J − Q/2) C⁻¹, with J skew-symmetric. This also describes the
information that the stationary covariance can recover.

For the stationary process the positive-lag covariance is exp(tA)C
and negative lags are its transposed reflection. For invertible Q,
the whole-line temporal precision is given by the Green identity
for (−d/dt − Aᵀ) Q⁻¹ (d/dt − A). Away from zero its intermediate
flux is exp(−tAᵀ) on the negative half-line and zero on the positive
half-line. Pairing the second factor with a smooth test function
produces its value at the origin times the identity matrix.
Boundary conditions for a finite observation window would be an
additional choice.

Original question by user2379888
https://mathoverflow.net/questions/307613/
Alessandra Lunardi, Giorgio Metafune and Diego Pallara,
The Ornstein–Uhlenbeck semigroup in finite dimension (2020)
https://pubmed.ncbi.nlm.nih.gov/33070757/
-/

open MeasureTheory ProbabilityTheory Filter NormedSpace Set
open scoped Topology Matrix Matrix.Norms.Operator ProbabilityTheory
noncomputable section
namespace OMA.S_mo_307613

local instance {d : ℕ} : ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  @SeminormedAddGroup.toContinuousENorm _ inferInstance

section
variable {d : ℕ}

def flow (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) := NormedSpace.exp (t • A)

def transported (A C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :=
  flow A t * C * flow Aᵀ t

def noiseCov (A Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, transported A Q s

def covariance (A Q C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :=
  transported A C t + noiseCov A Q t
end

section
variable {d : ℕ}

def transition (A Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : Fin d → ℝ) :=
  multivariateGaussian (WithLp.toLp 2 (flow A t *ᵥ x)) (noiseCov A Q t)
end

section
variable {d : ℕ}

def action (A Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) := ∫ y, f y ∂transition A Q t x
end

section
variable {d : ℕ}

def infiniteCov (A Q : Matrix (Fin d) (Fin d) ℝ) := ∫ u in Ioi (0:ℝ), transported A Q u

def lag (A C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :=
  if 0≤t then flow A t*C else C*flow Aᵀ (-t)

def flux (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :=
  if t≤0 then flow Aᵀ (-t) else 0
end

section
theorem main :
    ∀ {d : ℕ} (A Q : Matrix (Fin d) (Fin d) ℝ), Q.PosSemidef →
    (∀ (x : Fin d → ℝ) (i : Fin d),
      HasDerivWithinAt (fun t => action A Q t x (fun y => y i)) ((A *ᵥ x) i) (Ici 0) 0) ∧
    (∀ (x : Fin d → ℝ) (i j : Fin d),
      HasDerivWithinAt (fun t => action A Q t x (fun y => y i*y j))
        (Q i j+(A *ᵥ x) i*x j + x i*(A *ᵥ x) j) (Ici 0) 0) ∧
    (∀ (x : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      HasDerivWithinAt (fun t => charFun (transition A Q t x) ξ)
        (Complex.exp ((ξ.ofLp ⬝ᵥ x : ℝ)*Complex.I) *
          ((ξ.ofLp ⬝ᵥ (A *ᵥ x):ℝ)*Complex.I - (ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp):ℝ)/2)) (Ici 0) 0) ∧
    (∀ (C : Matrix (Fin d) (Fin d) ℝ), C.PosSemidef →
      (∀ t ≥ (0:ℝ), ∀ i j : Fin d,
        (∫ x : EuclideanSpace ℝ (Fin d), action A Q t x.ofLp (fun y => y i*y j) ∂multivariateGaussian 0 C)
          = covariance A Q C t i j) ∧
      covariance A Q C 0=C ∧
      (∀ t, HasDerivAt (covariance A Q C) (A*covariance A Q C t+covariance A Q C t*Aᵀ+Q) t) ∧
      (∀ t s, covariance A Q C (t+s)=covariance A Q (covariance A Q C s) t) ∧
      ((∀ t ≥ (0:ℝ), covariance A Q C t=C) ↔ A*C+C*Aᵀ+Q=0) ∧
      (IsUnit C.det → ((A*C+C*Aᵀ+Q=0 ↔ C⁻¹*A+Aᵀ*C⁻¹+C⁻¹*Q*C⁻¹=0) ∧
        (A*C+C*Aᵀ+Q=0 ↔ ∃ J : Matrix (Fin d) (Fin d) ℝ, Jᵀ = -J ∧ A = (J-(1/2:ℝ) • Q)*C⁻¹))) ∧
      (∀ t ≥ (0:ℝ), ∀ i j : Fin d,
        (∫ x : EuclideanSpace ℝ (Fin d), x j * action A Q t x.ofLp (fun y => y i) ∂multivariateGaussian 0 C)
          = lag A C t i j) ∧
      (A*C+C*Aᵀ+Q=0 → IsUnit Q.det → ∀ t : ℝ, t≠0 →
        Q⁻¹*(deriv (lag A C) t-A*lag A C t) = flux A t)) ∧
    (Tendsto (flow A) atTop (𝓝 0) →
      (∃ C : Matrix (Fin d) (Fin d) ℝ, C.PosSemidef ∧ A*C+C*Aᵀ+Q=0 ∧
        Tendsto (noiseCov A Q) atTop (𝓝 C) ∧ (∀ D, A*D+D*Aᵀ+Q=0 → D=C)) ∧
      (IntegrableOn (transported A Q) (Ioi (0:ℝ)) →
        A*infiniteCov A Q+infiniteCov A Q*Aᵀ+Q=0)) ∧
    (∀ R ≥ (0:ℝ), ∀ φ ψ : ℝ → ℝ, (∀ t, HasDerivAt φ (ψ t) t) → Continuous ψ → φ (-R)=0 →
      (∫ t in -R..R, ψ t • flux A t - φ t • (Aᵀ * flux A t)) = φ 0 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  sorry
end

end OMA.S_mo_307613
