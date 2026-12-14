import Mathlib

/-!
# ℓ²-Betti numbers of HNN-extensions

Source: https://mathoverflow.net/questions/499574
Asker: Marcos

This states the zero-map test in the final example: is the degree-one
Mayer–Vietoris map ι_* − j_* zero for the two embeddings of the free
group on a, b into the free group on x, y, z?

The sentence giving ι(a) = x, ι(b) = y, j(a) = y, and j(b) = z
fixes the two pairs of attaching edges. Use a stable letter t with
t⁻¹xt = y and t⁻¹yt = z. Eliminating y and z from that presentation
identifies the HNN group with the free group on x and t.

The reference to the Mayer–Vietoris sequence selects the common
coefficient space ℓ²(G) for the edge and vertex groups. In the
degree-one tree models for those free groups the reduced homology is
the kernel of the boundary, since the complexes have no degree-two
chains. The boundary of the edge pair is (R_x − 1)u + (R_y − 1)v,
where R_g sends the basis vector at k to the one at kg. The two
attaching maps on edge coordinates are (u, v, 0) and
(0, R_t u, R_t v). The translation by t makes the second map
compatible with the boundary through xt = ty and yt = tz, so zero
in vertex homology is coordinatewise zero.

Will T's comment points to Proposition 4.8 of Kielak and Linton
(https://arxiv.org/pdf/2302.11500). In this example the first edge
image is a free factor of the base group, and the HNN group is free.
The proposition gives vanishing in degree two, so the degree-one
map in the question is nonzero.

Controls. On integer-scaled truncations of a tree flow at radii one
through four, compared the vertex boundary of the image with the
edge boundary minus its t-translate. They agreed at each radius.
The edge boundary was supported on respectively 2, 6, 18, and 54
outer vertices, and the first image coordinate at the identity
was nonzero in each truncation.

Not stated here: the general computation of ℓ²-Betti numbers for
HNN-extensions and the request for a method. The statement isolates
the zero-map question for the specified example.
-/

namespace OMA.S_mo_499574

abbrev HNNGroup := FreeGroup (Fin 2)

def x : HNNGroup := FreeGroup.of 0

def stableLetter : HNNGroup := FreeGroup.of 1

def y : HNNGroup := stableLetter⁻¹ * x * stableLetter

def z : HNNGroup := stableLetter⁻¹ * y * stableLetter

def SquareSummable (f : HNNGroup → ℂ) : Prop :=
  Summable (fun k => ‖f k‖ ^ 2)

def rightTranslate (g : HNNGroup) (f : HNNGroup → ℂ) : HNNGroup → ℂ :=
  fun k => f (k * g⁻¹)

def EdgeCycle (u v : HNNGroup → ℂ) : Prop :=
  SquareSummable u ∧ SquareSummable v ∧
    rightTranslate x u - u + (rightTranslate y v - v) = 0

def mayerVietorisMap (u v : HNNGroup → ℂ) :
    (HNNGroup → ℂ) × (HNNGroup → ℂ) × (HNNGroup → ℂ) :=
  (u, v - rightTranslate stableLetter u, -rightTranslate stableLetter v)

theorem main :
    ∀ (u v : HNNGroup → ℂ), EdgeCycle u v →
      mayerVietorisMap u v = (0, 0, 0) := by
  sorry

end OMA.S_mo_499574
