import OMAStatements.S_mo_314983
open OMA.S_mo_314983 Filter
open scoped Topology
/-!
# Integral crossing certificates for universal point sets

Joseph O'Rourke asked whether subquadratic universal sets support straight-line one-plane drawings
(MathOverflow 314983). The planar order-type setting is discussed by Cardinal et al.,
*On Universal Point Sets for Planar Graphs*, arXiv:1209.3594. H1 discretizes a real drawing. H2
identifies its crossings by the two directed segment parameters, with coordinates in general
position. H3 is an extremal problem on integer configurations. Coordinate magnitudes are unrestricted.
-/
namespace OMA.R_mo_314983_R2
/-- Realizability implies integral realizability with distinct x-coordinates and no collinear triple. -/
def H1 : Prop :=
  let pos (a : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)
  let ori (a b c : Fin 2 → ℤ) : ℚ :=
    ((b 0:ℚ)-a 0)*((c 1:ℚ)-a 1)-((b 1:ℚ)-a 1)*((c 0:ℚ)-a 0)
  let gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
    (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0
  ∀ n (G : SimpleGraph (Fin n)) (p : Fin n → Plane), IsOnePlaneDrawing G p →
    ∃ B : Fin n → Fin 2 → ℤ, gen B ∧ IsOnePlaneDrawing G (pos ∘ B)

/-- An integral placement in general position passes the determinant test precisely when it
gives a one-plane drawing. The crossing partners are unordered edges. -/
def H2 : Prop :=
  let pos (a : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)
  let ori (a b c : Fin 2 → ℤ) : ℚ :=
    ((b 0:ℚ)-a 0)*((c 1:ℚ)-a 1)-((b 1:ℚ)-a 1)*((c 0:ℚ)-a 0)
  let gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
    (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0
  let inside (x z : ℚ) := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
  let meet {n : ℕ} (a : Fin n → Fin 2 → ℤ) (i j k l : Fin n) : Prop :=
    let z := ((a j 0:ℚ)-a i 0)*((a l 1:ℚ)-a k 1)-((a j 1:ℚ)-a i 1)*((a l 0:ℚ)-a k 0)
    i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ inside (ori (a i) (a k) (a l)) z ∧ inside (ori (a i) (a k) (a j)) z
  let valid {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin 2 → ℤ) : Prop :=
    gen a ∧ ∀ i j k l u v, G.Adj i j → G.Adj k l → G.Adj u v →
      meet a i j k l → meet a i j u v → s(k,l)=s(u,v)
  ∀ n (G : SimpleGraph (Fin n)) (B : Fin n → Fin 2 → ℤ),
    valid G B ↔ gen B ∧ IsOnePlaneDrawing G (pos ∘ B)

/-- Find a subquadratic number of sites that cover all feasible integral crossing certificates. -/
def H3 : Prop :=
  let ori (a b c : Fin 2 → ℤ) : ℚ :=
    ((b 0:ℚ)-a 0)*((c 1:ℚ)-a 1)-((b 1:ℚ)-a 1)*((c 0:ℚ)-a 0)
  let gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
    (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0
  let inside (x z : ℚ) := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
  let meet {n : ℕ} (a : Fin n → Fin 2 → ℤ) (i j k l : Fin n) : Prop :=
    let z := ((a j 0:ℚ)-a i 0)*((a l 1:ℚ)-a k 1)-((a j 1:ℚ)-a i 1)*((a l 0:ℚ)-a k 0)
    i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ inside (ori (a i) (a k) (a l)) z ∧ inside (ori (a i) (a k) (a j)) z
  let valid {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → Fin 2 → ℤ) : Prop :=
    gen a ∧ ∀ i j k l u v, G.Adj i j → G.Adj k l → G.Adj u v →
      meet a i j k l → meet a i j u v → s(k,l)=s(u,v)
  ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n : ℝ)/(n:ℝ)^2) atTop (𝓝 0) ∧
    ∀ n, ∃ A : Fin (k n) → Fin 2 → ℤ, gen A ∧ ∀ G : SimpleGraph (Fin n),
      (∃ B : Fin n → Fin 2 → ℤ, valid G B) → ∃ e : Fin n ↪ Fin (k n), valid G (A ∘ e)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_314983.main := by
  intro normalize test cover
  obtain ⟨k,rate,cap⟩ := cover
  choose A hreg represent using cap
  classical
  let pos (a : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)
  let site (n) : Fin (k n) ↪ Plane := ⟨pos ∘ A n,by
    intro i j e
    by_contra ne
    apply (hreg n).1 i j ne
    have hh := congrArg (fun z : Plane => z 0) e
    change (((A n i 0 : ℚ) : ℝ)) = ((A n j 0 : ℚ) : ℝ) at hh
    exact_mod_cast hh⟩
  let U (n) := Finset.univ.map (site n)
  have size (n) : (U n).card = k n := by simp [U]
  refine ⟨U,by simpa only [size] using rate,?_⟩
  rintro n G ⟨p,hp⟩
  obtain ⟨B,hB⟩ := normalize n G p hp
  obtain ⟨e,he⟩ := represent n G ⟨B,(test n G B).mpr hB⟩
  exact ⟨_,((test n G (A n ∘ e)).mp he).2,
    fun v => Finset.mem_map.mpr ⟨e v,Finset.mem_univ _,rfl⟩⟩
end OMA.R_mo_314983_R2
