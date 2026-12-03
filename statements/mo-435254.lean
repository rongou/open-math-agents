import Mathlib

/-!
# Closed determinant for the self-conjugate Schur sum

Source: https://mathoverflow.net/questions/435254
Credit: @NOELOO6

In an alphabet of length n a contributing self-conjugate diagram fits in
the n by n square. Its n increasing beta positions encode its rows, with
row lengths eᵢ-i in increasing order. Transposition reflects the complementary
boundary steps. A standard filling records its largest-entry corner and
the remaining filling recursively; at the empty diagram there is a unique
filling. The Schur polynomial is the Jacobi–Trudi determinant in reverse
row and column order. The kernel on the right uses just the letters,
complete homogeneous polynomials, and reciprocal factorials.
-/

namespace OMA.S_mo_435254
open Finset Matrix MvPolynomial
noncomputable section

abbrev Slot (n : ℕ) := Fin (n+n)

abbrev Diagram (n : ℕ) := {s : Finset (Slot n) // s.card=n}

def color {n : ℕ} (r : Slot n) : Fin n := Fin.addCases id Fin.rev r

def ones (n : ℕ) : Fin n →₀ ℕ := ∑ j : Fin n, Finsupp.single j 1

def transpose {n : ℕ} (s : Diagram n) : Diagram n :=
  ⟨s.valᶜ.map Fin.revPerm.toEmbedding, by simp [Finset.card_compl,s.property]⟩

def lower {n : ℕ} (e : Fin n → ℕ) (i : Fin n) := Function.update e i (e i-1)

def available {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : Prop := 0<e i ∧ StrictMono (lower e i)

def factEntry (r j : ℕ) : ℚ := if j≤r then ((r-j).factorial : ℚ)⁻¹ else 0

def boxes {n : ℕ} (e : Fin n → ℕ) := ∑ i, (e i-i.val)

def Filling {n : ℕ} : ℕ → (Fin n → ℕ) → Type
  | 0,e => Fin (if e = Fin.val then 1 else 0)
  | d+1,e => (i : {j : Fin n // available e j}) × Filling d (lower e i.val)

noncomputable instance finiteFilling {n : ℕ} (d : ℕ) (e : Fin n → ℕ) : Fintype (Filling d e) := by
  induction d generalizing e with
  | zero => classical unfold Filling; infer_instance
  | succ d ih =>
    classical
    unfold Filling
    letI (i : {j : Fin n // available e j}) : Fintype (Filling d (lower e i.val)) := ih _
    infer_instance

def complete {R : Type*} [CommRing R] : List R → ℕ → R
  | [], d => if d=0 then 1 else 0
  | a::as, d => ∑ j ∈ range (d+1), a^j * complete as (d-j)

def hEntry {R : Type*} [CommRing R] (x : List R) (r j : ℕ) :=
  if j≤r then complete x (r-j) else 0

def positions {n : ℕ} (s : Diagram n) (i : Fin n) : ℕ := (s.val.orderEmbOfFin s.property i).val

def schur {R : Type*} [CommRing R] {n : ℕ} (x : List R) (s : Diagram n) : R :=
  (Matrix.of fun i j : Fin n => hEntry x (positions s i) j.val).det

def kernel {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
  Matrix.of fun i j => ∑ r : Slot n, X (color r) *
    C (algebraMap ℚ K (factEntry r i) * hEntry (List.ofFn x) r j)

theorem main : ∀ {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K),
    (∑ s : Diagram n, if transpose s = s then
      algebraMap ℚ K ((Fintype.card (Filling (boxes (positions s)) (positions s)) : ℚ) /
        (boxes (positions s)).factorial) * schur (List.ofFn x) s else 0) =
    MvPolynomial.coeff (ones n) (kernel x).det := by
  sorry

end
end OMA.S_mo_435254
