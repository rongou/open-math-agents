import OMAStatements.S_mo_457987

open OMA.S_mo_457987
namespace OMA.P_mo_457987

abbrev V := Fin 32
abbrev L := Fin 4

def a (x : V) : ℕ := x.val / 4 % 4
def b (x : V) : ℕ := x.val % 4
def c (x : V) : ℕ := x.val / 16
def diff (x y : ℕ) : ℕ := (x + 4 - y) % 4
def rel (x y : V) : L :=
  if x = y then 0 else if c x ≠ c y then 3 else
  let u := diff (a x) (a y)
  let v := diff (b x) (b y)
  if (if c x = 0 then u = 0 ∨ v = 0 else
    (u = 0 ∧ (v = 1 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3)) ∨
    (u = v ∧ (u = 1 ∨ u = 3))) then 1 else 2

def cnt (i j : L) (x y : V) : ℕ :=
  (Finset.univ.filter (fun z => rel x z = i ∧ rel z y = j)).card
def rep (k : L) : V := ![0,1,5,16] k

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem counts (x y : V) (i j : L) :
    cnt i j x y = cnt i j 0 (rep (rel x y)) ∧
    cnt j i x y = cnt i j 0 (rep (rel x y)) := by
  revert y i j
  fin_cases x <;> decide +kernel

theorem scheme : IsScheme rel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro i
    refine ⟨0, rep i, ?_⟩
    revert i
    decide +kernel
  · intro i
    refine ⟨i, ?_⟩
    revert i
    decide +kernel
  · intro i j k
    refine ⟨cnt i j 0 (rep k), ?_⟩
    intro x y h
    simpa [cnt, h] using counts x y i j

def perm (x : V) : Fin 16 :=
  ![0,1,3,4,7,2,5,6,12,8,9,10,13,11,14,15] (⟨x.val % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16)

def H (x y : V) : GaussianInt :=
  let u := if c x = 0 then a y else (perm y).val / 4
  let v := if c x = 0 then b y else (perm y).val % 4
  let t := (a x * u + b x * v + 2 * c x * c y) % 4
  if t = 0 then 1 else if t = 1 then ⟨0,1⟩ else if t = 2 then -1 else ⟨0,-1⟩

def S : Matrix V V ℂ := fun x y => GaussianInt.toComplex (H x y)

def eigen (i : L) (y : V) : GaussianInt :=
  let l : GaussianInt := if a y = 0 ∧ b y = 0 then 6
    else if a y = 0 ∨ b y = 0 then 2 else -2
  if i = 0 then 1 else if i = 1 then l else if i = 2 then
    (if a y = 0 ∧ b y = 0 then 9 else -1-l)
  else if a y = 0 ∧ b y = 0 then (if c y = 0 then 16 else -16) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem rowOrth (x y : V) :
    (∑ z : V, H x z * star (H y z)) = (if x = y then 32 else 0) := by
  revert y
  fin_cases x <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem colOrth (x y : V) :
    (∑ z : V, star (H z x) * H z y) = (if x = y then 32 else 0) := by
  revert y
  fin_cases x <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem eig (i : L) (x y : V) :
    (∑ z : V, (if rel x z = i then 1 else 0) * H z y) = H x y * eigen i y := by
  revert i y
  fin_cases x <;> decide +kernel

def delta (x y : V) : V :=
  ⟨16 * ((c x + 2 - c y) % 2) + 4 * diff (a x) (a y) + diff (b x) (b y), by
    have h₁ := Nat.mod_lt (c x + 2 - c y) (by decide : 0 < 2)
    have h₂ := Nat.mod_lt (a x + 4 - a y) (by decide : 0 < 4)
    have h₃ := Nat.mod_lt (b x + 4 - b y) (by decide : 0 < 4)
    unfold diff
    omega⟩

def sigG (x y : V) (i : L) : GaussianInt :=
  ∑ z ∈ Finset.univ.filter (fun z => rel 0 z = i), star (H z x) * H z y

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem sigDiff (x y : V) (i : L) : sigG x y i = sigG (delta x y) 0 i := by
  revert y i
  fin_cases x <;> decide +kernel

theorem bijDelta (y : V) : Function.Bijective (fun x => delta x y) := by
  apply Finite.injective_iff_bijective.mp
  show ∀ x z, delta x y = delta z y → x = z
  revert y
  decide +kernel

theorem sigC (x y : V) (i : L) :
    signature rel 0 S x y i = signature rel 0 S (delta x y) 0 i := by
  have h := congrArg GaussianInt.toComplex (sigDiff x y i)
  simpa [sigG, signature, S, map_sum, map_mul, GaussianInt.toComplex_star] using h

theorem regular : IsDelsarteRegular rel := by
  refine ⟨0, 0, S, ?_, ?_, ?_, ?_, ?_⟩
  · ext x y
    have h := congrArg GaussianInt.toComplex (rowOrth x y)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.one_apply,
      map_sum, map_mul, GaussianInt.toComplex_star, apply_ite, map_ofNat] using h
  · intro x
    have h : ∀ x : V, H 0 x = 1 := by decide +kernel
    simp [S, h]
  · intro x
    have h : ∀ x : V, H x 0 = 1 := by decide +kernel
    simp [S, h]
  · intro i x y hn
    rw [mul_assoc, Matrix.mul_apply]
    have he (z : V) : (adjacency rel i * S) z y = S z y * GaussianInt.toComplex (eigen i y) := by
      have h := congrArg GaussianInt.toComplex (eig i z y)
      simpa [Matrix.mul_apply, adjacency, S, map_sum, map_mul, apply_ite] using h
    simp only [Matrix.conjTranspose_apply, he, ← mul_assoc, ← Finset.sum_mul]
    have h : (∑ z : V, star (S z x) * S z y) = 0 := by
      have h' := congrArg GaussianInt.toComplex (colOrth x y)
      simpa [S, hn, map_sum, map_mul, GaussianInt.toComplex_star] using h'
    rw [h, zero_mul]
  · classical
    intro v x y
    have h (w : V) : (Finset.univ.filter (fun z => signature rel 0 S z w = v)).card =
        (Finset.univ.filter (fun z => signature rel 0 S z 0 = v)).card := by
      apply Finset.card_bijective (fun z => delta z w) (bijDelta w)
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show signature rel 0 S z w = signature rel 0 S (delta z w) 0 from
        funext (sigC z w)]
    exact (h x).trans (h y).symm

def cliqueAt {α : Type} (r : α → α → L) (x : α) : Prop :=
  ∃ a b c : α, r x a = 1 ∧ r x b = 1 ∧ r x c = 1 ∧
    r a b = 1 ∧ r a c = 1 ∧ r b c = 1

theorem cliqueMove {α : Type} [AddCommGroup α] (r : α → α → L)
    (h : ∀ x y z, r (x+z) (y+z) = r x y) (u v : α)
    (hc : cliqueAt r u) : cliqueAt r v := by
  let z := v - u
  have hz : u + z = v := by dsimp [z]; abel
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := hc
  refine ⟨a+z,b+z,c+z,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hz] using (h u a z).trans ha
  · simpa only [hz] using (h u b z).trans hb
  · simpa only [hz] using (h u c z).trans hc
  · exact (h a b z).trans hab
  · exact (h a c z).trans hac
  · exact (h b c z).trans hbc

theorem nottrans : ¬ IsTranslation rel := by
  rintro ⟨G, h⟩
  have hc : cliqueAt rel 0 := ⟨1,2,3, by decide⟩
  have hn : ¬ cliqueAt rel 16 := by unfold cliqueAt; decide +kernel
  exact hn (@cliqueMove V G rel h 0 16 hc)

end OMA.P_mo_457987

theorem OMA.solution : type_of% @OMA.S_mo_457987.main := by
  exact ⟨32,3,by decide,by decide,OMA.P_mo_457987.rel,
    OMA.P_mo_457987.scheme, OMA.P_mo_457987.regular, OMA.P_mo_457987.nottrans⟩
