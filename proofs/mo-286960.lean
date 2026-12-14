import OMAStatements.S_mo_286960
import Mathlib
namespace Local
open Matrix OMA.S_mo_286960
lemma shortest_bound {A M : Type*} [Monoid M] [Fintype M] (f : A → M)
    (l : List A) (hmin : ∀ m : List A, (m.map f).prod = (l.map f).prod → l.length ≤ m.length) :
    l.length < Fintype.card M := by
  classical
  have no_repeat (i j : ℕ) (hi : i < j) (hj : j ≤ l.length)
      (heq : ((l.take i).map f).prod = ((l.take j).map f).prod) : False := by
    have hp : (((l.take i ++ l.drop j).map f).prod) = (l.map f).prod := by
      rw [List.map_append, List.prod_append, heq, ← List.prod_append, ← List.map_append,
        List.take_append_drop]
    have hh := hmin _ hp
    simp only [List.length_append, List.length_take, List.length_drop] at hh
    rw [Nat.min_eq_left (by omega)] at hh
    omega
  have hinj : Function.Injective (fun i : Fin (l.length + 1) => ((l.take i.val).map f).prod) := by
    intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact False.elim (no_repeat _ _ hij (by omega) h)
    · exact hij
    · exact False.elim (no_repeat _ _ hij (by omega) h.symm)
  have hh := Fintype.card_le_of_injective _ hinj
  simpa using hh
lemma generated {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  classical
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  apply Matrix.diagonal_transvection_induction (fun M => ∃ l : List (Gate n), (l.map gateMatrix).prod = M) M
  · intro D hdet
    have hd : ∀ i, D i = 1 := by
      intro i
      rcases h01 (D i) with hi | hi
      · exfalso
        apply hM
        rw [← hdet, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      · exact hi
    exact ⟨[], by simp [funext hd]⟩
  · rintro ⟨i, j, hij, c⟩
    rcases h01 c with rfl | rfl
    · exact ⟨[], by simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection]⟩
    · exact ⟨[⟨(i,j),hij⟩], by simp [gateMatrix, Matrix.TransvectionStruct.toMatrix]⟩
  · rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ++ b, by simp⟩
lemma fixed_column {n : ℕ} (l : List (Gate n)) (j : Fin n)
    (h : ∀ g ∈ l, g.val.2 ≠ j) :
    ∀ i, (l.map gateMatrix).prod i j = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  classical
  induction l with
  | nil => simp
  | cons g l ih =>
    have ht := ih (by intro a ha; exact h a (by simp [ha]))
    have hg := h g (by simp)
    intro i
    simp only [List.map_cons, List.prod_cons]
    calc
      (gateMatrix g * (l.map gateMatrix).prod) i j = (gateMatrix g * (1 : Matrix (Fin n) (Fin n) (ZMod 2))) i j := by
        simp only [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k hk
        rw [ht k]
      _ = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
        simp [gateMatrix, Matrix.transvection, Matrix.single, hg, Ne.symm hg]
lemma lower {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 1)
    (l : List (Gate n)) (hl : (l.map gateMatrix).prod = scalarMatrix b r) : n ≤ l.length := by
  classical
  let s := (l.map fun g => g.val.2).toFinset
  have hs : Finset.univ ⊆ s := by
    intro j hj
    by_contra hj
    have hn : ∀ g ∈ l, g.val.2 ≠ j := by
      intro g hg he
      apply hj
      simp only [s, List.mem_toFinset, List.mem_map]
      exact ⟨g, hg, he⟩
    have hc := fixed_column l j hn
    rw [hl] at hc
    have hb : r * b j = b j := by
      apply b.repr.injective
      ext i
      simpa [scalarMatrix, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm] using hc i
    apply hr
    apply mul_right_cancel₀ (b.ne_zero j)
    simpa using hb
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ s.card := Finset.card_le_card hs
    _ ≤ (l.map fun g => g.val.2).length := List.toFinset_card_le _
    _ = l.length := List.length_map _
end Local
open OMA.S_mo_286960 in
 theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  intro n F _ _ b r hr
  classical
  have hi : scalarMatrix b r⁻¹ * scalarMatrix b r = 1 := by
    simp only [scalarMatrix, ← LinearMap.toMatrix_comp]
    have hh : (LinearMap.mulLeft (ZMod 2) r⁻¹).comp (LinearMap.mulLeft (ZMod 2) r) = LinearMap.id := by
      ext x
      simp [mul_assoc, hr]
    rw [hh]
    simp
  have hd : (scalarMatrix b r).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hi
    simp [Matrix.det_mul, hz] at hh
  obtain ⟨a, ha⟩ := Local.generated (scalarMatrix b r) hd
  have he : ∃ k : ℕ, ∃ l : List (Gate n), l.length = k ∧ (l.map gateMatrix).prod = scalarMatrix b r :=
    ⟨a.length, a, rfl, ha⟩
  obtain ⟨l, hlen, hl⟩ := Nat.find_spec he
  have hm : ∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r → l.length ≤ m.length := by
    intro m hh
    rw [hlen]
    exact Nat.find_min' he ⟨m, rfl, hh⟩
  refine ⟨l, hl, ?_, hm, fun h => Local.lower b r h l hl⟩
  have hb := Local.shortest_bound gateMatrix l (by intro m hh; exact hm m (hh.trans hl))
  have hc : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
    calc
      _ = Fintype.card (Fin n → Fin n → ZMod 2) := Fintype.card_congr (Equiv.refl _)
      _ = 2 ^ (n * n) := by
        rw [Fintype.card_fun, Fintype.card_fun]
        simp [pow_mul]
  exact hc ▸ hb
