import OMAStatements.S_mo_420705
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_420705

open OMA.S_mo_420705

theorem sp_self_add_eq (V : IntInnerSpace) (a : V.Vec) (h : V.add a a = a) : a = V.zero := by
  have h1 : V.add (V.neg a) (V.add a a) = V.add (V.neg a) a := by rw [h]
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h1
  exact h1

theorem sp_inner_zero_left (V : IntInnerSpace) (v : V.Vec) : V.inner V.zero v = 0 := by
  have h := V.inner_add_left V.zero V.zero v
  rw [V.zero_add] at h
  omega

theorem sp_inner_zero_right (V : IntInnerSpace) (v : V.Vec) : V.inner v V.zero = 0 := by
  rw [V.inner_symm]; exact sp_inner_zero_left V v

theorem sp_inner_add_right (V : IntInnerSpace) (u v w : V.Vec) :
    V.inner u (V.add v w) = V.inner u v + V.inner u w := by
  rw [V.inner_symm, V.inner_add_left, V.inner_symm v, V.inner_symm w]

theorem cx_d_zero (C : IntInnerComplex) (k : Nat) : C.d k (C.Omega k).zero = (C.Omega (k + 1)).zero := by
  apply sp_self_add_eq
  rw [← C.d_add, (C.Omega k).zero_add]

theorem cx_dAdj_zero (C : IntInnerComplex) (k : Nat) :
    C.dAdj k (C.Omega (k + 1)).zero = (C.Omega k).zero := by
  apply sp_self_add_eq
  rw [← C.dAdj_add, (C.Omega (k + 1)).zero_add]

theorem cx_adj' (C : IntInnerComplex) (k : Nat) (x : (C.Omega k).Vec) (y : (C.Omega (k + 1)).Vec) :
    (C.Omega k).inner (C.dAdj k y) x = (C.Omega (k + 1)).inner y (C.d k x) := by
  rw [(C.Omega k).inner_symm, ← C.adj, (C.Omega (k + 1)).inner_symm]

theorem cx_dAdj_dAdj (C : IntInnerComplex) (k : Nat) (w : (C.Omega (k + 2)).Vec) :
    C.dAdj k (C.dAdj (k + 1) w) = (C.Omega k).zero := by
  rw [← (C.Omega k).inner_eq_zero_iff]
  rw [cx_adj' C k, cx_adj' C (k + 1), C.d_comp_d, sp_inner_zero_right]

theorem cx_energy (C : IntInnerComplex) (m : Nat) (x : (C.Omega (m + 1)).Vec) :
    (C.Omega (m + 1)).inner x (hodgeLap C (m + 1) x) =
      (C.Omega (m + 2)).inner (C.d (m + 1) x) (C.d (m + 1) x) +
      (C.Omega m).inner (C.dAdj m x) (C.dAdj m x) := by
  show (C.Omega (m + 1)).inner x ((C.Omega (m + 1)).add (C.dAdj (m + 1) (C.d (m + 1) x))
    (C.d m (C.dAdj m x))) = _
  rw [sp_inner_add_right, (C.Omega (m + 1)).inner_symm x (C.d m _), C.adj,
    (C.Omega (m + 1)).inner_symm, cx_adj']

theorem cx_harm (C : IntInnerComplex) (n : Nat) (x : (C.Omega (n + 1)).Vec) :
    (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
          C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero) := by
  constructor
  · intro h
    have e := cx_energy C n x
    rw [h, sp_inner_zero_right] at e
    have h1 := (C.Omega (n + 2)).inner_nonneg (C.d (n + 1) x)
    have h2 := (C.Omega n).inner_nonneg (C.dAdj n x)
    exact ⟨((C.Omega (n + 2)).inner_eq_zero_iff _).1 (by omega),
      ((C.Omega n).inner_eq_zero_iff _).1 (by omega)⟩
  · rintro ⟨h1, h2⟩
    show (C.Omega (n + 1)).add (C.dAdj (n + 1) (C.d (n + 1) x)) (C.d n (C.dAdj n x)) = _
    rw [h1, h2, cx_dAdj_zero, cx_d_zero, (C.Omega (n + 1)).zero_add]

theorem part1 (C : IntInnerComplex) (n : Nat) :
      (∀ x y : (C.Omega n).Vec,
        (C.Omega n).inner (hodgeLap C n x) y = (C.Omega n).inner x (hodgeLap C n y)) ∧
      (∀ x : (C.Omega 0).Vec,
        (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) ∧
        0 ≤ (C.Omega 0).inner x (hodgeLap C 0 x) ∧
        (hodgeLap C 0 x = (C.Omega 0).zero ↔ C.d 0 x = (C.Omega 1).zero)) ∧
      (∀ x : (C.Omega (n + 1)).Vec,
        (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
          (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
        0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
        (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
          C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero)) ∧
      (∀ (a : (C.Omega n).Vec) (b : (C.Omega (n + 2)).Vec) (h : (C.Omega (n + 1)).Vec),
        hodgeLap C (n + 1) h = (C.Omega (n + 1)).zero →
        (C.Omega (n + 1)).inner (C.d n a) (C.dAdj (n + 1) b) = 0 ∧
        (C.Omega (n + 1)).inner (C.d n a) h = 0 ∧
        (C.Omega (n + 1)).inner (C.dAdj (n + 1) b) h = 0) ∧
      (∀ x : (C.Omega n).Vec, C.d n (hodgeLap C n x) = hodgeLap C (n + 1) (C.d n x)) ∧
      (∀ y : (C.Omega (n + 1)).Vec,
        C.dAdj n (hodgeLap C (n + 1) y) = hodgeLap C n (C.dAdj n y)) := by
  have energy := cx_energy C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases n with
    | zero =>
      show (C.Omega 0).inner (C.dAdj 0 (C.d 0 x)) y = (C.Omega 0).inner x (C.dAdj 0 (C.d 0 y))
      rw [cx_adj', ← C.adj, (C.Omega 1).inner_symm]
    | succ m =>
      show (C.Omega (m + 1)).inner ((C.Omega (m + 1)).add (C.dAdj (m + 1) (C.d (m + 1) x))
        (C.d m (C.dAdj m x))) y = (C.Omega (m + 1)).inner x ((C.Omega (m + 1)).add
          (C.dAdj (m + 1) (C.d (m + 1) y)) (C.d m (C.dAdj m y)))
      rw [(C.Omega (m + 1)).inner_add_left, sp_inner_add_right]
      have h1 := cx_adj' C (m + 1) y (C.d (m + 1) x)
      have h2 := C.adj (m + 1) x (C.d (m + 1) y)
      have h3 := C.adj m (C.dAdj m x) y
      have h4 := C.adj m (C.dAdj m y) x
      have h5 := (C.Omega (m + 2)).inner_symm (C.d (m + 1) x) (C.d (m + 1) y)
      have h6 := (C.Omega m).inner_symm (C.dAdj m x) (C.dAdj m y)
      have h7 := (C.Omega (m + 1)).inner_symm x (C.d m (C.dAdj m y))
      omega
  · intro x
    have e : (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) := by
      show (C.Omega 0).inner x (C.dAdj 0 (C.d 0 x)) = _
      rw [← C.adj]
    refine ⟨e, ?_, ?_⟩
    · rw [e]; exact (C.Omega 1).inner_nonneg _
    · constructor
      · intro h
        rw [← (C.Omega 1).inner_eq_zero_iff, ← e, h, sp_inner_zero_right]
      · intro h
        show C.dAdj 0 (C.d 0 x) = _
        rw [h, cx_dAdj_zero]
  · intro x
    refine ⟨energy n x, ?_, ?_⟩
    · rw [energy]
      have := (C.Omega (n + 2)).inner_nonneg (C.d (n + 1) x)
      have := (C.Omega n).inner_nonneg (C.dAdj n x)
      omega
    · exact cx_harm C n x
  · intro a b h hh
    have hx := (cx_harm C n h).1 hh
    refine ⟨?_, ?_, ?_⟩
    · rw [← C.adj, C.d_comp_d, sp_inner_zero_left]
    · rw [C.adj, hx.2, sp_inner_zero_right]
    · rw [cx_adj', hx.1, sp_inner_zero_right]
  · intro x
    cases n with
    | zero =>
      show C.d 0 (C.dAdj 0 (C.d 0 x)) = (C.Omega 1).add (C.dAdj 1 (C.d 1 (C.d 0 x)))
        (C.d 0 (C.dAdj 0 (C.d 0 x)))
      rw [C.d_comp_d, cx_dAdj_zero, (C.Omega 1).zero_add]
    | succ m =>
      show C.d (m + 1) ((C.Omega (m + 1)).add (C.dAdj (m + 1) (C.d (m + 1) x))
        (C.d m (C.dAdj m x))) = (C.Omega (m + 2)).add (C.dAdj (m + 2) (C.d (m + 2) (C.d (m + 1) x)))
        (C.d (m + 1) (C.dAdj (m + 1) (C.d (m + 1) x)))
      rw [C.d_add, C.d_comp_d, C.d_comp_d, cx_dAdj_zero, (C.Omega (m + 2)).add_zero,
        (C.Omega (m + 2)).zero_add]
  · intro y
    cases n with
    | zero =>
      show C.dAdj 0 ((C.Omega 1).add (C.dAdj 1 (C.d 1 y)) (C.d 0 (C.dAdj 0 y))) =
        C.dAdj 0 (C.d 0 (C.dAdj 0 y))
      rw [C.dAdj_add, cx_dAdj_dAdj, (C.Omega 0).zero_add]
    | succ m =>
      show C.dAdj (m + 1) ((C.Omega (m + 2)).add (C.dAdj (m + 2) (C.d (m + 2) y))
        (C.d (m + 1) (C.dAdj (m + 1) y))) = (C.Omega (m + 1)).add
          (C.dAdj (m + 1) (C.d (m + 1) (C.dAdj (m + 1) y))) (C.d m (C.dAdj m (C.dAdj (m + 1) y)))
      rw [C.dAdj_add, cx_dAdj_dAdj, cx_dAdj_dAdj, cx_d_zero, (C.Omega (m + 1)).zero_add,
        (C.Omega (m + 1)).add_zero]

theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ e, P e := by
  intro e; fin_cases e <;> assumption

theorem tri_lap1 (α : Fin 3 → Int) (e : Fin 3) : triLap1 α e = 3 * α e := by
  revert e
  apply fin3_cases <;>
    simp only [triLap1, triLap1Up, triLap1Down, triD1Adj, triD1, triD0, triD0Adj] <;>
    simp <;> ring

theorem part2 :
    ((∀ f : Fin 3 → Int, triD1 (triD0 f) = 0) ∧
      (∀ (f α : Fin 3 → Int), vec3Inner (triD0 f) α = vec3Inner f (triD0Adj α)) ∧
      (∀ (α : Fin 3 → Int) (c : Int), triD1 α * c = vec3Inner α (triD1Adj c)) ∧
      (∀ f : Fin 3 → Int,
        triLap0 f 0 = (f 0 - f 1) + (f 0 - f 2) ∧
        triLap0 f 1 = (f 1 - f 0) + (f 1 - f 2) ∧
        triLap0 f 2 = (f 2 - f 0) + (f 2 - f 1)) ∧
      (∀ α : Fin 3 → Int,
        triLap1Up α 0 = α 0 - (-α 2 - α 1) ∧
        triLap1Up α 1 = α 1 - (-α 0 - α 2) ∧
        triLap1Up α 2 = α 2 - (-α 1 - α 0) ∧
        triLap1Down α 0 = triD0Adj α 1 - triD0Adj α 0 ∧
        triLap1Down α 1 = triD0Adj α 2 - triD0Adj α 1 ∧
        triLap1Down α 2 = triD0Adj α 0 - triD0Adj α 2) ∧
      (∀ (α : Fin 3 → Int) (e : Fin 3), triLap1 α e = 3 * α e) ∧
      (∀ α : Fin 3 → Int, triLap1 α = (fun _ => 0) ↔ α = (fun _ => 0)) ∧
      (∃ α : Fin 3 → Int, α ≠ (fun _ => 0) ∧ triLap1Down α = (fun _ => 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, tri_lap1, ?_, ?_⟩
  · intro f; simp [triD1, triD0]
  · intro f α; simp [vec3Inner, triD0, triD0Adj]; ring
  · intro α c; simp [vec3Inner, triD1, triD1Adj]; ring
  · intro f; simp [triLap0, triD0, triD0Adj]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro α; simp [triLap1Up, triLap1Down, triD1Adj, triD1, triD0, triD0Adj]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro α
    constructor
    · intro h
      funext e
      have := tri_lap1 α e
      rw [h] at this
      simp at this
      omega
    · intro h
      funext e
      rw [tri_lap1, h]; simp
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · funext e
      revert e
      apply fin3_cases <;> simp [triLap1Down, triD0, triD0Adj]

end OMA.P_mo_420705

theorem OMA.solution : type_of% @OMA.S_mo_420705.main :=
  ⟨fun C n => OMA.P_mo_420705.part1 C n, OMA.P_mo_420705.part2⟩
