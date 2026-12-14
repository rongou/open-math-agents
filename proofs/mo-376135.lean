import OMAStatements.S_mo_376135

/-!
If the edge values have no common prime divisor, a signed Bézout sum yields
the row sums of a singular symmetric matrix. This extends Brendan McKay's
two-value block construction to arbitrary sets of integer edge values.

Source: https://mathoverflow.net/a/428033
-/

open scoped BigOperators
open Matrix

namespace MO376135

private abbrev q0 (S : Set ℤ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    A.IsSymm → (∀ i, A i i = 1) → (∀ i j, i ≠ j → A i j ∈ S) → A.det ≠ 0

private theorem q1 {S : Set ℤ} (h : q0 S)
    {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ)
    (hs : A.IsSymm) (hd : ∀ i, A i i = 1) (ho : ∀ i j, i ≠ j → A i j ∈ S)
    (v : V → ℤ) (hv : v ≠ 0) (hz : A *ᵥ v = 0) : False := by
  have ha : A.det = 0 := by
    by_contra ha
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero ha hz)
  let e := Fintype.equivFin V
  exact h _ (A.reindex e e) ((Matrix.isSymm_reindex_iff e).2 hs)
    (fun i => hd (e.symm i))
    (fun i j hij => ho _ _ (fun he => hij (e.symm.injective he)))
    (by rw [Matrix.det_reindex_self, ha])

private def q2 {V : Type} [DecidableEq V] (x : ℤ) : Matrix V V ℤ :=
  fun i j => (if i = j then 1 - x else 0) + x

private theorem q3 {V : Type} [DecidableEq V] (x : ℤ) :
    (q2 (V := V) x).IsSymm := by
  ext i j
  simp [q2, eq_comm]

private theorem q4 {V : Type} [DecidableEq V] (x : ℤ) (i : V) :
    q2 x i i = 1 := by simp [q2]

private theorem q5 {V : Type} [DecidableEq V] (x : ℤ) {i j : V} (h : i ≠ j) :
    q2 x i j = x := by simp [q2, h]

private theorem q6 {V : Type} [Fintype V] [DecidableEq V] (x : ℤ) (i : V) :
    (∑ j : V, q2 x i j) = 1 + ((Fintype.card V : ℤ) - 1) * x := by
  simp [q2, Finset.sum_add_distrib, eq_comm]
  ring

private theorem q7 {S : Set ℤ} (h : q0 S)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℤ) (hs : A.IsSymm) (hd : ∀ i, A i i = 1)
    (ho : ∀ i j, i ≠ j → A i j ∈ S) (hr : ∀ i, ∑ j, A i j = 0) : False := by
  let v : V → ℤ := fun _ => 1
  have hv : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty V›
    intro e
    have hi := congrFun e i
    norm_num [v] at hi
  apply q1 h A hs hd ho v hv
  funext i
  simp [Matrix.mulVec, dotProduct, v, hr]

/-- On an odd cyclic group with one extra vertex, the off-diagonal edge colors give
each vertex one edge of each color. -/
private def q8 {D : ℕ} (i j : Option (ZMod D)) : Option (ZMod D) :=
  match i, j with
  | none, none => none
  | none, some j => some (2 * j)
  | some i, none => some (2 * i)
  | some i, some j => if i = j then none else some (i + j)

private theorem q9 {D : ℕ} (i j : Option (ZMod D)) :
    q8 i j = q8 j i := by
  cases i <;> cases j <;> simp [q8, eq_comm, add_comm]

private theorem q10 {D : ℕ} (i : Option (ZMod D)) : q8 i i = none := by
  cases i <;> simp [q8]

private theorem q11 {D : ℕ} {i j : Option (ZMod D)} (h : i ≠ j) :
    ∃ c, q8 i j = some c := by
  cases i <;> cases j <;> simp_all [q8]

private theorem q12 {D : ℕ} [NeZero D] (hD : Odd D)
    (i : Option (ZMod D)) : Function.Bijective (q8 i) := by
  apply Finite.injective_iff_bijective.mp
  cases i with
  | none =>
      have hu : IsUnit (2 : ZMod D) := (ZMod.isUnit_iff_coprime 2 D).2 hD.coprime_two_left
      obtain ⟨u, hu⟩ := hu
      intro x y h
      cases x <;> cases y <;> simp_all [q8, ← hu]
  | some a =>
      intro x y h
      cases x with
      | none =>
          cases y with
          | none => rfl
          | some b =>
              by_cases e : a = b
              · simp [q8, e] at h
              · have hb : 2 * a = a + b := by simpa [q8, e] using h
                exact False.elim (e (by rw [two_mul] at hb; exact add_left_cancel hb))
      | some b =>
          cases y with
          | none =>
              by_cases e : a = b
              · simp [q8, e] at h
              · have hb : a + b = 2 * a := by simpa [q8, e] using h
                exact False.elim (e (by rw [two_mul] at hb; exact (add_left_cancel hb).symm))
          | some c =>
              by_cases h₁ : a = b <;> by_cases h₂ : a = c <;>
                simp_all [q8]

private theorem q13 {S : Set ℤ} (L : List ℤ) (hL : ∀ s ∈ L, s ∈ S)
    (hodd : Odd L.length) [NeZero L.length] :
    ∃ A : Matrix (Option (ZMod L.length)) (Option (ZMod L.length)) ℤ,
      A.IsSymm ∧ (∀ i, A i i = 1) ∧ (∀ i j, i ≠ j → A i j ∈ S) ∧
      ∀ i, ∑ j, A i j = 1 + L.sum := by
  let c : Option (ZMod L.length) → ℤ
    | none => 1
    | some j => L[(ZMod.finEquiv L.length).symm j]
  let A : Matrix (Option (ZMod L.length)) (Option (ZMod L.length)) ℤ :=
    fun i j => c (q8 i j)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · ext i j
    exact congrArg c (q9 j i)
  · intro i
    simp [A, q10, c]
  · intro i j hij
    obtain ⟨k, hk⟩ := q11 hij
    simp only [A, hk, c]
    exact hL _ (List.getElem_mem ((ZMod.finEquiv L.length).symm k).isLt)
  · intro i
    change (∑ j, c (q8 i j)) = _
    rw [(q12 hodd i).sum_comp, Fintype.sum_option]
    change 1 + (∑ j : ZMod L.length, L[(ZMod.finEquiv L.length).symm j]) = 1 + L.sum
    congr 1
    calc
      _ = ∑ j : Fin L.length, L[j] :=
        (ZMod.finEquiv L.length).symm.toEquiv.sum_comp (fun j : Fin L.length => L[j])
      _ = L.sum := by rw [← List.sum_ofFn]; simp

/-- A block-constant vector supplies the kernel when the two row sums have the
appropriate product. -/
private theorem q14 {S : Set ℤ} (h : q0 S)
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
    (A : Matrix V V ℤ) (C : Matrix W W ℤ) (z X Y : ℤ)
    (hz : z ∈ S) (hsA : A.IsSymm) (hdA : ∀ i, A i i = 1)
    (hoA : ∀ i j, i ≠ j → A i j ∈ S)
    (hsC : C.IsSymm) (hdC : ∀ i, C i i = 1)
    (hoC : ∀ i j, i ≠ j → C i j ∈ S)
    (hrA : ∀ i, ∑ j, A i j = X) (hrC : ∀ i, ∑ j, C i j = Y)
    (hprod : X * Y = (Fintype.card V : ℤ) * (Fintype.card W : ℤ) * z ^ 2)
    (hvn : (Fintype.card W : ℤ) * z ≠ 0) : False := by
  let M : Matrix (V ⊕ W) (V ⊕ W) ℤ := Matrix.fromBlocks A (fun _ _ => z) (fun _ _ => z) C
  let v : V ⊕ W → ℤ := Sum.elim (fun _ => (Fintype.card W : ℤ) * z) (fun _ => -X)
  have hv : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty V›
    intro he
    exact hvn (congrFun he (Sum.inl i))
  refine q1 h M ?_ ?_ ?_ v hv ?_
  · ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact congrFun (congrFun hsA i) j
    · rfl
    · rfl
    · exact congrFun (congrFun hsC i) j
  · intro i
    cases i with
    | inl i => exact hdA i
    | inr i => exact hdC i
  · intro i j hij
    rcases i with i|i <;> rcases j with j|j
    · exact hoA i j (fun e => hij (congrArg Sum.inl e))
    · exact hz
    · exact hz
    · exact hoC i j (fun e => hij (congrArg Sum.inr e))
  · funext i
    rcases i with i|i
    · change (∑ j, M (Sum.inl i) j * v j) = 0
      rw [Fintype.sum_sum_type]
      change (∑ j : V, A i j * ((Fintype.card W : ℤ) * z)) + ∑ _ : W, z * -X = 0
      rw [← Finset.sum_mul, hrA i]
      simp
      ring
    · change (∑ j, M (Sum.inr i) j * v j) = 0
      rw [Fintype.sum_sum_type]
      change (∑ _ : V, z * ((Fintype.card W : ℤ) * z)) + ∑ j : W, C i j * -X = 0
      simp only [← Finset.sum_mul, hrC i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linear_combination -hprod

/- Arithmetic for the symmetric block construction. -/

private abbrev q15 (S : Set ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ s ∈ S, (p : ℤ) ∣ s

private theorem q16 {S : Set ℤ} (h : ¬q15 S)
    {p : ℕ} (hp : p.Prime) : ∃ s ∈ S, ¬ (p : ℤ) ∣ s := by
  by_contra! he
  exact h ⟨p, hp, he⟩

private theorem q17 {S : Set ℤ} (h : ¬q15 S) (z : ℤ) :
    z ∈ AddSubgroup.closure S := by
  let I : Ideal ℤ := (AddSubgroup.closure S).toIntSubmodule
  let d := Submodule.IsPrincipal.generator I
  have hd : IsUnit d := by
    by_contra hu
    have hn : d.natAbs ≠ 1 := fun e => hu (Int.isUnit_iff_natAbs_eq.mpr e)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    have hdvd : (p : ℤ) ∣ d := by rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    apply h
    refine ⟨p, hp, fun s hs => hdvd.trans ?_⟩
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (AddSubgroup.subset_closure hs)
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr hd.dvd

private theorem q18 {S : Set ℤ} (h : ¬q15 S) (z : ℤ) :
    ∃ P Q : List ℤ, (∀ s ∈ P, s ∈ S) ∧ (∀ s ∈ Q, s ∈ S) ∧ P.sum - Q.sum = z := by
  induction q17 h z using AddSubgroup.closure_induction with
  | mem z hz => exact ⟨[z], [], by simpa, by simp, by simp⟩
  | zero => exact ⟨[], [], by simp, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, Q, hP, hQ, he⟩ := ha
    obtain ⟨R, T, hR, hT, hf⟩ := hb
    refine ⟨P ++ R, Q ++ T, ?_, ?_, ?_⟩
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hP hR
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hQ hT
    · simp only [List.sum_append]
      omega
  | neg a _ ha =>
    obtain ⟨P, Q, hP, hQ, he⟩ := ha
    exact ⟨Q, P, hQ, hP, by omega⟩

private def q19 (L : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => L ++ q19 L n

private theorem q20 (L : List ℤ) (n : ℕ) :
    (q19 L n).length = n * L.length := by
  induction n with
  | zero => simp [q19]
  | succ n ih => simp [q19, ih, Nat.succ_mul, Nat.add_comm]

private theorem q21 (L : List ℤ) (n : ℕ) :
    (q19 L n).sum = (n : ℤ) * L.sum := by
  induction n with
  | zero => simp [q19]
  | succ n ih => simp [q19, ih, Nat.cast_succ, add_mul, add_comm]

private theorem q22 {S : Set ℤ} {L : List ℤ} (hL : ∀ s ∈ L, s ∈ S) (n : ℕ) :
    ∀ s ∈ q19 L n, s ∈ S := by
  induction n with
  | zero => simp [q19]
  | succ n ih => simpa only [q19, List.mem_append, or_imp, forall_and] using And.intro hL ih

private theorem q23 {S : Set ℤ} {u v : ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (hu' : 0 < u) (hv' : v < 0)
    {s : ℤ} (hs : s ∈ S) : ∃ L : List ℤ, (∀ a ∈ L, a ∈ S) ∧ L.sum = -s := by
  by_cases hp : 0 ≤ s
  · refine ⟨q19 [s] (v.natAbs - 1) ++ q19 [v] s.natAbs, ?_, ?_⟩
    · simp only [List.mem_append, or_imp, forall_and]
      exact ⟨q22 (by simpa using hs) _, q22 (by simpa using hv) _⟩
    · have hV : (v.natAbs : ℤ) = -v := by rw [← Int.abs_eq_natAbs, abs_of_neg hv']
      have hS : (s.natAbs : ℤ) = s := by rw [← Int.abs_eq_natAbs, abs_of_nonneg hp]
      have hd : 1 ≤ v.natAbs := by omega
      simp [List.sum_append, q21, Nat.cast_sub hd, hV, hS]
      ring
  · have hsn : s < 0 := lt_of_not_ge hp
    refine ⟨q19 [s] (u.natAbs - 1) ++ q19 [u] s.natAbs, ?_, ?_⟩
    · simp only [List.mem_append, or_imp, forall_and]
      exact ⟨q22 (by simpa using hs) _, q22 (by simpa using hu) _⟩
    · have hU : (u.natAbs : ℤ) = u := by rw [← Int.abs_eq_natAbs, abs_of_pos hu']
      have hS : (s.natAbs : ℤ) = -s := by rw [← Int.abs_eq_natAbs, abs_of_neg hsn]
      have hd : 1 ≤ u.natAbs := by omega
      simp [List.sum_append, q21, Nat.cast_sub hd, hU, hS]
      ring

private theorem q24 {S : Set ℤ} {u v : ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (hu' : 0 < u) (hv' : v < 0)
    {L : List ℤ} (hL : ∀ s ∈ L, s ∈ S) :
    ∃ R : List ℤ, (∀ s ∈ R, s ∈ S) ∧ R.sum = -L.sum := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨P, hP, he⟩ := q23 hu hv hu' hv' (hL a (by simp))
    obtain ⟨Q, hQ, hf⟩ := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
    refine ⟨P ++ Q, ?_, ?_⟩
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hP hQ
    · simp [he, hf]
      ring

private theorem q25 {L : List ℤ} (h : ∀ s ∈ L, Odd s) :
    L.sum % 2 = (L.length : ℤ) % 2 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := Int.odd_iff.mp (h a (by simp))
    have hb := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem q26 {S : Set ℤ} {u v e o : ℤ}
    (hu : u ∈ S) (hv : v ∈ S) (he : e ∈ S) (ho : o ∈ S)
    (hu' : 0 < u) (hv' : v < 0) (he' : Even e) (ho' : Odd o) :
    ∃ L : List ℤ, (∀ s ∈ L, s ∈ S) ∧ L.sum = 0 ∧ Odd L.length := by
  have aux : ∀ {a b : ℤ}, a ∈ S → b ∈ S → 0 < a → b < 0 →
      a % 2 ≠ b % 2 → ∃ L : List ℤ, (∀ s ∈ L, s ∈ S) ∧ L.sum = 0 ∧ Odd L.length := by
    intro a b ha hb hap hbn hpar
    refine ⟨q19 [a] b.natAbs ++ q19 [b] a.natAbs, ?_, ?_, ?_⟩
    · simp only [List.mem_append, or_imp, forall_and]
      exact ⟨q22 (by simpa using ha) _, q22 (by simpa using hb) _⟩
    · simp only [List.sum_append, q21, List.sum_cons, List.sum_nil, add_zero]
      have hB : (b.natAbs : ℤ) = -b := by rw [← Int.abs_eq_natAbs, abs_of_neg hbn]
      have hA : (a.natAbs : ℤ) = a := by rw [← Int.abs_eq_natAbs, abs_of_pos hap]
      rw [hA, hB]
      ring
    · simp only [List.length_append, q20, List.length_singleton, mul_one, Nat.odd_iff]
      have hB : (b.natAbs : ℤ) = -b := by rw [← Int.abs_eq_natAbs, abs_of_neg hbn]
      have hA : (a.natAbs : ℤ) = a := by rw [← Int.abs_eq_natAbs, abs_of_pos hap]
      omega
  have hom := Int.odd_iff.mp ho'
  have hem : e % 2 = 0 := Int.not_odd_iff.mp (Int.not_odd_iff_even.mpr he')
  by_cases hz : e = 0
  · subst e
    exact ⟨[0], by simpa, by simp, by decide⟩
  have hoz : o ≠ 0 := by omega
  by_cases ep : 0 < e
  · by_cases op : 0 < o
    · by_cases hp : v % 2 = 0
      · exact aux ho hv op hv' (by omega)
      · exact aux he hv ep hv' (by omega)
    · exact aux he ho ep (by omega) (by omega)
  · by_cases op : 0 < o
    · exact aux ho he op (by omega) (by omega)
    · by_cases hp : u % 2 = 0
      · exact aux hu ho hu' (by omega) (by omega)
      · exact aux hu he hu' (by omega) (by omega)

private theorem q27 {S : Set ℤ} (h : q0 S) (hc : ¬q15 S)
    {u v : ℤ} (hu : u ∈ S) (hv : v ∈ S) (hu' : 0 < u) (hv' : v < 0) : False := by
  obtain ⟨P, Q, hP, hQ, he⟩ := q18 hc (-1)
  obtain ⟨R, hR, hf⟩ := q24 hu hv hu' hv' hQ
  let L := P ++ R
  have hL : ∀ s ∈ L, s ∈ S := by
    simpa only [L, List.mem_append, or_imp, forall_and] using And.intro hP hR
  have hLs : L.sum = -1 := by simp [L, hf, ← sub_eq_add_neg, he]
  have finish : ∀ (T : List ℤ), (∀ s ∈ T, s ∈ S) → T.sum = -1 → Odd T.length → False := by
    intro T hT he ho
    have : NeZero T.length := ⟨by have := Nat.odd_iff.mp ho; omega⟩
    obtain ⟨A, ha, hd, hA, hs⟩ := q13 T hT ho
    refine q7 h A ha hd hA ?_
    intro i
    simp [hs i, he]
  by_cases hl : Odd L.length
  · exact finish L hL hLs hl
  · have heven : ∃ e ∈ S, Even e := by
      by_contra! he
      have hh := q25 (fun s hs => Int.not_even_iff_odd.mp (he s (hL s hs)))
      have hm := Nat.not_odd_iff.mp hl
      omega
    obtain ⟨e, he, he'⟩ := heven
    obtain ⟨o, ho, ho'⟩ := q16 hc Nat.prime_two
    have ho'' : Odd o := Int.not_even_iff_odd.mp (fun hh => ho' (even_iff_two_dvd.mp hh))
    obtain ⟨T, hT, hTs, hTo⟩ := q26 hu hv he ho hu' hv' he' ho''
    apply finish (L ++ T)
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hL hT
    · simp [hLs, hTs]
    · have hm := Nat.not_odd_iff.mp hl
      have hn := Nat.odd_iff.mp hTo
      simp only [List.length_append, Nat.odd_iff]
      omega

private theorem q28 {σ x : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ σ * x) : (x.natAbs : ℤ) = σ * x := by
  rw [← Int.abs_eq_natAbs]
  rcases hσ with rfl | rfl
  · simpa using abs_of_nonneg (show 0 ≤ x by simpa using hx)
  · simpa using abs_of_nonpos (show x ≤ 0 by simpa using hx)

private theorem q29 {S : Set ℤ} (hc : ¬q15 S) {x σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hx : 0 < σ * x) :
    ∃ (L : List ℤ) (k : ℤ), (∀ s ∈ L, s ∈ S) ∧ 1 + L.sum = k * x ∧
      Even (((x.natAbs : ℤ) - 1) * (k - (L.length : ℤ) - 1)) := by
  obtain ⟨P, Q, hP, hQ, he⟩ := q18 hc (-1)
  let b := x.natAbs
  have hb : (b : ℤ) = σ * x := q28 hσ hx.le
  have hb1 : 1 ≤ b := by omega
  let L := P ++ q19 Q (b - 1)
  let k := σ * Q.sum
  have hL : ∀ s ∈ L, s ∈ S := by
    simpa only [L, List.mem_append, or_imp, forall_and] using
      And.intro hP (q22 hQ (b - 1))
  have hLsum : 1 + L.sum = k * x := by
    dsimp [L, k]
    rw [List.sum_append, q21, Nat.cast_sub hb1, Nat.cast_one]
    rw [hb]
    linear_combination he
  by_cases hEven : Even (((b : ℤ) - 1) * (k - (L.length : ℤ) - 1))
  · exact ⟨L, k, hL, hLsum, hEven⟩
  obtain ⟨o, ho, hod⟩ := q16 hc Nat.prime_two
  have hoo : o % 2 = 1 := Int.odd_iff.mp
    (Int.not_even_iff_odd.mp (fun hh => hod (even_iff_two_dvd.mp hh)))
  have hb0 : (b : ℤ) % 2 = 0 := by
    have he' : (((b : ℤ) - 1) * (k - (L.length : ℤ) - 1)) % 2 = 1 :=
      Int.odd_iff.mp (Int.not_even_iff_odd.mp hEven)
    rw [Int.mul_emod] at he'
    by_contra hh
    have hz : ((b : ℤ) - 1) % 2 = 0 := by omega
    simp [hz] at he'
  refine ⟨L ++ q19 [o] b, k + σ * o, ?_, ?_, ?_⟩
  · simpa only [List.mem_append, or_imp, forall_and] using
      And.intro hL (q22 (S := S) (L := [o]) (by simpa) b)
  · simp only [List.sum_append, q21, List.sum_cons, List.sum_nil, add_zero]
    rw [hb]
    linear_combination hLsum
  · simp only [List.length_append, q20, List.length_singleton, mul_one, Nat.cast_add]
    apply Int.not_odd_iff_even.mp
    apply Int.not_odd_iff.mpr
    have he' : (((b : ℤ) - 1) * (k - (L.length : ℤ) - 1)) % 2 = 1 :=
      Int.odd_iff.mp (Int.not_even_iff_odd.mp hEven)
    have hB : ((b : ℤ) - 1) % 2 = 1 := by omega
    rw [Int.mul_emod, hB, one_mul, Int.emod_emod] at he' ⊢
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_mul, Int.reduceNeg] <;> omega

private theorem q30 {S : Set ℤ} (h : q0 S)
    {σ x y : ℤ} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ S) (hy : y ∈ S)
    (hpos : 2 ≤ σ * x) (hstep : σ * y = σ * x + 1) : False := by
  let n := (σ * y - σ).toNat
  have hn : (n : ℤ) = σ * y - σ := by
    apply Int.toNat_of_nonneg
    rcases hσ with rfl | rfl <;> norm_num at * <;> omega
  have hn' : 0 < n := by
    rcases hσ with rfl | rfl <;> norm_num at * <;> omega
  have : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  have he : 1 + ((n : ℤ) - 1) * y = (n : ℤ) * x := by
    have hd : y - x = σ := by rcases hσ with rfl | rfl <;> norm_num at * <;> omega
    rcases hσ with rfl | rfl <;> norm_num at hn hd ⊢ <;> nlinarith
  have hne : (n : ℤ) * x ≠ 0 := by
    apply mul_ne_zero
    · omega
    · intro hz
      rw [hz, mul_zero] at hpos
      omega
  let A : Matrix (Fin n) (Fin n) ℤ := q2 y
  apply q14 h A A x ((n : ℤ) * x) ((n : ℤ) * x) hx
    (q3 y) (q4 y)
    (fun i j hij => by simpa only [A, q5 _ hij] using hy)
    (q3 y) (q4 y)
    (fun i j hij => by simpa only [A, q5 _ hij] using hy)
  · intro i
    simpa [A, Fintype.card_fin] using (q6 y i).trans
      (by simpa using he)
  · intro i
    simpa [A, Fintype.card_fin] using (q6 y i).trans
      (by simpa using he)
  · simp
    ring
  · simpa using hne

private theorem q31 {S : Set ℤ} (h : q0 S)
    (hc : ¬q15 S) {σ x y : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ S) (hy : y ∈ S) (hpos : 2 ≤ σ * x)
    (hgap : (σ * x - 1) * (σ * y - σ * x) > σ * x) : False := by
  let b := x.natAbs
  have hb : (b : ℤ) = σ * x := q28 hσ (by omega)
  have hb' : 2 ≤ b := by omega
  obtain ⟨L, k, hL, hs, hEven⟩ := q29 hc hσ (show 0 < σ * x by omega)
  let G : ℤ := ((b : ℤ) - 1) * (σ * y - (b : ℤ)) - (b : ℤ)
  have hG : 1 ≤ G := by dsimp [G]; rw [hb]; omega
  let X : ℤ := ((b : ℤ) - 1) * (k - (L.length : ℤ) - 1) - (L.length : ℤ) - 1
  let t := X.natAbs + 1
  have ht : -(t : ℤ) < X := by
    dsimp [t]
    rw [← Int.abs_eq_natAbs]
    have := neg_abs_le X
    omega
  let T := L ++ q19 [y] (2 * b * t)
  let k' := k + 2 * (t : ℤ) * σ * y
  let D := k' - (T.length : ℤ) - 1
  let N := ((b : ℤ) - 1) * D
  have hT : ∀ s ∈ T, s ∈ S := by
    simpa only [T, List.mem_append, or_imp, forall_and] using
      And.intro hL (q22 (S := S) (L := [y]) (by simpa) (2 * b * t))
  have hs' : 1 + T.sum = k' * x := by
    dsimp [T, k']
    simp only [List.sum_append, q21, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [hb]
    linear_combination hs
  have htlen : (T.length : ℤ) = (L.length : ℤ) + 2 * (b : ℤ) * (t : ℤ) := by
    simp [T, q20]
  have hD : D = (k - (L.length : ℤ) - 1) + 2 * (t : ℤ) * (σ * y - (b : ℤ)) := by
    dsimp [D, k']
    rw [htlen]
    ring
  have hresize : N - (T.length : ℤ) - 1 = X + 2 * (t : ℤ) * G := by
    dsimp [N, X, G]
    rw [hD, htlen]
    ring
  have hn : 0 ≤ N - (T.length : ℤ) - 1 := by
    rw [hresize]
    have hh := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * (t : ℤ) by positivity)
    nlinarith
  have hNE : Even N := by
    obtain ⟨q, hq⟩ := hEven
    refine ⟨q + ((b : ℤ) - 1) * (t : ℤ) * (σ * y - (b : ℤ)), ?_⟩
    dsimp [N]
    rw [hD]
    linear_combination hq
  let n₀ := (N - (T.length : ℤ) - 1).toNat
  let U := T ++ q19 [x] n₀
  have hn₀ : (n₀ : ℤ) = N - (T.length : ℤ) - 1 := Int.toNat_of_nonneg hn
  have hlen : (U.length : ℤ) + 1 = N := by
    simp [U, q20, hn₀]
    ring
  have hU : ∀ s ∈ U, s ∈ S := by
    simpa only [U, List.mem_append, or_imp, forall_and] using
      And.intro hT (q22 (S := S) (L := [x]) (by simpa) n₀)
  have hUodd : Odd U.length := by
    rcases hNE with ⟨m, hm⟩
    rw [Nat.odd_iff]
    omega
  have : NeZero U.length := ⟨by have := Nat.odd_iff.mp hUodd; omega⟩
  obtain ⟨A, ha, hdiag, hoff, hr⟩ := q13 U hU hUodd
  let m := ((b : ℤ) - σ).toNat
  have hm : (m : ℤ) = (b : ℤ) - σ := by
    apply Int.toNat_of_nonneg
    rcases hσ with rfl | rfl <;> omega
  have hM : 0 < m := by
    rcases hσ with rfl | rfl <;> omega
  let C : Matrix (Fin m) (Fin m) ℤ := q2 x
  have hBottom : 1 + ((m : ℤ) - 1) * x = ((b : ℤ) - 1) * (x - 1) := by
    rw [hm, hb]
    rcases hσ with rfl | rfl <;> ring
  have hTop : 1 + U.sum = x * (N + D) := by
    simp only [U, List.sum_append, q21, List.sum_cons, List.sum_nil, add_zero]
    rw [hn₀]
    dsimp [D]
    linear_combination hs'
  apply q14 h A C x (1 + U.sum) (1 + ((m : ℤ) - 1) * x) hx
    ha hdiag hoff (q3 x) (q4 x)
    (fun i j hij => by simpa only [C, q5 _ hij] using hx) hr
  · intro i
    simpa [C] using q6 x i
  · simp only [Fintype.card_option, ZMod.card, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [hTop, hlen]
    dsimp [N]
    linear_combination x * D * hBottom
  · simp only [Fintype.card_fin]
    apply mul_ne_zero (by omega)
    intro e
    rw [e, mul_zero] at hpos
    omega

private theorem q32 {S : Set ℤ} (h : q0 S)
    (hc : ¬q15 S) (h₁ : 1 ∉ S) (hnegone : -1 ∉ S)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hn : ∀ z ∈ S, 0 ≤ σ * z) : False := by
  classical
  have exists_n : ∃ b : ℕ, ∃ x ∈ S, x ≠ 0 ∧ x.natAbs = b := by
    obtain ⟨x, hx, hd⟩ := q16 hc Nat.prime_two
    exact ⟨x.natAbs, x, hx, by intro e; exact hd (e.symm ▸ dvd_zero _), rfl⟩
  obtain ⟨x, hx, hx₀, hxb⟩ := Nat.find_spec exists_n
  have hx1 : x ≠ 1 := fun e => h₁ (e ▸ hx)
  have hx2 : x ≠ -1 := fun e => hnegone (e ▸ hx)
  have hbx : (x.natAbs : ℤ) = σ * x := q28 hσ (hn x hx)
  have hxpos : 2 ≤ σ * x := by
    rcases hσ with rfl | rfl <;> norm_num at * <;> omega
  obtain ⟨p, hp, hpX⟩ := Nat.exists_prime_and_dvd (n := x.natAbs) (by omega)
  obtain ⟨y, hy, hpY⟩ := q16 hc hp
  have hy₀ : y ≠ 0 := fun e => hpY (e.symm ▸ dvd_zero _)
  have hby : (y.natAbs : ℤ) = σ * y := q28 hσ (hn y hy)
  have hmin : x.natAbs ≤ y.natAbs := hxb ▸ Nat.find_min' exists_n ⟨y, hy, hy₀, rfl⟩
  have hne : y ≠ x := by
    intro e
    subst y
    apply hpY
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have hlt : σ * x < σ * y := by
    rcases hσ with rfl | rfl <;> norm_num at * <;> omega
  by_cases hgap : σ * y = σ * x + 1
  · exact q30 h hσ hx hy hxpos hgap
  apply q31 h hc hσ hx hy hxpos
  by_cases hb2 : x.natAbs = 2
  · have hp2 : p = 2 := by
      rw [hb2] at hpX
      exact le_antisymm (Nat.le_of_dvd (by decide) hpX) hp.two_le
    have hoy : (σ * y) % 2 = 1 := by
      subst p
      have ho : y % 2 = 1 := by
        apply Int.odd_iff.mp
        exact Int.not_even_iff_odd.mp (fun h => hpY (even_iff_two_dvd.mp h))
      rcases hσ with rfl | rfl <;> norm_num at * <;> omega
    have heX : σ * x = 2 := by omega
    rw [heX]
    norm_num
    omega
  · have hp3 : 3 ≤ σ * x := by omega
    have hDy : 2 ≤ σ * y - σ * x := by omega
    have hL := mul_le_mul_of_nonneg_left hDy (show 0 ≤ σ * x - 1 by omega)
    linarith

private theorem q33 {S : Set ℤ} (h : q0 S) : -1 ∉ S := by
  intro hx
  let A : Matrix (Fin 2) (Fin 2) ℤ := q2 (-1)
  refine q7 h A (q3 _) (q4 _)
    (fun i j hi => by simpa only [A, q5 _ hi] using hx) ?_
  intro i
  change (∑ j, q2 (-1) i j) = 0
  rw [q6]
  norm_num

private theorem q34 {S : Set ℤ} (h1 : 1 ∉ S) (h : q0 S) : q15 S := by
  by_contra hc
  by_cases hp : ∃ u ∈ S, 0 < u
  · by_cases hn : ∃ v ∈ S, v < 0
    · obtain ⟨u, hu, hu'⟩ := hp
      obtain ⟨v, hv, hv'⟩ := hn
      exact q27 h hc hu hv hu' hv'
    · apply q32 h hc h1 (q33 h) (σ := 1) (Or.inl rfl)
      intro z hz
      rw [one_mul]
      exact le_of_not_gt fun hz' => hn ⟨z, hz, hz'⟩
  · apply q32 h hc h1 (q33 h) (σ := -1) (Or.inr rfl)
    intro z hz
    rw [neg_mul, one_mul, neg_nonneg]
    exact le_of_not_gt fun hz' => hp ⟨z, hz, hz'⟩
end MO376135

theorem OMA.solution : type_of% @OMA.S_mo_376135.main := by
  intro S h₁ h
  exact MO376135.q34 h₁ (fun n A hsym hdiag hoff => h n A ⟨hsym, hdiag, hoff⟩)
