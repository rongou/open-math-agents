import OMAStatements.S_opg_circular_flow_number_of_regular_class_1_graphs
import Mathlib

/-!
# A counterexample to the class 1 circular-flow bound

This formalizes the p = 3 case from Mattiolo and Steffen, q1 colorings and
circular flows on z17 graphs, arXiv:2001.02484, Section 3.
The obstruction to a modulo-seven orientation follows Han, Li, Wu, and Zhang,
Counterexamples to Jaeger’s Circular Flow Conjecture, JCTB 131 (2018), Section 3.
-/

noncomputable section

namespace CircularFlowCounterexample

open Finset

/-- An integer assignment of objects to allowed recipients with prescribed counts exists
when there is a fractional assignment with those counts. -/
private theorem z19 {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (allowed : E → V → Prop) (mass : E → V → ℝ) (cap : V → ℕ)
    (hnonneg : ∀ e v, 0 ≤ mass e v)
    (hallowed : ∀ e v, ¬ allowed e v → mass e v = 0)
    (hrow : ∀ e, (∑ v, mass e v) = 1)
    (hcol : ∀ v, (∑ e, mass e v) = cap v) :
    ∃ a : E → V, (∀ e, allowed e (a e)) ∧
      ∀ v, (∑ e, if a e = v then (1 : ℤ) else 0) = cap v := by
  classical
  let Slot := Σ v : V, Fin (cap v)
  let T (e : E) : Finset Slot := univ.filter fun s => allowed e s.1
  have hall (I : Finset E) : I.card ≤ (I.biUnion T).card := by
    let N : Finset V := univ.filter fun v => ∃ e ∈ I, allowed e v
    have hslots : I.biUnion T = N.sigma (fun v => (univ : Finset (Fin (cap v)))) := by
      ext s
      rw [Finset.mem_sigma]
      simp [T, N]
    have hrow' (e : E) (he : e ∈ I) : (∑ v ∈ N, mass e v) = 1 := by
      rw [← hrow e]
      apply sum_subset (subset_univ _)
      intro v _ hv
      exact hallowed e v (fun h => hv (mem_filter.mpr ⟨mem_univ _, e, he, h⟩))
    have hreal : (I.card : ℝ) ≤ ∑ v ∈ N, (cap v : ℝ) := by
      calc
        (I.card : ℝ) = ∑ e ∈ I, ∑ v ∈ N, mass e v := by
          rw [sum_congr rfl (fun e he => hrow' e he)]
          simp
        _ = ∑ v ∈ N, ∑ e ∈ I, mass e v := sum_comm
        _ ≤ ∑ v ∈ N, ∑ e, mass e v :=
          sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg (subset_univ I)
            (fun e _ _ => hnonneg e v)
        _ = _ := by simp only [hcol]
    rw [hslots, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast hreal
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  have htotal : (Fintype.card E : ℝ) = ∑ v, (cap v : ℝ) := by
    calc
      _ = ∑ e : E, ∑ v : V, mass e v := by simp [hrow]
      _ = ∑ v : V, ∑ e : E, mass e v := sum_comm
      _ = _ := by simp only [hcol]
  have hcard : Fintype.card E = Fintype.card Slot := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using
      (by exact_mod_cast htotal : Fintype.card E = ∑ v, cap v)
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨hf, hcard⟩)
  refine ⟨fun e => (f e).1, fun e => (mem_filter.mp (hmem e)).2, fun v => ?_⟩
  calc
    (∑ e, if (f e).1 = v then (1 : ℤ) else 0) =
        ∑ s : Slot, if s.1 = v then (1 : ℤ) else 0 := g.sum_comp (fun s => if s.1 = v then 1 else 0)
    _ = cap v := by
      rw [Fintype.sum_sigma]
      have hsum (x : V) : (∑ _ : Fin (cap x), if x = v then (1 : ℤ) else 0) =
          if x = v then (cap x : ℤ) else 0 := by
        by_cases h : x = v <;> simp [h]
      simp_rw [hsum]
      simp

/-- Divergence with the given orientation of the edges. -/
def z4 {R V E : Type*} [AddCommGroup R] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (flow : E → R) (v : V) : R :=
  (∑ e, if src e = v then flow e else 0) -
    ∑ e, if tgt e = v then flow e else 0

private theorem z15 {R V E : Type*} [AddCommGroup R] [Fintype E] [DecidableEq V]
    (s t : E → V) (f g : E → R) (v : V) :
    z4 s t (fun e => f e + g e) v = z4 s t f v + z4 s t g v := by
  unfold z4
  have h (u : E → V) (e : E) :
      (if u e = v then f e + g e else 0) =
        (if u e = v then f e else 0) + (if u e = v then g e else 0) := by split <;> simp
  simp only [h, sum_add_distrib]
  abel

private theorem z22 {V E : Type*} [Fintype E] [DecidableEq V]
    (s t : E → V) (f : E → ℤ) (v : V) :
    z4 s t (fun e => (f e : ℝ)) v = ((z4 s t f v : ℤ) : ℝ) := by
  unfold z4
  push_cast
  rfl

set_option maxHeartbeats 900000 in
/-- Round a circulation satisfying integral unit-width edge bounds to an integral circulation. -/
theorem q18 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (s t : E → V) (hne : ∀ e, s e ≠ t e) (lo : E → ℤ) (w : E → ℝ)
    (hbound : ∀ e, (lo e : ℝ) ≤ w e ∧ w e ≤ (lo e : ℝ) + 1)
    (hdiv : ∀ v, z4 s t w v = 0) :
    ∃ z : E → ℤ, (∀ e, z e = lo e ∨ z e = lo e + 1) ∧
      ∀ v, z4 s t z v = 0 := by
  classical
  let frac (e : E) := w e - lo e
  have hfrac (e : E) : 0 ≤ frac e ∧ frac e ≤ 1 := by
    have hh := hbound e
    constructor <;> dsimp [frac] <;> linarith [hh.1, hh.2]
  let mass (e : E) (v : V) :=
    (if s e = v then 1 - frac e else 0) + (if t e = v then frac e else 0)
  let raw (v : V) : ℤ := (∑ e, if s e = v then (1 : ℤ) else 0) + z4 s t lo v
  have hmass (e : E) (v : V) : 0 ≤ mass e v := by
    dsimp [mass]
    have hh := hfrac e
    split_ifs <;> linarith [hh.1, hh.2]
  have hrow (e : E) : (∑ v, mass e v) = 1 := by simp [mass, sum_add_distrib]
  have hraw (v : V) : (∑ e, mass e v) = raw v := by
    have hsplit : (fun e => (lo e : ℝ) + frac e) = w := by funext e; dsimp [frac]; ring
    have hf := z15 s t (fun e => (lo e : ℝ)) frac v
    rw [hsplit, hdiv v, z22] at hf
    have hm (e : E) : mass e v = (if s e = v then 1 else 0) -
        ((if s e = v then frac e else 0) - (if t e = v then frac e else 0)) := by
      dsimp [mass]
      split_ifs <;> ring
    simp_rw [hm]
    rw [sum_sub_distrib, sum_sub_distrib]
    change (∑ e, if s e = v then (1 : ℝ) else 0) - z4 s t frac v = (raw v : ℝ)
    unfold raw
    push_cast
    linarith
  have hraw_pos (v : V) : 0 ≤ raw v := by
    have h := sum_nonneg (s := (univ : Finset E)) fun e _ => hmass e v
    rw [hraw v] at h
    exact_mod_cast h
  let cap (v : V) := (raw v).toNat
  have hcap (v : V) : (cap v : ℤ) = raw v := Int.toNat_of_nonneg (hraw_pos v)
  obtain ⟨f, hallowed, hcount⟩ := z19 (fun e v => s e = v ∨ t e = v)
    mass cap hmass (fun e v h => by
      push Not at h
      simp [mass, h.1, h.2]) hrow
    (fun v => by rw [hraw v, ← hcap v]; norm_num)
  let up (e : E) : ℤ := if f e = t e then 1 else 0
  refine ⟨fun e => lo e + up e, fun e => by by_cases h : f e = t e <;> simp [up, h], ?_⟩
  intro v
  have hentry (e : E) : (if f e = v then (1 : ℤ) else 0) =
      (if s e = v then 1 else 0) -
      ((if s e = v then up e else 0) - (if t e = v then up e else 0)) := by
    rcases hallowed e with hh | hh
    · simp [← hh, up, hne e]
    · by_cases hv : t e = v
      · have hs : s e ≠ v := fun he => hne e (he.trans hv.symm)
        simp [← hh, up, hv, hs]
      · by_cases hs : s e = v <;> simp [← hh, up, hv, hs]
  have hc := hcount v
  simp_rw [hentry, sum_sub_distrib] at hc
  change (∑ e, if s e = v then (1 : ℤ) else 0) - z4 s t up v = (cap v : ℤ) at hc
  rw [hcap] at hc
  dsimp [raw] at hc
  rw [z15]
  omega



def z1 {R V E : Type*} [AddCommGroup R] [Fintype E] [DecidableEq V]
    (s t : E → V) (f : E → R) (v : V) : R :=
  ∑ e, ((if s e = v then f e else 0) - (if t e = v then f e else 0))

def v9 {V E : Type*} [Fintype E] [DecidableEq V] (s t : E → V) (v : V) : ℕ :=
  (univ.filter fun e => s e = v ∨ t e = v).card

private theorem z12 {R V E : Type*} [AddCommGroup R] [Fintype V] [Fintype E]
    [DecidableEq V] (s t : E → V) (f : E → R) :
    (∑ v, z1 s t f v) = 0 := by
  unfold z1
  rw [sum_comm]
  simp [sum_sub_distrib]

private theorem z25 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (s t : E → V) (f : E → ℤ) (hf : ∀ e, f e = 1 ∨ f e = -1) (S : Finset V) :
    (∑ v ∈ S, z1 s t f v) ≤
      ((univ.filter fun e => (s e ∈ S ∧ t e ∉ S) ∨ (t e ∈ S ∧ s e ∉ S)).card : ℤ) := by
  classical
  unfold z1
  rw [sum_comm]
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_le_sum
  intro e _
  rw [sum_sub_distrib]
  have hsum (v : V) : (∑ x ∈ S, if v = x then f e else 0) =
      if v ∈ S then f e else 0 := by simp
  rw [hsum, hsum]
  rcases hf e with he | he <;> by_cases hs : s e ∈ S <;> by_cases ht : t e ∈ S <;>
    simp [he, hs, ht]

private theorem q22 {V E : Type*} [Fintype E] [DecidableEq V]
    (s t : E → V) (hne : ∀ e, s e ≠ t e) (f : E → ℤ)
    (hf : ∀ e, f e = 1 ∨ f e = -1) (v : V) :
    ∃ n : ℕ, n ≤ v9 s t v ∧ z1 s t f v = 2 * (n : ℤ) - v9 s t v := by
  classical
  let P := univ.filter fun e => (s e = v ∧ f e = 1) ∨ (t e = v ∧ f e = -1)
  let D := univ.filter fun e => s e = v ∨ t e = v
  have hPD : P ⊆ D := by
    intro e he
    rcases (mem_filter.mp he).2 with h | h
    · exact mem_filter.mpr ⟨mem_univ _, Or.inl h.1⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inr h.1⟩
  refine ⟨P.card, card_le_card hPD, ?_⟩
  change z1 s t f v = 2 * (P.card : ℤ) - D.card
  unfold z1 P D
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rcases hf e with he | he
  all_goals
    by_cases hs : s e = v
    · have ht : t e ≠ v := fun ht => hne e (hs.trans ht.symm)
      simp [he, hs, ht]
    · by_cases ht : t e = v <;> simp [he, hs, ht]

private theorem v19 {V E : Type*} [Fintype E] [DecidableEq V]
    (s t : E → V) (hne : ∀ e, s e ≠ t e) (f : E → ℤ)
    (hf : ∀ e, f e = 1 ∨ f e = -1) (v : V)
    (hd : v9 s t v = 11 ∨ v9 s t v = 13)
    (hm : ((z1 s t f v : ℤ) : ZMod 7) = 0) :
    z1 s t f v = 7 ∨ z1 s t f v = -7 := by
  obtain ⟨k, hk, hb⟩ := q22 s t hne f hf v
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hm
  omega

abbrev q2 := Fin 12
abbrev q25 := Fin 2 × Fin 3
abbrev z9 := {p : q2 × q2 // p.1 < p.2}
abbrev q7 := z9 ⊕ q25

def v7 (b : Fin 2) (i : Fin 3) : q2 :=
  ⟨3 + 3 * b.val + i.val, by omega⟩

def z3 : q7 → q2
  | .inl p => p.val.1
  | .inr (b, i) => v7 b i

def v3 : q7 → q2
  | .inl p => p.val.2
  | .inr (b, i) => v7 b (i + 1)

/-- The additional triangles account for exactly the vertices of v9 thirteen. -/
theorem z24 (v : q2) :
    v9 z3 v3 v = 11 ∨ v9 z3 v3 v = 13 := by
  revert v
  decide

theorem v15 : ∀ e, z3 e ≠ v3 e := by decide

def q11 (b : q2 → Bool) (e : q7) : Bool :=
  b (z3 e) != b (v3 e)

private theorem q24 (b : q2 → Bool) :
    (univ.filter fun e => q11 b e = true).card ≤ 40 := by
  classical
  let S : Finset q2 := univ.filter fun v => b v = true
  let T : Finset q2 := univ \ S
  let U : Finset z9 := univ.filter fun e => b e.val.1 ≠ b e.val.2
  let send (e : z9) : q2 × q2 :=
    if b e.val.1 then e.val else e.val.swap
  have hsend : U.card ≤ (S ×ˢ T).card := by
    apply card_le_card_of_injOn send
    · intro e he
      have hn := (mem_filter.mp he).2
      simp only [send, S, T]
      cases hs : b e.val.1 <;> cases ht : b e.val.2 <;> simp_all
    · intro e _ f _ h
      have he := e.property
      have hf := f.property
      apply Subtype.ext
      cases hs : b e.val.1 <;> cases ht : b f.val.1 <;>
        simp only [send, hs, ht, Bool.false_eq_true, ↓reduceIte] at h
      · simpa only [Prod.swap_inj] using h
      · have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        dsimp at h₁ h₂
        rw [← h₁, ← h₂] at hf
        exact (not_lt_of_gt he hf).elim
      · have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        dsimp at h₁ h₂
        rw [h₁, h₂] at he
        exact (not_lt_of_gt hf he).elim
      · exact h
  have hST : T.card + S.card = 12 := by
    simpa [T] using card_sdiff_add_card_eq_card (subset_univ S)
  have hpart : S.card * T.card ≤ 36 := by
    have h := sq_nonneg ((S.card : ℤ) - 6)
    have hS : (S.card : ℤ) + (T.card : ℤ) = 12 := by exact_mod_cast ((add_comm S.card T.card).trans hST)
    have hle : (S.card : ℤ) * (T.card : ℤ) ≤ 36 := by nlinarith
    exact_mod_cast hle
  have hU : U.card ≤ 36 := hsend.trans (by rw [card_product]; exact hpart)
  have htriPair (x y z : Bool) :
      (if x ≠ y then (1 : ℕ) else 0) + (if y ≠ z then 1 else 0) +
        (if z ≠ x then 1 else 0) ≤ 2 := by revert x y z; decide
  have htri (i : Fin 2) : (∑ j : Fin 3,
      if b (v7 i j) ≠ b (v7 i (j + 1)) then (1 : ℕ) else 0) ≤ 2 := by
    rw [Fin.sum_univ_three]
    exact htriPair _ _ _
  have hv : (univ.filter fun e => q11 b e = true).card =
      U.card + ∑ i : Fin 2, ∑ j : Fin 3,
        if b (v7 i j) ≠ b (v7 i (j + 1)) then 1 else 0 := by
    simp only [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, U,
      q11, bne_iff_ne, z3, v3]
  rw [hv]
  have ht : (∑ i : Fin 2, ∑ j : Fin 3,
      if b (v7 i j) ≠ b (v7 i (j + 1)) then (1 : ℕ) else 0) ≤ 4 := by
    calc
      _ ≤ ∑ _ : Fin 2, (2 : ℕ) := sum_le_sum fun i _ => htri i
      _ = _ := by decide
  omega

set_option maxHeartbeats 900000 in
theorem v18 (f : q7 → ℤ)
    (hf : ∀ e, f e = 1 ∨ f e = -1) :
    ¬ (∀ v, ((z1 z3 v3 f v : ℤ) : ZMod 7) = 0) := by
  intro h
  classical
  let B (v : q2) := z1 z3 v3 f v
  let S : Finset q2 := univ.filter fun v => B v = 7
  have hbal (v : q2) : B v = 7 ∨ B v = -7 :=
    v19 _ _ v15 _ hf v (z24 v) (h v)
  have hcount : (S.card : ℤ) = 6 := by
    have htotal := z12 z3 v3 f
    have hb (v : q2) : B v = 14 * (if B v = 7 then 1 else 0) - 7 := by
      rcases hbal v with h₁ | h₁ <;> simp [h₁]
    change (∑ v, B v) = 0 at htotal
    rw [show (∑ v, B v) = ∑ v, (14 * (if B v = 7 then 1 else 0) - 7) from
      sum_congr rfl fun v _ => hb v, sum_sub_distrib, ← mul_sum] at htotal
    have he : (∑ v : q2, if B v = 7 then (1 : ℤ) else 0) = S.card := by
      simp only [S, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [he] at htotal
    norm_num at htotal
    omega
  have hcut := z25 z3 v3 f hf S
  have hs : (∑ v ∈ S, B v) = 42 := by
    calc
      _ = ∑ _ ∈ S, (7 : ℤ) := sum_congr rfl fun v hv => (mem_filter.mp hv).2
      _ = _ := by simp [hcount]
  let b (v : q2) := decide (v ∈ S)
  have hrel (e : q7) :
      ((z3 e ∈ S ∧ v3 e ∉ S) ∨ (v3 e ∈ S ∧ z3 e ∉ S)) ↔
        q11 b e = true := by
    by_cases h₁ : z3 e ∈ S <;> by_cases h₂ : v3 e ∈ S <;>
      simp [q11, b, h₁, h₂]
  simp_rw [hrel] at hcut
  change (∑ v ∈ S, B v) ≤ _ at hcut
  rw [hs] at hcut
  have hc := q24 b
  omega



/-- The sum of signs has the same parity as the number of signs. -/
private theorem v17 {I : Type*} [Fintype I] (f : I → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∃ k : ℕ, k ≤ Fintype.card I ∧ (∑ i, f i) = 2 * (k : ℤ) - Fintype.card I := by
  classical
  let S : Finset I := univ.filter fun i => f i = 1
  refine ⟨S.card, card_le_univ _, ?_⟩
  have hs (i : I) : f i = 2 * (if f i = 1 then (1 : ℤ) else 0) - 1 := by
    rcases hf i with h | h <;> simp [h]
  rw [show (∑ i, f i) = ∑ i, (2 * (if f i = 1 then (1 : ℤ) else 0) - 1) from
    sum_congr rfl fun i _ => hs i, sum_sub_distrib, ← mul_sum]
  have he : (∑ i, if f i = 1 then (1 : ℤ) else 0) = S.card := by
    simp only [S, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [he]
  simp

private theorem v16 (a : ℤ) (p : Fin 6 → ℤ)
    (ha : a = 1 ∨ a = -1) (hp : ∀ i, p i = 1 ∨ p i = -1)
    (hz : (a : ZMod 7) + ∑ i, (p i : ZMod 7) = 0) (i : Fin 6) : p i = a := by
  classical
  obtain ⟨k, hk, hs⟩ := v17 p hp
  have hcast : ((a + ∑ i, p i : ℤ) : ZMod 7) = 0 := by push_cast; exact hz
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hk hs
  have hsum : (∑ j, p j) = 6 * a := by omega
  have hrest : (∑ j ∈ univ.erase i, p j) ≤ 5 ∧ -5 ≤ ∑ j ∈ univ.erase i, p j := by
    constructor
    · calc
        _ ≤ ∑ _ ∈ univ.erase i, (1 : ℤ) := sum_le_sum (fun j _ => (hp j).elim (by omega) (by omega))
        _ = 5 := by simp
    · calc
        (-5 : ℤ) = ∑ _ ∈ univ.erase i, (-1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum (fun j _ => (hp j).elim (by omega) (by omega))
  have he := sum_erase_add (s := (univ : Finset (Fin 6))) p (mem_univ i)
  have hi := hp i
  omega

abbrev v1 := ZMod 13

def v6 (j : Fin 6) : q2 :=
  ⟨if j.val < 3 then j.val else j.val + 6, by split <;> omega⟩

private theorem q20 (f : q7 → ℤ) (p q : Fin 6 → ℤ) (a : ℤ)
    (hf : ∀ e, f e = 1 ∨ f e = -1) (hp : ∀ j, p j = 1 ∨ p j = -1)
    (hq : ∀ j, q j = 1 ∨ q j = -1) (ha : a = 1 ∨ a = -1)
    (hB : ∀ v, ((z1 z3 v3 f v : ℤ) : ZMod 7) =
      ∑ j, if v6 j = v then (p j : ZMod 7) + q j else 0) :
    (a : ZMod 7) + ∑ j, (p j : ZMod 7) ≠ 0 := by
  intro hpl
  have htotal : (∑ j, (p j : ZMod 7)) + ∑ j, (q j : ZMod 7) = 0 := by
    have hs := congrArg (fun g : q2 → ZMod 7 => ∑ v, g v) (funext hB)
    change (∑ v, ((z1 z3 v3 f v : ℤ) : ZMod 7)) =
      ∑ v, ∑ j, if v6 j = v then (p j : ZMod 7) + q j else 0 at hs
    rw [← Int.cast_sum, z12, Int.cast_zero, sum_comm] at hs
    simpa [sum_add_distrib] using hs.symm
  have hqr : ((-a : ℤ) : ZMod 7) + ∑ j, (q j : ZMod 7) = 0 := by
    push_cast
    linear_combination htotal - hpl
  have hp' := v16 a p ha hp hpl
  have hna : -a = 1 ∨ -a = -1 := by omega
  have hq' := v16 (-a) q hna hq hqr
  apply v18 f hf
  intro v
  rw [hB v]
  simp [hp', hq']

private theorem q19 (d : ZMod 7) (hd : d ≠ 0) :
    ∃ k : Fin 6, ((2 * (k.val : ℤ) - 5 : ℤ) : ZMod 7) = d := by
  revert d
  decide

/-- Nonzero block transfers and one signed edge per rim vertex cannot balance
around a cycle of length thirteen modulo seven. -/
theorem z18 (d : v1 → ZMod 7) (arc : v1 → ℤ)
    (hd : ∀ i, d i ≠ 0) (ha : ∀ i, arc i = 1 ∨ arc i = -1)
    (h : ∀ i, d i - d (i - 1) + (arc i : ZMod 7) = 0) : False := by
  choose k hk using fun i => q19 (d i) (hd i)
  let u (i : v1) : ℤ := 2 * ((k i).val : ℤ) - 5
  let b (i : v1) : ℤ := u i - u (i - 1) + arc i
  have hu (i : v1) : -5 ≤ u i ∧ u i ≤ 5 := by
    have h := (k i).isLt
    dsimp [u]
    omega
  have hb (i : v1) : b i = 7 ∨ b i = -7 := by
    have hz : (b i : ZMod 7) = 0 := by
      change ((u i - u (i - 1) + arc i : ℤ) : ZMod 7) = 0
      push_cast
      change (((2 * ((k i).val : ℤ) - 5 : ℤ) : ZMod 7) -
        ((2 * ((k (i - 1)).val : ℤ) - 5 : ℤ) : ZMod 7)) + (arc i : ZMod 7) = 0
      rw [hk, hk]
      exact h i
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz
    have h₁ := hu i
    have h₂ := hu (i - 1)
    have h₃ := ha i
    dsimp [b] at hj ⊢
    dsimp [u] at hj ⊢
    omega
  have hp (i : v1) : b i + b (i + 1) = 0 := by
    have hlu := hu (i + 1)
    have hru := hu (i - 1)
    have hi := hb i
    have hj := hb (i + 1)
    have he : b i + b (i + 1) = u (i + 1) - u (i - 1) + arc i + arc (i + 1) := by
      dsimp [b]
      rw [add_sub_cancel_right]
      ring
    have he₁ := ha i
    have he₂ := ha (i + 1)
    omega
  have hsumB := v17 (fun i => if b i = 7 then (1 : ℤ) else -1) (fun i => by split <;> simp)
  have he (i : v1) : b i = 7 * (if b i = 7 then (1 : ℤ) else -1) := by
    rcases hb i with h₁ | h₁ <;> simp [h₁]
  have hz : (∑ i, b i) = 0 := by
    have hs : (∑ i, (b i + b (i + 1))) = 0 := by simp [hp]
    have hshift : (∑ i, b (i + 1)) = ∑ i, b i :=
      Equiv.sum_comp (Equiv.addRight (1 : v1)) b
    rw [sum_add_distrib, hshift] at hs
    omega
  obtain ⟨j, _, hj⟩ := hsumB
  rw [show (∑ i, b i) = ∑ i, 7 * (if b i = 7 then (1 : ℤ) else -1) from
    sum_congr rfl fun i _ => he i, ← mul_sum, hj, ZMod.card] at hz
  omega


abbrev q8 := q7 ⊕ (Bool × Fin 6)
abbrev q4 := (v1 × q2) ⊕ Option v1
abbrev q1 := (v1 × q8) ⊕ v1

def q3 (i : v1) (v : q2) : q4 := .inl (i, v)
def z2 (i : v1) : q4 := .inr (some i)
def v5 : q4 := .inr none

def q10 (i : v1) (right : Bool) : v1 := if right then i + 1 else i

def src : q1 → q4
  | .inl (i, .inl e) => q3 i (z3 e)
  | .inl (i, .inr (b, _)) => z2 (q10 i b)
  | .inr i => z2 i

def tgt : q1 → q4
  | .inl (i, .inl e) => q3 i (v3 e)
  | .inl (i, .inr (_, j)) => q3 i (v6 j)
  | .inr _ => v5

private theorem q13 : ∀ e, src e ≠ tgt e := by
  intro e
  rcases e with ⟨i, e⟩ | i
  · rcases e with e | ⟨b, j⟩
    · simpa [src, tgt, q3] using v15 e
    · simp [src, tgt, q3, z2]
  · simp [src, tgt, z2, v5]

def v10 {R : Type*} (f : q1 → R) (i : v1) (e : q7) : R :=
  f (.inl (i, .inl e))

def v4 {R : Type*} (f : q1 → R) (i : v1) (b : Bool) (j : Fin 6) : R :=
  f (.inl (i, .inr (b, j)))

def q9 {R : Type*} (f : q1 → R) (i : v1) : R := f (.inr i)

private theorem q16 {R : Type*} [AddCommGroup R] (f : q1 → R)
    (i : v1) (v : q2) :
    z1 src tgt f (q3 i v) =
      z1 z3 v3 (v10 f i) v -
        ∑ j, if v6 j = v then v4 f i false j + v4 f i true j else 0 := by
  simp only [z1, Fintype.sum_sum_type, Fintype.sum_prod_type, src, tgt,
    q3, z2, v5, Sum.inl.injEq, Prod.mk.injEq,
    reduceCtorEq, if_false, sub_zero, zero_sub, sum_const_zero, add_zero,
    Fintype.sum_bool, v10, v4]
  simp_rw [ite_and, sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_neg_distrib]
  have splitPort (j : Fin 6) :
      (if v6 j = v then f (Sum.inl (i, Sum.inr (false, j))) +
          f (Sum.inl (i, Sum.inr (true, j))) else 0) =
        (if v6 j = v then f (Sum.inl (i, Sum.inr (false, j))) else 0) +
          (if v6 j = v then f (Sum.inl (i, Sum.inr (true, j))) else 0) := by
    split <;> simp
  simp [splitPort, sum_add_distrib]
  abel

private theorem q17 {R : Type*} [AddCommGroup R] (f : q1 → R) (i : v1) :
    z1 src tgt f (z2 i) =
      (∑ j, v4 f i false j) + (∑ j, v4 f (i - 1) true j) + q9 f i := by
  simp only [z1, Fintype.sum_sum_type, Fintype.sum_prod_type, src, tgt,
    q3, z2, v5, Sum.inr.injEq, reduceCtorEq,
    Option.some.injEq, sub_zero, sum_const_zero, zero_add,
    Fintype.sum_bool, q10, Bool.false_eq_true, ↓reduceIte, v4, q9]
  have hshift (a : v1) : a + 1 = i ↔ a = i - 1 := eq_sub_iff_add_eq.symm
  simp_rw [hshift, sum_add_distrib, sum_ite_irrel]
  simp [add_comm]

private theorem v24 {R : Type*} [AddCommGroup R] (f : q1 → R) :
    z1 src tgt f v5 = - ∑ i, q9 f i := by
  simp only [z1, Fintype.sum_sum_type, Fintype.sum_prod_type, src, tgt,
    q3, z2, v5, Sum.inr.injEq, reduceCtorEq, if_false,
    sub_zero, sum_const_zero, zero_add, q9, zero_sub, sum_neg_distrib, if_true]

private theorem z16 (f : q1 → ℤ) (v : q4) :
    ((z1 src tgt f v : ℤ) : ZMod 7) =
      z1 src tgt (fun e => (f e : ZMod 7)) v := by
  unfold z1
  push_cast
  rfl

private theorem q26 (f : q1 → ℤ) (hf : ∀ e, f e = 1 ∨ f e = -1) :
    ¬ ∀ v, ((z1 src tgt f v : ℤ) : ZMod 7) = 0 := by
  intro h
  let g (e : q1) := (f e : ZMod 7)
  let left (i : v1) := ∑ j, v4 g i false j
  let right (i : v1) := ∑ j, v4 g i true j
  let arc := q9 f
  have hf' (v : q4) : z1 src tgt g v = 0 := (z16 f v).symm.trans (h v)
  have hinner (i : v1) (v : q2) :
      ((z1 z3 v3 (v10 f i) v : ℤ) : ZMod 7) =
        ∑ j, if v6 j = v then v4 g i false j + v4 g i true j else 0 := by
    have hh := hf' (q3 i v)
    rw [q16] at hh
    unfold z1
    push_cast
    exact sub_eq_zero.mp hh
  have hsum (i : v1) : left i + right i = 0 := by
    have hs := congrArg (fun g : q2 → ZMod 7 => ∑ v, g v) (funext (hinner i))
    change (∑ v, ((z1 z3 v3 (v10 f i) v : ℤ) : ZMod 7)) =
      ∑ v, ∑ j, if v6 j = v then v4 g i false j + v4 g i true j else 0 at hs
    rw [← Int.cast_sum, z12, Int.cast_zero, sum_comm] at hs
    simpa [left, right, sum_add_distrib] using hs.symm
  have hr (i : v1) : left i + right (i - 1) + (arc i : ZMod 7) = 0 := by
    simpa [left, right, arc, g, q9, q17] using hf' (z2 i)
  let d (i : v1) := (arc i : ZMod 7) + left i
  have hd (i : v1) : d i ≠ 0 := q20 (v10 f i)
    (v4 f i false) (v4 f i true) (arc i)
    (fun e => hf _) (fun j => hf _) (fun j => hf _) (hf _) (hinner i)
  apply z18 d (fun i => arc (i - 1)) hd (fun i => hf _)
  intro i
  dsimp [d]
  linear_combination hr i - hsum (i - 1)

/-- A circulation in the clique and the two extra triangles provides nonzero
values on all internal edges. -/
def v11 : q7 → ℤ
  | .inl e =>
    let g (i : q2) : ℤ := if i = 11 then -11 else 1
    let h (i : q2) : ℤ := if i = 11 then -2047 else 2 ^ i.val
    g e.val.1 * h e.val.2 - g e.val.2 * h e.val.1
  | .inr _ => 1

set_option maxRecDepth 3000 in
private theorem q21 : ∀ v, z1 z3 v3 v11 v = 0 := by
  decide

private theorem z20 : ∀ e, v11 e ≠ 0 := by decide

def q5 (i : v1) : ℤ := (i.val : ℤ) + 1

def z6 : q1 → ℤ
  | .inl (_, .inl e) => v11 e
  | .inl (i, .inr (b, _)) => if b then -q5 i else q5 i
  | .inr i => 6 * (q5 (i - 1) - q5 i)

private theorem z21 (v : q4) : z1 src tgt z6 v = 0 := by
  rcases v with ⟨i, v⟩ | i
  · change z1 src tgt z6 (q3 i v) = 0
    rw [q16]
    change z1 z3 v3 v11 v -
      (∑ j, if v6 j = v then q5 i + -q5 i else 0) = 0
    simp [q21]
  · cases i with
    | none =>
      change z1 src tgt z6 v5 = 0
      rw [v24]
      have h : (∑ i : v1, q5 (i - 1)) = ∑ i, q5 i := by
        simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-1 : v1)) q5
      change -(∑ i : v1, (6 : ℤ) * (q5 (i - 1) - q5 i)) = 0
      rw [← mul_sum, sum_sub_distrib, h, sub_self, mul_zero, neg_zero]
    | some i =>
      change z1 src tgt z6 (z2 i) = 0
      rw [q17]
      simp only [v4, q9, z6, Bool.false_eq_true, ↓reduceIte,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem z23 (i : v1) :
    q5 (i - 1) - q5 i ≠ 0 := by revert i; decide

private theorem v21 (e : q1) : z6 e ≠ 0 := by
  rcases e with ⟨i, e⟩ | i
  · rcases e with e | ⟨b, j⟩
    · exact z20 e
    · have hp : 0 < q5 i := by unfold q5; positivity
      cases b <;> simp [z6, hp.ne']
  · exact mul_ne_zero (by norm_num) (z23 i)


def edgeOn (a b : q2) (e : z9) : Bool :=
  (e.val.1 == a && e.val.2 == b) || (e.val.1 == b && e.val.2 == a)

def q15 (v : Fin 6 → q2) (e : z9) : Option (Fin 13) :=
  ((List.finRange 6).find? fun i => edgeOn (v i) (v (i + 1)) e).map
    (fun i => if i.val % 2 = 0 then 11 else 12)

def q23 (e : z9) : Fin 13 :=
  ((q15 ![3, 8, 4, 6, 5, 7] e).or (q15 ![0, 1, 2, 11, 9, 10] e)).getD
    (if e.val.2 = 11 then ⟨e.val.1.val, by omega⟩ else
      ⟨6 * (e.val.1.val + e.val.2.val) % 11, by omega⟩)

def q12 (c : Fin 13) : v1 := ![0, 2, 5, 4, 9, 11, 1, 3, 6, 7, 8, 10, 12] c

def z7 : q8 → v1
  | .inl (.inl e) => q12 (q23 e)
  | .inl (.inr (_, i)) => q12 (![5, 6, 0] i)
  | .inr (false, j) => q12 (![6, 7, 2, 4, 5, 9] j)
  | .inr (true, j) => q12 (![5, 6, 7, 9, 4, 2] j)

def q6 : q1 → v1
  | .inl (i, e) => i + z7 e
  | .inr i => i + 12

def v8 (v : q2) : q8 → Bool
  | .inl e => z3 e == v || v3 e == v
  | .inr (_, j) => v6 j == v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem v23 (v : q2) (k : v1) :
    (univ.filter fun e : q8 => v8 v e = true ∧ z7 e = k).card = 1 := by
  revert v k
  decide

def z10 (i : v1) (e : q8) : q1 := .inl (i, e)

def z5 (i : v1) : ((Bool × Fin 6) ⊕ Unit) → q1
  | .inl (false, j) => .inl (i, .inr (false, j))
  | .inl (true, j) => .inl (i - 1, .inr (true, j))
  | .inr _ => .inr i

def z11 : ((Bool × Fin 6) ⊕ Unit) → v1
  | .inl (false, j) => z7 (.inr (false, j))
  | .inl (true, j) => z7 (.inr (true, j)) - 1
  | .inr _ => 12

private theorem v13 : Function.Bijective z11 := by decide

private theorem z14 (i : v1) (e : (Bool × Fin 6) ⊕ Unit) :
    q6 (z5 i e) = i + z11 e := by
  rcases e with ⟨b, j⟩ | j
  · cases b
    · rfl
    · simp only [z5, z11, q6]
      ring
  · rfl

def v2 (v : q4) (e : q1) : Prop := src e = v ∨ tgt e = v

private theorem z13 (i : v1) (v : q2) (e : q1) :
    v2 (q3 i v) e ↔
      ∃ a : q8, e = z10 i a ∧ v8 v a = true := by
  constructor
  · rcases e with ⟨i', e⟩ | i'
    · rcases e with e | ⟨b, j⟩
      · intro h
        have hh : i' = i ∧ (z3 e = v ∨ v3 e = v) := by
          simpa only [v2, src, tgt, q3, Sum.inl.injEq, Prod.mk.injEq,
            and_or_left] using h
        obtain ⟨rfl, he⟩ := hh
        exact ⟨.inl e, rfl, by simpa [v8] using he⟩
      · intro h
        have hh : i' = i ∧ v6 j = v := by
          simpa [v2, src, tgt, q3, z2] using h
        obtain ⟨rfl, hj⟩ := hh
        exact ⟨.inr (b, j), rfl, by simpa [v8] using hj⟩
    · simp [v2, src, tgt, q3, z2, v5]
  · rintro ⟨a, rfl, ha⟩
    rcases a with a | ⟨b, j⟩
    · simpa [v2, z10, src, tgt, q3, v8] using ha
    · simpa [v2, z10, src, tgt, q3, z2, v8] using ha

private theorem v14 (i : v1) (e : q1) :
    v2 (z2 i) e ↔ ∃ e', e = z5 i e' := by
  rcases e with ⟨i', e⟩ | i'
  · rcases e with e | ⟨b, j⟩
    · constructor
      · simp [v2, src, tgt, q3, z2]
      · rintro ⟨⟨b, k⟩ | _, h⟩
        · cases b <;> simp [z5] at h
        · simp [z5] at h
    · cases b
      · constructor
        · intro h
          have hi : i' = i := by simpa [v2, src, tgt, q3, z2, q10] using h
          subst i'
          exact ⟨.inl (false, j), rfl⟩
        · rintro ⟨⟨b, k⟩ | _, h⟩
          · cases b <;> simp_all [z5, v2, src, tgt, q10, z2]
          · simp [z5] at h
      · constructor
        · intro h
          have hi : i' + 1 = i := by simpa [v2, src, tgt, q3, z2, q10] using h
          rw [← hi]
          exact ⟨.inl (true, j), by simp [z5]⟩
        · rintro ⟨⟨b, k⟩ | _, h⟩
          · cases b <;> simp_all [z5, v2, src, tgt, q10, z2]
          · simp [z5] at h
  · constructor
    · intro h
      have hi : i' = i := by simpa [v2, src, tgt, v5, z2] using h
      exact ⟨.inr (), hi ▸ rfl⟩
    · rintro ⟨⟨b, j⟩ | _, h⟩
      · cases b <;> simp [z5] at h
      · simpa [z5, v2, src, tgt, v5, z2] using h

private theorem q14 (e : q1) :
    v2 v5 e ↔ ∃ i, e = Sum.inr i := by
  rcases e with ⟨i, e⟩ | i
  · rcases e with e | ⟨b, j⟩ <;> simp [v2, src, tgt, q3, z2, v5]
  · simp [v2, tgt, v5]

private theorem v12 (v : q4) (c : v1) :
    ∃! e, v2 v e ∧ q6 e = c := by
  classical
  rcases v with ⟨i, v⟩ | v
  · change ∃! e, v2 (q3 i v) e ∧ q6 e = c
    obtain ⟨e, he⟩ := card_eq_one.mp (v23 v (c - i))
    have get (a : q8) :
        a = e ↔ v8 v a = true ∧ z7 a = c - i := by
      have h' := show a ∈ (univ.filter fun e : q8 =>
        v8 v e = true ∧ z7 e = c - i) ↔ a = e by rw [he, mem_singleton]
      exact h'.symm.trans (by simp)
    obtain ⟨h₁, h₂⟩ := (get e).mp rfl
    refine ⟨z10 i e, ⟨(z13 _ _ _).2 ⟨e, rfl, h₁⟩, ?_⟩, ?_⟩
    · simp [z10, q6, h₂]
    · rintro a ⟨hm, hc⟩
      obtain ⟨u, rfl, hu⟩ := (z13 _ _ _).1 hm
      have huc : z7 u = c - i := by
        change i + z7 u = c at hc
        rw [← hc]
        ring
      rw [(get u).2 ⟨hu, huc⟩]
  · cases v with
    | none =>
      change ∃! e, v2 v5 e ∧ q6 e = c
      refine ⟨.inr (c - 12), ⟨(q14 _).2 ⟨_, rfl⟩, by simp [q6]⟩, ?_⟩
      rintro a ⟨hm, hc⟩
      obtain ⟨i, rfl⟩ := (q14 _).1 hm
      change i + 12 = c at hc
      rw [← hc, add_sub_cancel_right]
    | some i =>
      change ∃! e, v2 (z2 i) e ∧ q6 e = c
      obtain ⟨e, he⟩ := v13.2 (c - i)
      refine ⟨z5 i e, ⟨(v14 _ _).2 ⟨e, rfl⟩, by rw [z14, he]; ring⟩, ?_⟩
      rintro a ⟨hm, hc⟩
      obtain ⟨u, rfl⟩ := (v14 _ _).1 hm
      rw [z14] at hc
      have hh : z11 u = c - i := by rw [← hc]; ring
      rw [v13.1 (hh.trans he.symm)]

private theorem proper (e f : q1) (hne : e ≠ f)
    (h : src e = src f ∨ src e = tgt f ∨ tgt e = src f ∨ tgt e = tgt f) :
    q6 e ≠ q6 f := by
  intro hc
  have hmeet : ∃ v, v2 v e ∧ v2 v f := by
    rcases h with h | h | h | h
    · exact ⟨src f, Or.inl h, Or.inl rfl⟩
    · exact ⟨tgt f, Or.inl h, Or.inr rfl⟩
    · exact ⟨src f, Or.inr h, Or.inl rfl⟩
    · exact ⟨tgt f, Or.inr h, Or.inr rfl⟩
  obtain ⟨v, he, hf⟩ := hmeet
  obtain ⟨a, _, hu⟩ := v12 v (q6 f)
  exact hne ((hu e ⟨he, hc⟩).trans (hu f ⟨hf, rfl⟩).symm)

private theorem z17 (v : q4) :
    (univ.filter fun e => src e = v).card + (univ.filter fun e => tgt e = v).card = 13 := by
  classical
  let I : Finset q1 := univ.filter (v2 v)
  let f : I → v1 := fun e => q6 e.val
  have hbij : Function.Bijective f := by
    constructor
    · intro e g h
      obtain ⟨_, _, hu⟩ := v12 v (f g)
      exact Subtype.ext ((hu e.val ⟨(mem_filter.mp e.property).2, h⟩).trans
        (hu g.val ⟨(mem_filter.mp g.property).2, rfl⟩).symm)
    · intro c
      obtain ⟨e, he, _⟩ := v12 v c
      exact ⟨⟨e, mem_filter.mpr ⟨mem_univ _, he.1⟩⟩, he.2⟩
  have hk := Fintype.card_congr (Equiv.ofBijective f hbij)
  have hk' : I.card = 13 := by simpa [ZMod.card] using hk
  have hd : Disjoint (univ.filter fun e => src e = v) (univ.filter fun e => tgt e = v) := by
    rw [disjoint_left]
    intro e h₁ h₂
    exact q13 e ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  rw [← card_union_of_disjoint hd, filter_union_right]
  convert hk' using 1
  congr 1
  ext e
  simp [I, v2]


private theorem v22 (w : q1 → ℝ)
    (hw : ∀ e, 1 ≤ |w e| ∧ |w e| ≤ 4 / 3)
    (hd : ∀ v, z1 src tgt w v = 0) :
    ∃ f : q1 → ℤ, (∀ e, f e = 1 ∨ f e = -1) ∧
      ∀ v, ((z1 src tgt f v : ℤ) : ZMod 7) = 0 := by
  let lo (e : q1) : ℤ := if 0 ≤ w e then 3 else -4
  have hlo (e : q1) : (lo e : ℝ) ≤ 3 * w e ∧ 3 * w e ≤ (lo e : ℝ) + 1 := by
    have h := hw e
    by_cases he : 0 ≤ w e
    · rw [abs_of_nonneg he] at h
      simp only [lo, he, if_true, Int.cast_ofNat]
      constructor <;> linarith [h.1, h.2]
    · rw [abs_of_neg (lt_of_not_ge he)] at h
      simp only [lo, he, if_false, Int.cast_neg, Int.cast_ofNat]
      constructor <;> linarith [h.1, h.2]
  have hd₃ (v : q4) : z4 src tgt (fun e => 3 * w e) v = 0 := by
    have hz := hd v
    unfold z4
    unfold z1 at hz
    have h (p : q1 → q4) (e : q1) :
        (if p e = v then (3 : ℝ) * w e else 0) = 3 * (if p e = v then w e else 0) := by
      split <;> simp
    simp only [h, ← mul_sum]
    rw [sum_sub_distrib] at hz
    linarith
  obtain ⟨z, hz, hdiv⟩ := q18 src tgt q13 lo (fun e => 3 * w e) hlo hd₃
  let f (e : q1) : ℤ := if z e = 3 ∨ z e = -4 then 1 else -1
  have hf (e : q1) : f e = 1 ∨ f e = -1 := by
    unfold f
    split <;> simp
  have hcast (e : q1) : (z e : ZMod 7) = 3 * (f e : ZMod 7) := by
    have he := hz e
    by_cases h : 0 ≤ w e <;> simp [lo, h] at he
    all_goals rcases he with h₁ | h₁ <;> (norm_num [f, h₁] <;> decide)
  refine ⟨f, hf, fun v => ?_⟩
  have hZ := congrArg (fun z : ℤ => (z : ZMod 7)) (hdiv v)
  unfold z4 at hZ
  push_cast at hZ
  simp only [hcast] at hZ
  have ho (p : q1 → q4) (e : q1) :
      (if p e = v then (3 : ZMod 7) * (f e : ZMod 7) else 0) =
        3 * (if p e = v then (f e : ZMod 7) else 0) := by split <;> simp
  simp only [ho, ← mul_sum, ← mul_sub] at hZ
  rw [z16, z1, sum_sub_distrib]
  have hInv : (5 : ZMod 7) * 3 = 1 := by decide
  have hfive := congrArg (fun x : ZMod 7 => 5 * x) hZ
  change 5 * (3 * _) = 5 * 0 at hfive
  simpa only [← mul_assoc, hInv, one_mul, mul_zero] using hfive

private def z8 (r : ℝ) (w : q1 → ℝ) : Prop :=
  (∀ e, 1 ≤ |w e| ∧ |w e| ≤ r - 1) ∧ ∀ v, z1 src tgt w v = 0

private theorem v26 (r : ℝ) (w : q1 → ℝ) :
    OMA.S_opg_circular_flow_number_of_regular_class_1_graphs.IsNowhereZeroRealFlow src tgt r w
      ↔ z8 r w := by
  unfold OMA.S_opg_circular_flow_number_of_regular_class_1_graphs.IsNowhereZeroRealFlow z8
  apply and_congr Iff.rfl
  apply forall_congr'
  intro v
  rw [z1, sum_sub_distrib, sub_eq_zero, sum_filter, sum_filter]
  exact eq_comm

private theorem v25 : ∃ r w, z8 r w := by
  let w (e : q1) : ℝ := z6 e
  let r := 1 + ∑ e, |w e|
  refine ⟨r, w, fun e => ⟨?_, ?_⟩, fun v => ?_⟩
  · have he : (1 : ℤ) ≤ |z6 e| := by
      rcases lt_or_gt_of_ne (v21 e) with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    change (1 : ℝ) ≤ |(z6 e : ℝ)|
    exact_mod_cast he
  · dsimp [r]
    rw [add_sub_cancel_left]
    exact single_le_sum (fun x _ => abs_nonneg (w x)) (mem_univ e)
  · have h := congrArg (fun z : ℤ => (z : ℝ)) (z21 v)
    unfold z1 at h ⊢
    push_cast at h
    exact h

set_option maxHeartbeats 1200000 in
private theorem v20 : ¬ sInf {r : ℝ | ∃ w, z8 r w} ≤ 7 / 3 := by
  intro h
  let A : Set ℝ := {r | ∃ w, z8 r w}
  obtain ⟨r, w, hw⟩ := v25
  have hA : A.Nonempty := ⟨r, w, hw⟩
  have hmin (r : ℝ) (hr : r ∈ A) : 2 ≤ r := by
    obtain ⟨w, hw⟩ := hr
    have h := hw.1 (.inr 0)
    linarith [h.1, h.2]
  let S : Set (ℝ × (q1 → ℝ)) := {p | p.1 ∈ Set.Icc 2 3 ∧ z8 p.1 p.2}
  have hclosed : IsClosed S := by
    have habs (e : q1) : Continuous (fun p : ℝ × (q1 → ℝ) => |p.2 e|) :=
      ((continuous_apply e).comp continuous_snd).abs
    have hc (v : q4) : Continuous (fun p : ℝ × (q1 → ℝ) => z1 src tgt p.2 v) := by
      have he (u : q1 → q4) (e : q1) :
          Continuous (fun p : ℝ × (q1 → ℝ) => if u e = v then p.2 e else 0) := by
        by_cases h : u e = v
        · simpa only [h, if_true, Function.comp_def] using (continuous_apply e).comp
            (continuous_snd : Continuous (Prod.snd : ℝ × (q1 → ℝ) → q1 → ℝ))
        · simpa only [h, if_false] using (continuous_const : Continuous (fun _ : ℝ × (q1 → ℝ) => (0 : ℝ)))
      unfold z1
      exact continuous_finsetSum _ (fun e _ => (he src e).sub (he tgt e))
    change IsClosed {p : ℝ × (q1 → ℝ) | p.1 ∈ Set.Icc 2 3 ∧
      (∀ e, 1 ≤ |p.2 e| ∧ |p.2 e| ≤ p.1 - 1) ∧ ∀ v, z1 src tgt p.2 v = 0}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_iInter fun e => (isClosed_le continuous_const (habs e)).inter
        (isClosed_le (habs e) (continuous_fst.sub continuous_const))).inter
          (isClosed_iInter fun v => isClosed_eq (hc v) continuous_const))
  have hc : IsCompact S := by
    apply (isCompact_Icc.prod (isCompact_Icc (α := q1 → ℝ))).of_isClosed_subset hclosed
    intro p hp
    change p.1 ∈ Set.Icc 2 3 ∧ z8 p.1 p.2 at hp
    refine ⟨hp.1, ?_⟩
    change (∀ e, (-2 : ℝ) ≤ p.2 e) ∧ ∀ e, p.2 e ≤ 2
    constructor <;> intro e
    · linarith [hp.1.2, (hp.2.1 e).2, neg_abs_le (p.2 e)]
    · linarith [hp.1.2, (hp.2.1 e).2, le_abs_self (p.2 e)]
  obtain ⟨r₁, hr₁, hlt⟩ := exists_lt_of_csInf_lt hA (lt_of_le_of_lt h (by norm_num : (7 / 3 : ℝ) < 3))
  obtain ⟨w₁, hw₁⟩ := hr₁
  have hS : S.Nonempty := ⟨(r₁, w₁), ⟨hmin _ ⟨w₁, hw₁⟩, hlt.le⟩, hw₁⟩
  obtain ⟨q, hq, hqmin⟩ := hc.exists_isMinOn hS continuous_fst.continuousOn
  change q.1 ∈ Set.Icc 2 3 ∧ z8 q.1 q.2 at hq
  have hq₀ : q.1 ≤ sInf A := by
    apply le_csInf hA
    intro R hR
    by_cases hR' : R ≤ 3
    · obtain ⟨w, hw⟩ := hR
      exact hqmin (show (R, w) ∈ S from ⟨⟨hmin _ ⟨w, hw⟩, hR'⟩, hw⟩)
    · exact hq.1.2.trans (le_of_lt (lt_of_not_ge hR'))
  obtain ⟨f, hf, hm⟩ := v22 q.2 (fun e => ⟨(hq.2.1 e).1,
    (hq.2.1 e).2.trans (by linarith [show sInf A ≤ 7 / 3 from h])⟩) hq.2.2
  exact q26 f hf hm

end CircularFlowCounterexample

open CircularFlowCounterexample in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_circular_flow_number_of_regular_class_1_graphs.main) := by
  intro h
  have h₁ := h 6 (by norm_num) q4 q1 src tgt q13
    (by intro v; simpa using z17 v)
    ⟨fun e => ⟨(q6 e).val, ZMod.val_lt _⟩, fun e f hne hi hEq =>
      proper e f hne hi (ZMod.val_injective 13 (congrArg Fin.val hEq))⟩
  unfold OMA.S_opg_circular_flow_number_of_regular_class_1_graphs.circularFlowNumber at h₁
  apply v20
  convert h₁ using 1
  · congr 1
    ext r
    exact exists_congr (fun w => (v26 r w).symm)
  · norm_num
