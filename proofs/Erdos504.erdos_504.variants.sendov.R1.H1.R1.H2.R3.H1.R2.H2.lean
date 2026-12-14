import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2
import Mathlib

/-!
# Module Contraction Inequality (`Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H2`)

Proof of `H2` of reduction `Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3`:
contracting a module `T ⊆ P` (`t₀ ∈ T`, `T.card < P.card`, constant outside directions
`d t z = d t₀ z` for `z ∈ P \ T`) to `t₀` does not decrease the total weight
`∑ v, 2 ^ r(v)`.

Outline:
1. Outside vertices `z ∈ P \ T` have identical available line classes in `P` and `insert t₀ (P \ T)`,
   reducing the inequality to `∑ t ∈ T, 2 ^ r(P, t) ≤ 2 ^ r(insert t₀ (P \ T), t₀)`.
2. Pick `z₀ ∈ P \ T` and rotate directions by `-d t₀ z₀`. Every available line class of `t₀`
   (and every internal direction class `d' x y % K` for `x ≠ y` in `T`) lands in `[2, K - 2]`,
   where cyclic distance `≥ 2` is linear distance `|i - j| ≥ 2`.
3. The triangle turn condition on `(x, y, z₀)` and `(x, y, w)` makes `ltT x y ↔ d' x y < K`
   a strict total order on `T`, yielding a sorted `(NZ)` labeling `a : Fin m → Fin m → Fin K`
   with values in `[2, K - 2]` (so `(WAR)` and `(WAL)` hold vacuously).
4. A greedy maximum independent set `X ⊆ A'` covers `A'` by disjoint pairs `{x, x + 1}` (`x ∈ X`).
   For each `idx : Fin m`, any independent set `Y ⊆ A'_{e idx}` injects into the unblocked
   subset `X_free idx ⊆ X`, giving `indep K (A'_{e idx}) ≤ (X_free idx).card`.
5. Using `bstar` from `OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1`, the boolean
   cylinders `Cyl idx := {g : X → Bool | ∀ x ∉ X_free idx, g x = bstar K m a idx (x + 1)}`
   have cardinality `2 ^ (X_free idx).card` and are pairwise disjoint, giving
   `∑ idx, 2 ^ (X_free idx).card ≤ 2 ^ X.card ≤ 2 ^ indep K A'`.
-/
-- Credit: @dynamicwebpaige, @kokspudding

open private OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_left
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_right
  from OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1

namespace Erdos504ModuleContraction

private def cd (K i j : ℕ) : ℕ :=
  min ((i + K - j) % K) ((j + K - i) % K)

private def avail (K : ℕ) {N : ℕ} (d : Fin N → Fin N → ℕ) (Q : Finset (Fin N)) (v : Fin N) :
    Finset ℕ :=
  (Finset.range K).filter (fun i => ∀ w ∈ Q, w ≠ v → 2 ≤ cd K i (d v w % K))

private def indep (K : ℕ) (A : Finset ℕ) : ℕ :=
  (A.powerset.filter (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ cd K i j)).sup Finset.card

private lemma mod_K_symm {K a b : ℕ} (h : b + K = a ∨ a + K = b) : a % K = b % K := by
  rcases h with h | h
  · rw [← h, Nat.add_mod_right]
  · rw [← h, Nat.add_mod_right]

private lemma tw_mod {M x y : ℕ} (hx : x < M) (hy : y < M) :
    (y + M - x) % M = if x ≤ y then y - x else y + M - x :=
  OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3.tw_mod hx hy

private lemma cd_rot {K b i j : ℕ} (hb : b < K) (hi : i < K) (hj : j < K) :
    cd K ((i + K - b) % K) ((j + K - b) % K) = cd K i j := by
  unfold cd
  have h1 : (i + K - b) % K < K := Nat.mod_lt _ (by omega)
  have h2 : (j + K - b) % K < K := Nat.mod_lt _ (by omega)
  rw [tw_mod hb hi, tw_mod hb hj]
  rw [tw_mod (by split_ifs <;> omega) (by split_ifs <;> omega)]
  rw [tw_mod (by split_ifs <;> omega) (by split_ifs <;> omega)]
  rw [tw_mod hj hi, tw_mod hi hj]
  split_ifs <;> omega

private lemma rot_inv {K b i : ℕ} (hb : b < K) (hi : i < K) :
    ((i + K - b) % K + b) % K = i := by
  rw [tw_mod hb hi]
  split_ifs with h
  · rw [show i - b + b = i by omega, Nat.mod_eq_of_lt hi]
  · rw [show i + K - b + b = i + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma rot_injOn {K b : ℕ} (hb : b < K) :
    Set.InjOn (fun i => (i + K - b) % K) (Finset.range K : Set ℕ) := by
  intro i hi j hj hij
  have hi' : i < K := Finset.mem_range.mp hi
  have hj' : j < K := Finset.mem_range.mp hj
  have h1 := congrArg (fun x => (x + b) % K) hij
  simpa only [rot_inv hb hi', rot_inv hb hj'] using h1

private lemma mod_K_of_lt_2K {K a : ℕ} (ha : a < 2 * K) :
    a % K = if a < K then a else a - K := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a = (a - K) + K by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma rot_mod_2K {K b x : ℕ} (hK : 0 < K) (hb : b < 2 * K) (hx : x < 2 * K) :
    (x % K + K - b % K) % K = (x + 2 * K - b) % (2 * K) % K := by
  have hbK : b % K < K := Nat.mod_lt b hK
  have hxK : x % K < K := Nat.mod_lt x hK
  rw [tw_mod hbK hxK, tw_mod hb hx]
  have h1 : (if b ≤ x then x - b else x + 2 * K - b) < 2 * K := by split_ifs <;> omega
  rw [mod_K_of_lt_2K h1, mod_K_of_lt_2K hb, mod_K_of_lt_2K hx]
  split_ifs <;> omega

private lemma indep_image_rot {K b : ℕ} (hb : b < K) {A : Finset ℕ} (hA : A ⊆ Finset.range K) :
    indep K (A.image (fun i => (i + K - b) % K)) = indep K A := by
  let rot : ℕ → ℕ := fun i => (i + K - b) % K
  let unrot : ℕ → ℕ := fun i => (i + b) % K
  have hrot_inj : Set.InjOn rot A := (rot_injOn hb).mono (by exact_mod_cast hA)
  apply le_antisymm
  · refine Finset.sup_le fun X hX => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    obtain ⟨hXsub, hXcd⟩ := hX
    let Y := X.image unrot
    have hYsub : Y ⊆ A := by
      intro y hy
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (hXsub hxX)
      have haK : a < K := Finset.mem_range.mp (hA haA)
      simpa only [unrot, rot, rot_inv hb haK] using haA
    have hYcd : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → 2 ≤ cd K i j := by
      intro i hi j hj hij
      obtain ⟨xi, hxiX, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨xj, hxjX, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨ai, haiA, rfl⟩ := Finset.mem_image.mp (hXsub hxiX)
      obtain ⟨aj, hajA, rfl⟩ := Finset.mem_image.mp (hXsub hxjX)
      have haiK : ai < K := Finset.mem_range.mp (hA haiA)
      have hajK : aj < K := Finset.mem_range.mp (hA hajA)
      simp only [unrot, rot_inv hb haiK, rot_inv hb hajK] at hij ⊢
      have hne : rot ai ≠ rot aj := fun h => hij (hrot_inj haiA hajA h)
      have hcd := hXcd (rot ai) hxiX (rot aj) hxjX hne
      rwa [cd_rot hb haiK hajK] at hcd
    have hYcard : Y.card = X.card := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
      obtain ⟨a₁, ha₁A, rfl⟩ := Finset.mem_image.mp (hXsub hx₁)
      obtain ⟨a₂, ha₂A, rfl⟩ := Finset.mem_image.mp (hXsub hx₂)
      have ha₁K : a₁ < K := Finset.mem_range.mp (hA ha₁A)
      have ha₂K : a₂ < K := Finset.mem_range.mp (hA ha₂A)
      simp only [unrot, rot_inv hb ha₁K, rot_inv hb ha₂K] at heq
      rw [heq]
    rw [← hYcard]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYsub, hYcd⟩)
  · refine Finset.sup_le fun Y hY => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hY
    obtain ⟨hYsub, hYcd⟩ := hY
    let X := Y.image rot
    have hXsub : X ⊆ A.image rot := Finset.image_subset_image hYsub
    have hXcd : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ cd K i j := by
      intro i hi j hj hij
      obtain ⟨ai, haiY, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨aj, hajY, rfl⟩ := Finset.mem_image.mp hj
      have hne : ai ≠ aj := fun h => hij (congrArg rot h)
      have haiK : ai < K := Finset.mem_range.mp (hA (hYsub haiY))
      have hajK : aj < K := Finset.mem_range.mp (hA (hYsub hajY))
      rw [cd_rot hb haiK hajK]
      exact hYcd ai haiY aj hajY hne
    have hXcard : X.card = Y.card := Finset.card_image_of_injOn (hrot_inj.mono (by exact_mod_cast hYsub))
    rw [← hXcard]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXsub, hXcd⟩)

private lemma cd_ge_two_iff_linear {K i j : ℕ} (hi : 2 ≤ i ∧ i + 2 ≤ K) (hj : 2 ≤ j ∧ j + 2 ≤ K) :
    2 ≤ cd K i j ↔ i + 2 ≤ j ∨ j + 2 ≤ i := by
  unfold cd
  rw [tw_mod (by omega) (by omega), tw_mod (by omega) (by omega)]
  split_ifs <;> omega

private lemma cd_zero_iff {K i : ℕ} (hi : i < K) :
    2 ≤ cd K i 0 ↔ 2 ≤ i ∧ i + 2 ≤ K := by
  unfold cd
  rw [tw_mod (by omega) hi, tw_mod hi (by omega)]
  split_ifs <;> omega

/-! ### Greedy Maximum Independent Set on `[0, K)` -/

private def greedyAux (A : Finset ℕ) : List ℕ → Bool → List ℕ
  | [], _ => []
  | _ :: xs, true => greedyAux A xs false
  | x :: xs, false =>
    if x ∈ A then x :: greedyAux A xs true
    else greedyAux A xs false

private lemma greedyAux_mem_A (A : Finset ℕ) (l : List ℕ) (skip : Bool) :
    ∀ x ∈ greedyAux A l skip, x ∈ A := by
  induction l generalizing skip with
  | nil => simp [greedyAux]
  | cons h t ih =>
    cases skip
    · simp only [greedyAux]
      split_ifs with hh
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hh
        · exact ih true x hx
      · exact ih false
    · exact ih false

private lemma greedyAux_ge_start (A : Finset ℕ) (s n : ℕ) (skip : Bool) :
    ∀ x ∈ greedyAux A (List.range' s n) skip, (if skip then s + 1 else s) ≤ x := by
  induction n generalizing s skip with
  | zero => simp [greedyAux]
  | succ n ih =>
    rw [List.range'_succ]
    cases skip
    · simp only [greedyAux, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hs
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · have := ih (s + 1) true x hx
          simp only [↓reduceIte] at this
          omega
      · intro x hx
        have := ih (s + 1) false x hx
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        omega
    · simp only [greedyAux, ↓reduceIte]
      intro x hx
      have := ih (s + 1) false x hx
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      exact this

private lemma greedyAux_pairwise (A : Finset ℕ) (s n : ℕ) (skip : Bool) :
    (greedyAux A (List.range' s n) skip).Pairwise (fun x y => x + 2 ≤ y) := by
  induction n generalizing s skip with
  | zero => simp [greedyAux]
  | succ n ih =>
    rw [List.range'_succ]
    cases skip
    · simp only [greedyAux]
      split_ifs with hs
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih (s + 1) true⟩
        have := greedyAux_ge_start A (s + 1) n true y hy
        simp only [↓reduceIte] at this
        omega
      · exact ih (s + 1) false
    · exact ih (s + 1) false

private lemma greedyAux_cover (A : Finset ℕ) : ∀ (n s : ℕ),
    ∀ y ∈ A, s ≤ y → y < s + n → ∃ x ∈ greedyAux A (List.range' s n) false, y = x ∨ y = x + 1
  | 0, _, _, _, h1, h2 => by omega
  | 1, s, y, hyA, hsy, hylt => by
    have hy : y = s := by omega
    subst hy
    simp [greedyAux, hyA]
  | n + 2, s, y, hyA, hsy, hylt => by
    rw [List.range'_succ]
    simp only [greedyAux]
    split_ifs with hs
    · by_cases hy0 : y = s
      · exact ⟨s, List.mem_cons_self, Or.inl hy0⟩
      · by_cases hy1 : y = s + 1
        · exact ⟨s, List.mem_cons_self, Or.inr hy1⟩
        · rw [List.range'_succ]
          simp only [greedyAux]
          obtain ⟨x, hx, hxy⟩ := greedyAux_cover A n (s + 2) y hyA (by omega) (by omega)
          exact ⟨x, List.mem_cons_of_mem s hx, hxy⟩
    · have hne : y ≠ s := fun h => hs (h ▸ hyA)
      exact greedyAux_cover A (n + 1) (s + 1) y hyA (by omega) (by omega)

/-! ### Cylinder Disjointness via `bstar` -/

private lemma cylinder_card {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α) (pin : α → Bool)
    [DecidablePred (fun g : α → Bool => ∀ x : α, x ∉ F → g x = pin x)] :
    (Finset.univ.filter (fun g : α → Bool => ∀ x : α, x ∉ F → g x = pin x)).card =
      2 ^ F.card := by
  let S := Finset.univ.filter (fun g : α → Bool => ∀ x : α, x ∉ F → g x = pin x)
  let restrict : S → (F → Bool) := fun g x => g.1 x.1
  have hbij : Function.Bijective restrict := by
    constructor
    · intro g₁ g₂ h
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ F
      · exact congrFun h ⟨x, hx⟩
      · have h1 := (Finset.mem_filter.mp g₁.2).2 x hx
        have h2 := (Finset.mem_filter.mp g₂.2).2 x hx
        exact h1.trans h2.symm
    · intro f
      let g : α → Bool := fun x => if hx : x ∈ F then f ⟨x, hx⟩ else pin x
      have hg : g ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        simp [g, hx]
      refine ⟨⟨g, hg⟩, ?_⟩
      funext ⟨x, hx⟩
      simp [restrict, g, hx]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe] at hcard
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] using hcard

/-! ### Triangle Arithmetic for Rotated Directions -/

private lemma tri_mod_range {K u v w : ℕ} (hK : 3 ≤ K)
    (hu : u < 2 * K) (hv : v < 2 * K) (hw : w < 2 * K)
    (h1 : (2 ≤ (v + 2 * K - u) % (2 * K) ∧ (v + 2 * K - u) % (2 * K) ≤ K ∧
           2 ≤ (w + 2 * K - v) % (2 * K) ∧ (w + 2 * K - v) % (2 * K) ≤ K ∧
           2 ≤ (u + 2 * K - w) % (2 * K) ∧ (u + 2 * K - w) % (2 * K) ≤ K) ∨
          (K ≤ (v + 2 * K - u) % (2 * K) ∧ (v + 2 * K - u) % (2 * K) + 2 ≤ 2 * K ∧
           K ≤ (w + 2 * K - v) % (2 * K) ∧ (w + 2 * K - v) % (2 * K) + 2 ≤ 2 * K ∧
           K ≤ (u + 2 * K - w) % (2 * K) ∧ (u + 2 * K - w) % (2 * K) + 2 ≤ 2 * K))
    (hvw : w + K = v ∨ v + K = w) :
    2 ≤ cd K (u % K) (v % K) := by
  have h2K : 0 < 2 * K := by omega
  have hmod1 : (v + 2 * K - u) % (2 * K) = if u ≤ v then v - u else v + 2 * K - u := tw_mod hu hv
  have hmod3 : (u + 2 * K - w) % (2 * K) = if w ≤ u then u - w else u + 2 * K - w := tw_mod hw hu
  rw [hmod1, hmod3] at h1
  unfold cd
  rw [tw_mod (Nat.mod_lt v (by omega)) (Nat.mod_lt u (by omega)),
      tw_mod (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))]
  have hu_mod : u % K = if u < K then u else u - K := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · conv_lhs => rw [show u = (u - K) + K by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hv_mod : v % K = if v < K then v else v - K := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · conv_lhs => rw [show v = (v - K) + K by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hu_mod, hv_mod]
  rcases hvw with rfl | rfl <;> rcases h1 with h1 | h1 <;> split_ifs at h1 ⊢ <;> omega

private lemma rot_turn_eq {K b x y : ℕ} (hb : b < 2 * K) (hx : x < 2 * K) (hy : y < 2 * K) :
    ((y + 2 * K - b) % (2 * K) + 2 * K - (x + 2 * K - b) % (2 * K)) % (2 * K) =
      (y + 2 * K - x) % (2 * K) := by
  rw [tw_mod hb hx, tw_mod hb hy, tw_mod hx hy]
  rw [tw_mod (by split_ifs <;> omega) (by split_ifs <;> omega)]
  split_ifs <;> omega

end Erdos504ModuleContraction

open Erdos504ModuleContraction

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2.H2 := by
  intro K N hK d P T t₀ hlt hsw htri hTP ht₀ hTlt hmod
  dsimp only at htri
  -- Part 1: split P = T ∪ (P \ T) and cancel outside vertices z ∈ P \ T
  have hPeq : T ∪ (P \ T) = P := Finset.union_sdiff_of_subset hTP
  have hdisj : Disjoint T (P \ T) := Finset.disjoint_sdiff
  have ht₀_not : t₀ ∉ P \ T := by simp [ht₀]
  have hout_eq : ∀ z ∈ P \ T,
      avail K d P z = avail K d (insert t₀ (P \ T)) z := by
    intro z hz
    have hzP : z ∈ P := (Finset.mem_sdiff.mp hz).1
    have hzT : z ∉ T := (Finset.mem_sdiff.mp hz).2
    ext i
    simp only [avail, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hi, hall⟩ => ⟨hi, fun w hw hwz => hall w ?_ hwz⟩,
      fun ⟨hi, hall⟩ => ⟨hi, fun w hw hwz => ?_⟩⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hTP ht₀
      · exact (Finset.mem_sdiff.mp hw).1
    · by_cases hwT : w ∈ T
      · have hdw : d w z = d t₀ z := hmod z hzP hzT w hwT
        have htz : t₀ ≠ z := fun h => hzT (h ▸ ht₀)
        have hmod_eq : d z w % K = d z t₀ % K := by
          rw [mod_K_symm (hsw z hzP w hw hwz.symm), hdw, ← mod_K_symm (hsw z hzP t₀ (hTP ht₀) htz.symm)]
        rw [hmod_eq]
        exact hall t₀ (Finset.mem_insert_self _ _) htz
      · exact hall w (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hw, hwT⟩)) hwz
  change ∑ v ∈ P, 2 ^ indep K (avail K d P v) ≤
    ∑ v ∈ insert t₀ (P \ T), 2 ^ indep K (avail K d (insert t₀ (P \ T)) v)
  have hsum_P : ∑ v ∈ P, 2 ^ indep K (avail K d P v) =
      ∑ v ∈ T, 2 ^ indep K (avail K d P v) + ∑ v ∈ P \ T, 2 ^ indep K (avail K d P v) := by
    rw [← Finset.sum_union hdisj, hPeq]
  rw [hsum_P, Finset.sum_insert ht₀_not]
  have hsum_out : ∑ v ∈ P \ T, 2 ^ indep K (avail K d P v) =
      ∑ v ∈ P \ T, 2 ^ indep K (avail K d (insert t₀ (P \ T)) v) :=
    Finset.sum_congr rfl (fun z hz => by rw [hout_eq z hz])
  rw [hsum_out]
  refine Nat.add_le_add_right ?_ _
  -- Trivial case T.card ≤ 1
  by_cases hT2 : T.card ≤ 1
  · have hT1 : T.card = 1 := le_antisymm hT2 (Finset.card_pos.mpr ⟨t₀, ht₀⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hT1
    have hxt₀ : t₀ = x := Finset.mem_singleton.mp (hx ▸ ht₀)
    subst hxt₀
    have hPe : insert t₀ (P \ T) = P := by
      rw [hx]; ext v; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun hv => hv ▸ hTP ht₀) And.left, fun hv => by by_cases h : v = t₀ <;> tauto⟩
    rw [hPe, hx, Finset.sum_singleton]
  push_neg at hT2
  classical
  -- Part 2: pick z₀ ∈ P \ T and rotate by b₀ := d t₀ z₀
  have hPT_ne : (P \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTP]
    omega
  obtain ⟨z₀, hz₀⟩ := hPT_ne
  have hz₀P : z₀ ∈ P := (Finset.mem_sdiff.mp hz₀).1
  have hz₀T : z₀ ∉ T := (Finset.mem_sdiff.mp hz₀).2
  set b₀ : ℕ := d t₀ z₀
  have hb₀_lt : b₀ < 2 * K := hlt t₀ (hTP ht₀) z₀ hz₀P
  have hb₀K : b₀ % K < K := Nat.mod_lt b₀ (by omega)
  let rot : ℕ → ℕ := fun i => (i + K - b₀ % K) % K
  let d' : Fin N → Fin N → ℕ := fun x y => (d x y + 2 * K - b₀) % (2 * K)
  have hd'_lt : ∀ x ∈ P, ∀ y ∈ P, d' x y < 2 * K := fun _ _ _ _ => Nat.mod_lt _ (by omega)
  have hd'_sw : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x := by
    intro x hx y hy hxy
    have h1 := hlt x (hTP hx) y (hTP hy)
    have h2 := hlt y (hTP hy) x (hTP hx)
    have h3 := hsw x (hTP hx) y (hTP hy) hxy
    simp only [d', tw_mod hb₀_lt h1, tw_mod hb₀_lt h2]
    rcases h3 with h3 | h3 <;> split_ifs <;> omega
  have hd'_mem_A : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d x y % K ∈ avail K d (insert t₀ (P \ T)) t₀ := by
    intro x hx y hy hxy
    rw [avail, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), fun z hz hzt₀ => ?_⟩
    have hzPT : z ∈ P \ T := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd rfl hzt₀
      · exact hz
    have hzP : z ∈ P := (Finset.mem_sdiff.mp hzPT).1
    have hzT : z ∉ T := (Finset.mem_sdiff.mp hzPT).2
    have hxz : x ≠ z := fun h => hzT (h ▸ hx)
    have hyz : y ≠ z := fun h => hzT (h ▸ hy)
    have htr := htri x (hTP hx) y (hTP hy) z hzP hxy hyz hxz
    have hdyz : d y z = d t₀ z := hmod z hzP hzT y hy
    have hdxz : d x z = d t₀ z := hmod z hzP hzT x hx
    have hdzx : d z x + K = d t₀ z ∨ d t₀ z + K = d z x := by
      rw [← hdxz]; exact hsw x (hTP hx) z hzP hxz
    rw [hdyz] at htr
    exact tri_mod_range hK (hlt x (hTP hx) y (hTP hy)) (hlt t₀ (hTP ht₀) z hzP)
      (hlt z hzP x (hTP hx)) htr hdzx
  let A' : Finset ℕ := (avail K d (insert t₀ (P \ T)) t₀).image rot
  have hA'_bounds : ∀ i' ∈ A', 2 ≤ i' ∧ i' + 2 ≤ K := by
    intro i' hi'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    have hiK : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hz₀_in : z₀ ∈ insert t₀ (P \ T) := Finset.mem_insert_of_mem hz₀
    have hz₀_ne : z₀ ≠ t₀ := fun h => hz₀T (h ▸ ht₀)
    have hcd := (Finset.mem_filter.mp hi).2 z₀ hz₀_in hz₀_ne
    have hrot0 : rot (b₀ % K) = 0 := by simp [rot, Nat.add_sub_cancel]
    have hcd' : 2 ≤ cd K (rot i) 0 := by
      rw [← hrot0]
      change 2 ≤ cd K ((i + K - b₀ % K) % K) ((b₀ % K + K - b₀ % K) % K)
      rw [cd_rot hb₀K hiK hb₀K]
      exact hcd
    exact (cd_zero_iff (Nat.mod_lt _ (by omega))).mp hcd'
  have hd'_range : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (2 ≤ d' x y ∧ d' x y + 2 ≤ K) ∨ (K + 2 ≤ d' x y ∧ d' x y + 2 ≤ 2 * K) := by
    intro x hx y hy hxy
    have hmem : d' x y % K ∈ A' := by
      rw [← rot_mod_2K (by omega) hb₀_lt (hlt x (hTP hx) y (hTP hy))]
      exact Finset.mem_image_of_mem rot (hd'_mem_A x hx y hy hxy)
    have hb := hA'_bounds _ hmem
    have hlt' := hd'_lt x (hTP hx) y (hTP hy)
    by_cases hltK : d' x y < K
    · rw [Nat.mod_eq_of_lt hltK] at hb; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hb; omega
  -- Part 3: strict total order on T via ltT x y ↔ x ≠ y ∧ d' x y < K
  let ltT : T → T → Prop := fun x y => x ≠ y ∧ d' x.1 y.1 < K
  have hltT_irrefl : ∀ x : T, ¬ ltT x x := fun x h => h.1 rfl
  have hltT_total : ∀ {x y : T}, x ≠ y → ltT x y ∨ ltT y x := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rcases hd'_range x.1 x.2 y.1 y.2 hne with h | h
    · exact Or.inl ⟨hxy, by omega⟩
    · have hsw' := hd'_sw x.1 x.2 y.1 y.2 hne
      have hlt_yx := hd'_lt y.1 (hTP y.2) x.1 (hTP x.2)
      exact Or.inr ⟨hxy.symm, by omega⟩
  have hltT_asym : ∀ {x y : T}, ltT x y → ¬ ltT y x := by
    intro x y h1 h2
    have hne : x.1 ≠ y.1 := fun h => h1.1 (Subtype.ext h)
    have hsw' := hd'_sw x.1 x.2 y.1 y.2 hne
    have h1lt := h1.2; have h2lt := h2.2
    omega
  have hltT_trans : ∀ {x y z : T}, ltT x y → ltT y z → ltT x z := by
    intro x y z hxy hyz
    have hxz : x ≠ z := fun h => hltT_asym hxy (h ▸ hyz)
    rcases hltT_total hxz with h | hzx
    · exact h
    · exfalso
      have hne1 : x.1 ≠ y.1 := fun h => hxy.1 (Subtype.ext h)
      have hne2 : y.1 ≠ z.1 := fun h => hyz.1 (Subtype.ext h)
      have hne3 : x.1 ≠ z.1 := fun h => hxz (Subtype.ext h)
      have htr := htri x.1 (hTP x.2) y.1 (hTP y.2) z.1 (hTP z.2) hne1 hne2 hne3
      rw [← rot_turn_eq hb₀_lt (hlt x.1 (hTP x.2) y.1 (hTP y.2)) (hlt y.1 (hTP y.2) z.1 (hTP z.2)),
          ← rot_turn_eq hb₀_lt (hlt y.1 (hTP y.2) z.1 (hTP z.2)) (hlt z.1 (hTP z.2) x.1 (hTP x.2)),
          ← rot_turn_eq hb₀_lt (hlt z.1 (hTP z.2) x.1 (hTP x.2)) (hlt x.1 (hTP x.2) y.1 (hTP y.2))] at htr
      have ha := hd'_range x.1 x.2 y.1 y.2 hne1
      have hb := hd'_range y.1 y.2 z.1 z.2 hne2
      have hc := hd'_range z.1 z.2 x.1 x.2 hne3.symm
      have ha' : 2 ≤ d' x.1 y.1 ∧ d' x.1 y.1 + 2 ≤ K := by have := hxy.2; omega
      have hb' : 2 ≤ d' y.1 z.1 ∧ d' y.1 z.1 + 2 ≤ K := by have := hyz.2; omega
      have hc' : 2 ≤ d' z.1 x.1 ∧ d' z.1 x.1 + 2 ≤ K := by have := hzx.2; omega
      rw [tw_mod (by omega : d' x.1 y.1 < 2 * K) (by omega : d' y.1 z.1 < 2 * K),
          tw_mod (by omega : d' y.1 z.1 < 2 * K) (by omega : d' z.1 x.1 < 2 * K),
          tw_mod (by omega : d' z.1 x.1 < 2 * K) (by omega : d' x.1 y.1 < 2 * K)] at htr
      rcases htr with htr | htr <;> split_ifs at htr <;> omega
  -- Sort T into Fin m
  let m := T.card
  let rankVal : T → ℕ := fun x => (Finset.univ.filter (fun u : T => ltT u x)).card
  have hrank_lt : ∀ x : T, rankVal x < m := by
    intro x
    have hss : Finset.univ.filter (fun u : T => ltT u x) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : x ∈ Finset.univ.filter (fun u : T => ltT u x) := by rw [heq]; exact Finset.mem_univ x
      exact hltT_irrefl x (Finset.mem_filter.mp hmem).2
    simpa [rankVal, m, Fintype.card_coe] using Finset.card_lt_card hss
  let rankFn : T → Fin m := fun x => ⟨rankVal x, hrank_lt x⟩
  have hrank_mono : ∀ {x y : T}, ltT x y → rankFn x < rankFn y := by
    intro x y hxy
    change rankVal x < rankVal y
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hltT_trans (Finset.mem_filter.mp hu).2 hxy⟩,
      fun heq => ?_⟩
    have hmem : x ∈ Finset.univ.filter (fun u : T => ltT u y) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
    rw [← heq] at hmem
    exact hltT_irrefl x (Finset.mem_filter.mp hmem).2
  have hrank_bij : Function.Bijective rankFn := by
    refine (Fintype.bijective_iff_injective_and_card rankFn).mpr ⟨fun x y h => ?_, by simp [m, Fintype.card_coe]⟩
    by_contra hne
    rcases hltT_total hne with hlt | hgt
    · exact (ne_of_lt (hrank_mono hlt)) h
    · exact (ne_of_gt (hrank_mono hgt)) h
  let e : Fin m ≃ T := (Equiv.ofBijective rankFn hrank_bij).symm
  have he_lt : ∀ {i j : Fin m}, i < j → ltT (e i) (e j) := by
    intro i j hij
    have hne : e i ≠ e j := fun h => ne_of_lt hij (e.injective h)
    rcases hltT_total hne with h | hgt
    · exact h
    · exfalso
      have h1 := hrank_mono hgt
      have h2 : rankFn (e j) = j := (Equiv.ofBijective rankFn hrank_bij).apply_symm_apply j
      have h3 : rankFn (e i) = i := (Equiv.ofBijective rankFn hrank_bij).apply_symm_apply i
      rw [h2, h3] at h1
      exact not_lt_of_gt hij h1
  let a : Fin m → Fin m → Fin K := fun i j =>
    if hij : i < j then ⟨d' (e i).1 (e j).1, (he_lt hij).2⟩ else ⟨0, by omega⟩
  have ha_bounds : ∀ {i j : Fin m}, i < j → 2 ≤ (a i j).val ∧ (a i j).val + 2 ≤ K := by
    intro i j hij
    simp only [a, dif_pos hij]
    have hne : (e i).1 ≠ (e j).1 := fun h => (he_lt hij).1 (Subtype.ext h)
    have hr := hd'_range (e i).1 (e i).2 (e j).1 (e j).2 hne
    have hlt' := (he_lt hij).2
    omega
  have ha_mem_A' : ∀ {i j : Fin m}, i < j → (a i j).val ∈ A' := by
    intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => (he_lt hij).1 (Subtype.ext h)
    have hmem : d' (e i).1 (e j).1 % K ∈ A' := by
      rw [← rot_mod_2K (by omega) hb₀_lt (hlt (e i).1 (hTP (e i).2) (e j).1 (hTP (e j).2))]
      exact Finset.mem_image_of_mem rot (hd'_mem_A (e i).1 (e i).2 (e j).1 (e j).2 hne)
    simpa only [a, dif_pos hij, Nat.mod_eq_of_lt (he_lt hij).2] using hmem
  have hNZ : ∀ i j k : Fin m, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j := by
    intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have hne1 : (e i).1 ≠ (e j).1 := fun h => (he_lt hij).1 (Subtype.ext h)
    have hne2 : (e j).1 ≠ (e k).1 := fun h => (he_lt hjk).1 (Subtype.ext h)
    have hne3 : (e i).1 ≠ (e k).1 := fun h => (he_lt hik).1 (Subtype.ext h)
    have htr := htri (e i).1 (hTP (e i).2) (e j).1 (hTP (e j).2) (e k).1 (hTP (e k).2) hne1 hne2 hne3
    rw [← rot_turn_eq hb₀_lt (hlt (e i).1 (hTP (e i).2) (e j).1 (hTP (e j).2))
          (hlt (e j).1 (hTP (e j).2) (e k).1 (hTP (e k).2))] at htr
    have hb1 := ha_bounds hij
    have hb2 := ha_bounds hjk
    simp only [a, dif_pos hij, dif_pos hjk] at hb1 hb2 ⊢
    rw [tw_mod (by omega : d' (e i).1 (e j).1 < 2 * K) (by omega : d' (e j).1 (e k).1 < 2 * K)] at htr
    rcases htr with htr | htr <;> split_ifs at htr <;> omega
  have hWAR : ∀ j k₁ k₂ : Fin m, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = K - 1) := by
    intro j k₁ _ hj1 _ ⟨h0, _⟩
    have := (ha_bounds hj1).1; omega
  have hWAL : ∀ i₁ i₂ j : Fin m, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = K - 1) := by
    intro i₁ _ j hi1 _ ⟨h0, _⟩
    have := (ha_bounds hi1).1; omega
  -- Part 4: greedy MIS X of A' and upper bound indep K (A'_{e idx}) ≤ (X_free idx).card
  let G : List ℕ := greedyAux A' (List.range' 0 K) false
  let X : Finset ℕ := G.toFinset
  have hG_pw : G.Pairwise (fun x y => x + 2 ≤ y) := greedyAux_pairwise A' 0 K false
  have hX_sub : X ⊆ A' := fun x hx => greedyAux_mem_A A' _ false x (List.mem_toFinset.mp hx)
  have hX_cd : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ cd K i j := by
    intro i hi j hj hij
    rw [cd_ge_two_iff_linear (hA'_bounds i (hX_sub hi)) (hA'_bounds j (hX_sub hj))]
    have hpw := List.pairwise_iff_getElem.mp hG_pw
    obtain ⟨idx_i, hidx_i, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hi)
    obtain ⟨idx_j, hidx_j, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hj)
    rcases lt_trichotomy idx_i idx_j with hlt | heq | hgt
    · exact Or.inl (hpw idx_i idx_j hidx_i hidx_j hlt)
    · exact absurd (by subst heq; rfl) hij
    · exact Or.inr (hpw idx_j idx_i hidx_j hidx_i hgt)
  have hX_le_indep : X.card ≤ indep K A' :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX_sub, hX_cd⟩)
  have hX_cover : ∀ y ∈ A', ∃ x ∈ X, y = x ∨ y = x + 1 := by
    intro y hy
    have hyK : y < K := by have := hA'_bounds y hy; omega
    obtain ⟨x, hx, hxy⟩ := greedyAux_cover A' K 0 y hy (Nat.zero_le y) (by simpa using hyK)
    exact ⟨x, List.mem_toFinset.mpr hx, hxy⟩
  let X_free : Fin m → Finset ℕ := fun idx =>
    X.filter (fun x =>
      (∀ i : Fin m, i < idx → x + 1 ≠ (a i idx).val ∧ x + 1 ≠ (a i idx).val + 1) ∧
      (∀ k : Fin m, idx < k → x + 1 ≠ (a idx k).val ∧ x + 1 ≠ (a idx k).val + 1))
  have hfree_bound : ∀ idx : Fin m, indep K (avail K d P (e idx).1) ≤ (X_free idx).card := by
    intro idx
    have hA_sub_range : avail K d P (e idx).1 ⊆ Finset.range K := Finset.filter_subset _ _
    rw [← indep_image_rot hb₀K hA_sub_range]
    refine Finset.sup_le fun Y hY => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hY
    obtain ⟨hYsub, hYcd⟩ := hY
    have hY_in_A' : ∀ y ∈ Y, y ∈ A' := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hYsub hy)
      refine Finset.mem_image_of_mem rot ?_
      rw [avail, Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun w hw hwt₀ => ?_⟩
      have hwPT : w ∈ P \ T := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwt₀
        · exact hw
      have hwP : w ∈ P := (Finset.mem_sdiff.mp hwPT).1
      have hwT : w ∉ T := (Finset.mem_sdiff.mp hwPT).2
      have hwe : w ≠ (e idx).1 := fun h => hwT (h ▸ (e idx).2)
      have hdw : d (e idx).1 w = d t₀ w := hmod w hwP hwT (e idx).1 (e idx).2
      rw [← hdw]
      exact hi.2 w hwP hwe
    choose f hfX hf_eq using fun (y : ℕ) (hy : y ∈ Y) => hX_cover y (hY_in_A' y hy)
    let φ : ℕ → ℕ := fun y => if hy : y ∈ Y then f y hy else 0
    have hφ_maps : Set.MapsTo φ Y (X_free idx) := by
      intro y hy
      have hy' : y ∈ Y := Finset.mem_coe.mp hy
      have hfx : φ y ∈ X := by simp only [φ, dif_pos hy']; exact hfX y hy'
      have hfeq : y = φ y ∨ y = φ y + 1 := by simp only [φ, dif_pos hy']; exact hf_eq y hy'
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hfx, ⟨fun i hi => ?_, fun k hk => ?_⟩⟩
      · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp (hYsub hy)
        have hi₀K : i₀ < K := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1
        have hne : (e i).1 ≠ (e idx).1 := fun h => (he_lt hi).1 (Subtype.ext h)
        have hcd := (Finset.mem_filter.mp hi₀).2 (e i).1 (hTP (e i).2) hne
        have hcd' : 2 ≤ cd K (rot i₀) (a i idx).val := by
          have h1 : rot (d (e idx).1 (e i).1 % K) = (a i idx).val := by
            rw [mod_K_symm (hsw (e idx).1 (hTP (e idx).2) (e i).1 (hTP (e i).2) hne.symm)]
            dsimp only [rot]
            rw [rot_mod_2K (by omega) hb₀_lt (hlt (e i).1 (hTP (e i).2) (e idx).1 (hTP (e idx).2))]
            simp only [a, dif_pos hi]
            exact Nat.mod_eq_of_lt (he_lt hi).2
          rw [← h1]
          exact (cd_rot hb₀K hi₀K (Nat.mod_lt _ (by omega))).symm ▸ hcd
        have hlin := (cd_ge_two_iff_linear (hA'_bounds _ (hY_in_A' _ hy)) (ha_bounds hi)).mp hcd'
        omega
      · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp (hYsub hy)
        have hi₀K : i₀ < K := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1
        have hne : (e k).1 ≠ (e idx).1 := fun h => (he_lt hk).1 (Subtype.ext h.symm)
        have hcd := (Finset.mem_filter.mp hi₀).2 (e k).1 (hTP (e k).2) hne
        have hcd' : 2 ≤ cd K (rot i₀) (a idx k).val := by
          have h1 : rot (d (e idx).1 (e k).1 % K) = (a idx k).val := by
            dsimp only [rot]
            rw [rot_mod_2K (by omega) hb₀_lt (hlt (e idx).1 (hTP (e idx).2) (e k).1 (hTP (e k).2))]
            simp only [a, dif_pos hk]
            exact Nat.mod_eq_of_lt (he_lt hk).2
          rw [← h1]
          exact (cd_rot hb₀K hi₀K (Nat.mod_lt _ (by omega))).symm ▸ hcd
        have hlin := (cd_ge_two_iff_linear (hA'_bounds _ (hY_in_A' _ hy)) (ha_bounds hk)).mp hcd'
        omega
    have hφ_inj : Set.InjOn φ Y := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hy₁' : y₁ ∈ Y := Finset.mem_coe.mp hy₁
      have hy₂' : y₂ ∈ Y := Finset.mem_coe.mp hy₂
      by_contra hne
      have h1 : y₁ = φ y₁ ∨ y₁ = φ y₁ + 1 := by simp only [φ, dif_pos hy₁']; exact hf_eq y₁ hy₁'
      have h2 : y₂ = φ y₂ ∨ y₂ = φ y₂ + 1 := by simp only [φ, dif_pos hy₂']; exact hf_eq y₂ hy₂'
      have hlin := (cd_ge_two_iff_linear (hA'_bounds y₁ (hY_in_A' y₁ hy₁))
        (hA'_bounds y₂ (hY_in_A' y₂ hy₂))).mp (hYcd y₁ hy₁ y₂ hy₂ hne)
      omega
    exact Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  -- Part 5: bstar cylinders on (X → Bool)
  let F_sub : Fin m → Finset X := fun idx => Finset.univ.filter (fun x : X => x.1 ∈ X_free idx)
  have hF_card : ∀ idx : Fin m, (F_sub idx).card = (X_free idx).card := by
    intro idx
    have hsub : X_free idx ⊆ X := Finset.filter_subset _ _
    have hbij : (F_sub idx).card = (X_free idx).card := by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hsub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    exact hbij
  let Cyl : Fin m → Finset (X → Bool) := fun idx =>
    Finset.univ.filter (fun g : X → Bool =>
      ∀ x : X, x ∉ F_sub idx → g x = OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar K m a idx (x.1 + 1))
  have hCyl_card : ∀ idx : Fin m, (Cyl idx).card = 2 ^ (X_free idx).card := by
    intro idx
    rw [cylinder_card (F_sub idx) (fun x => OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar K m a idx (x.1 + 1)), hF_card idx]
  have hCyl_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Cyl := by
    intro i _ j _ hij
    change Disjoint (Cyl i) (Cyl j)
    rw [Finset.disjoint_left]
    intro g hgi hgj
    have hcontra : ∀ {p q : Fin m}, p < q → g ∈ Cyl p → g ∈ Cyl q → False := by
      intro p q hpq hgp hgq
      obtain ⟨x, hxX, hax⟩ := hX_cover (a p q).val (ha_mem_A' hpq)
      have hx_not_p : (⟨x, hxX⟩ : X) ∉ F_sub p := by
        intro h
        have h1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.2 q hpq)
        dsimp only at h1
        omega
      have hx_not_q : (⟨x, hxX⟩ : X) ∉ F_sub q := by
        intro h
        have h1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.1 p hpq)
        dsimp only at h1
        omega
      have hgp_val := (Finset.mem_filter.mp hgp).2 ⟨x, hxX⟩ hx_not_p
      have hgq_val := (Finset.mem_filter.mp hgq).2 ⟨x, hxX⟩ hx_not_q
      dsimp only at hgp_val hgq_val
      have hbl := OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_left K m a hNZ hWAL (by omega) hpq
      have hbr := OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.bstar_right K m a hNZ hWAR (by omega) hpq
      rcases hax with hax | hax
      · rw [hax] at hbl hbr
        rw [hbl.2] at hgp_val
        rw [hbr.2] at hgq_val
        exact Bool.noConfusion (hgp_val.symm.trans hgq_val)
      · rw [hax] at hbl hbr
        rw [hbl.1] at hgp_val
        rw [hbr.1] at hgq_val
        exact Bool.noConfusion (hgp_val.symm.trans hgq_val)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcontra hlt hgi hgj
    · exact hcontra hgt hgj hgi
  -- Part 6: combine sum bounds
  have hsum_T : ∑ t ∈ T, 2 ^ indep K (avail K d P t) =
      ∑ idx : Fin m, 2 ^ indep K (avail K d P (e idx).1) := by
    rw [← Finset.sum_attach T (fun t => 2 ^ indep K (avail K d P t))]
    exact (Equiv.sum_comp e (fun t : T => 2 ^ indep K (avail K d P t.1))).symm
  have hA_orig : indep K A' = indep K (avail K d (insert t₀ (P \ T)) t₀) :=
    indep_image_rot hb₀K (Finset.filter_subset _ _)
  calc ∑ t ∈ T, 2 ^ indep K (avail K d P t)
      = ∑ idx : Fin m, 2 ^ indep K (avail K d P (e idx).1) := hsum_T
    _ ≤ ∑ idx : Fin m, 2 ^ (X_free idx).card :=
        Finset.sum_le_sum (fun idx _ => Nat.pow_le_pow_right (by omega) (hfree_bound idx))
    _ = ∑ idx : Fin m, (Cyl idx).card :=
        Finset.sum_congr rfl (fun idx _ => (hCyl_card idx).symm)
    _ = (Finset.univ.biUnion Cyl).card := (Finset.card_biUnion hCyl_disj).symm
    _ ≤ (Finset.univ : Finset (X → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ X.card := by simp [Fintype.card_coe]
    _ ≤ 2 ^ indep K A' := Nat.pow_le_pow_right (by omega) hX_le_indep
    _ = 2 ^ indep K (avail K d (insert t₀ (P \ T)) t₀) := by rw [hA_orig]
