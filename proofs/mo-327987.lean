-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_327987

namespace MO327987Proof

section ModPart2

open Subgroup
open scoped commutatorElement

namespace Part2

section DerivedHelpers

lemma derivedSeries_le_of_map_eq_bot {G H : Type} [Group G] [Group H]
    (f : G →* H) {n : ℕ} (h : derivedSeries H n = ⊥) :
    derivedSeries G n ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff]
  exact le_bot_iff.mp ((map_derivedSeries_le_derivedSeries f n).trans h.le)

lemma derivedSeries_add_eq_bot {G : Type} [Group G] {m n : ℕ} {K : Subgroup G}
    (hm : derivedSeries G m ≤ K) (hn : derivedSeries K n = ⊥) :
    derivedSeries G (m + n) = ⊥ := by
  rw [eq_bot_iff]
  have h1 : ∀ k, derivedSeries G (m + k) ≤ (derivedSeries K k).map K.subtype := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, derivedSeries_zero]
      intro x hx
      exact ⟨⟨x, hm hx⟩, trivial, rfl⟩
    | succ k ih =>
      rw [← Nat.add_assoc, derivedSeries_succ, derivedSeries_succ, map_commutator]
      exact commutator_mono ih ih
  simpa [hn] using h1 n

lemma derivedSeries_one_eq_bot_iff_isMulCommutative {G : Type} [Group G] :
    derivedSeries G 1 = ⊥ ↔ IsMulCommutative G := by
  rw [derivedSeries_one]
  change ⁅(⊤ : Subgroup G), ⊤⁆ = ⊥ ↔ IsMulCommutative G
  rw [commutator_self_eq_bot_iff]
  constructor
  · intro h
    exact ⟨⟨fun a b => congrArg Subtype.val (h.is_comm.comm ⟨a, trivial⟩ ⟨b, trivial⟩)⟩⟩
  · intro h
    exact ⟨⟨fun a b => Subtype.ext (h.is_comm.comm a.1 b.1)⟩⟩

lemma derivedSeries_add_eq_bot_of_quotient {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] {m n : ℕ}
    (hq : derivedSeries (G ⧸ N) m = ⊥) (hn : derivedSeries N n = ⊥) :
    derivedSeries G (m + n) = ⊥ := by
  have hm : derivedSeries G m ≤ N := by
    have := derivedSeries_le_of_map_eq_bot (QuotientGroup.mk' N) hq
    simpa [QuotientGroup.ker_mk'] using this
  exact derivedSeries_add_eq_bot hm hn

end DerivedHelpers

section Fitting

lemma normal_sup_of_normal {G : Type} [Group G] (M N : Subgroup G) [hM : M.Normal] [hN : N.Normal] :
    (M ⊔ N).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.sup_eq_closure] at hx ⊢
  refine Subgroup.closure_induction (p := fun x _ => g * x * g⁻¹ ∈ Subgroup.closure (M ∪ N : Set G))
    ?_ ?_ ?_ ?_ hx
  · rintro y (hyM | hyN)
    · exact Subgroup.subset_closure (Or.inl (hM.conj_mem y hyM g))
    · exact Subgroup.subset_closure (Or.inr (hN.conj_mem y hyN g))
  · simp
  · intro a b _ _ ha hb
    have hmul := Subgroup.mul_mem _ ha hb
    simpa [mul_assoc] using hmul
  · intro a _ ha
    have hinv := Subgroup.inv_mem _ ha
    simpa [mul_assoc] using hinv

lemma normal_iSup_of_normal {G : Type} [Group G] {ι : Sort*} (H : ι → Subgroup G)
    (hH : ∀ i, (H i).Normal) : (⨆ i, H i).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.iSup_eq_closure] at hx ⊢
  refine Subgroup.closure_induction
    (p := fun x _ => g * x * g⁻¹ ∈ Subgroup.closure (⋃ i, (H i : Set G))) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_iUnion] at hy
    obtain ⟨i, hi⟩ := hy
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, (hH i).conj_mem y hi g⟩)
  · simp
  · intro a b _ _ ha hb
    have hmul := Subgroup.mul_mem _ ha hb
    simpa [mul_assoc] using hmul
  · intro a _ ha
    have hinv := Subgroup.inv_mem _ ha
    simpa [mul_assoc] using hinv

lemma centralizer_normal_of_normal {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal] :
    (Subgroup.centralizer (N : Set G)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro y hy
  have h1 := hx (g⁻¹ * y * g) (by
    simpa [inv_inv] using hN.conj_mem y hy g⁻¹)
  calc y * (g * x * g⁻¹) = g * (g⁻¹ * y * g * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [h1]
    _ = g * x * g⁻¹ * y := by group

lemma commutator_le_of_normal {G : Type} [Group G] {H A B K : Subgroup G} [K.Normal]
    (hA : ⁅H, A⁆ ≤ K) (hB : ⁅H, B⁆ ≤ K) : ⁅H, A ⊔ B⁆ ≤ K := by
  rw [commutator_le]
  intro h hh x hx
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction (p := fun y _ => ⁅h, y⁆ ∈ K) ?_ ?_ ?_ ?_ hx
  · rintro y (hyA | hyB)
    · exact hA (commutator_mem_commutator hh hyA)
    · exact hB (commutator_mem_commutator hh hyB)
  · simp
  · intro a b _ _ ha hb
    rw [commutatorElement_mul_right_eq_mul_conj]
    have hconj : a * ⁅h, b⁆ * a⁻¹ ∈ K := ‹K.Normal›.conj_mem _ hb a
    have hmul : ⁅h, a⁆ * (a * ⁅h, b⁆ * a⁻¹) ∈ K := K.mul_mem ha hconj
    simpa [mul_assoc] using hmul
  · intro a _ ha
    rw [commutatorElement_inv_right, ← commutatorElement_inv]
    simpa [inv_inv] using ‹K.Normal›.conj_mem _ (K.inv_mem ha) a⁻¹

lemma lowerCentralSeries_normal_of_normal {G : Type} [Group G] (M : Subgroup G) [M.Normal]
    (n : ℕ) : (M.lowerCentralSeries n).Normal := by
  induction n with
  | zero => simpa [Subgroup.lowerCentralSeries_zero] using ‹M.Normal›
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_normal _ _

private def fittingGrid {G : Type} [Group G] (M N : Subgroup G) : ℕ → ℕ → Subgroup G
  | 0, 0 => M ⊔ N
  | a + 1, 0 => M.lowerCentralSeries a
  | 0, b + 1 => N.lowerCentralSeries b
  | a + 1, b + 1 => M.lowerCentralSeries a ⊓ N.lowerCentralSeries b

private lemma fittingGrid_normal {G : Type} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]
    (a b : ℕ) : (fittingGrid M N a b).Normal := by
  cases a with
  | zero =>
    cases b with
    | zero => exact normal_sup_of_normal M N
    | succ b => exact lowerCentralSeries_normal_of_normal N b
  | succ a =>
    cases b with
    | zero => exact lowerCentralSeries_normal_of_normal M a
    | succ b =>
      have := lowerCentralSeries_normal_of_normal M a
      have := lowerCentralSeries_normal_of_normal N b
      exact Subgroup.normal_inf_normal _ _

private lemma commutator_fittingGrid_left {G : Type} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] (a b : ℕ) :
    ⁅fittingGrid M N a b, M⁆ ≤ fittingGrid M N (a + 1) b := by
  cases a with
  | zero =>
    cases b with
    | zero => exact commutator_le_right (M ⊔ N) M
    | succ b =>
      have := lowerCentralSeries_normal_of_normal N b
      exact le_inf (commutator_le_right (N.lowerCentralSeries b) M)
        (commutator_le_left (N.lowerCentralSeries b) M)
  | succ a =>
    cases b with
    | zero => rw [fittingGrid, fittingGrid, Subgroup.lowerCentralSeries_succ]
    | succ b =>
      have := lowerCentralSeries_normal_of_normal N b
      refine le_inf ?_ ?_
      · rw [fittingGrid, Subgroup.lowerCentralSeries_succ]
        exact commutator_mono inf_le_left le_rfl
      · exact (commutator_mono inf_le_right le_rfl).trans
          (commutator_le_left (N.lowerCentralSeries b) M)

private lemma commutator_fittingGrid_right {G : Type} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] (a b : ℕ) :
    ⁅fittingGrid M N a b, N⁆ ≤ fittingGrid M N a (b + 1) := by
  cases a with
  | zero =>
    cases b with
    | zero => exact commutator_le_right (M ⊔ N) N
    | succ b => rw [fittingGrid, fittingGrid, Subgroup.lowerCentralSeries_succ]
  | succ a =>
    cases b with
    | zero =>
      have := lowerCentralSeries_normal_of_normal M a
      exact le_inf (commutator_le_left (M.lowerCentralSeries a) N)
        (commutator_le_right (M.lowerCentralSeries a) N)
    | succ b =>
      have := lowerCentralSeries_normal_of_normal M a
      refine le_inf ?_ ?_
      · exact (commutator_mono inf_le_left le_rfl).trans
          (commutator_le_left (M.lowerCentralSeries a) N)
      · rw [fittingGrid, Subgroup.lowerCentralSeries_succ]
        exact commutator_mono inf_le_right le_rfl

lemma isNilpotent_sup_of_normal {G : Type} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [hM : Group.IsNilpotent M] [hN : Group.IsNilpotent N] :
    Group.IsNilpotent (M ⊔ N : Subgroup G) := by
  obtain ⟨c, hc⟩ := (isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup M)).mp
    (Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := M)).symm)
  obtain ⟨d, hd⟩ := (isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup N)).mp
    (Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := N)).symm)
  have hc' : M.lowerCentralSeries c = ⊥ := by
    have h1 := Subgroup.top_subtype_lowerCentralSeries M c
    rw [hc, Subgroup.map_bot] at h1
    exact h1.symm
  have hd' : N.lowerCentralSeries d = ⊥ := by
    have h1 := Subgroup.top_subtype_lowerCentralSeries N d
    rw [hd, Subgroup.map_bot] at h1
    exact h1.symm
  have hgrid : ∀ k : ℕ, (M ⊔ N).lowerCentralSeries k ≤
      ⨆ (a : ℕ) (_ : a ≤ k), fittingGrid M N a (k - a) := by
    intro k
    induction k with
    | zero =>
      simp only [Subgroup.lowerCentralSeries_zero, Nat.le_zero, Nat.sub_zero, iSup_iSup_eq_left]
      rfl
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      set R : Subgroup G := ⨆ (a : ℕ) (_ : a ≤ k + 1), fittingGrid M N a (k + 1 - a)
      have hR_norm : R.Normal :=
        normal_iSup_of_normal _ fun a => normal_iSup_of_normal _ fun _ =>
          fittingGrid_normal M N a (k + 1 - a)
      refine (commutator_mono ih le_rfl).trans ?_
      have hstep : ∀ a ≤ k, ⁅fittingGrid M N a (k - a), M ⊔ N⁆ ≤ R := by
        intro a ha
        refine commutator_le_of_normal ?_ ?_
        · refine (commutator_fittingGrid_left M N a (k - a)).trans ?_
          have h1 : k + 1 - (a + 1) = k - a := by omega
          rw [← h1]
          exact le_iSup₂_of_le (a + 1) (by omega) le_rfl
        · refine (commutator_fittingGrid_right M N a (k - a)).trans ?_
          have h1 : k + 1 - a = (k - a) + 1 := by omega
          rw [← h1]
          exact le_iSup₂_of_le a (by omega) le_rfl
      rw [commutator_le]
      intro x hx y hy
      let P : Subgroup G := {
        carrier := { z | ⁅z, y⁆ ∈ R }
        one_mem' := by simp
        mul_mem' := fun {u v} hu hv => by
          change ⁅u * v, y⁆ ∈ R
          rw [commutatorElement_mul_left_eq_conj_mul]
          exact R.mul_mem (hR_norm.conj_mem _ hv u) hu
        inv_mem' := fun {u} hu => by
          change ⁅u⁻¹, y⁆ ∈ R
          rw [commutatorElement_inv_left, ← commutatorElement_inv]
          simpa [inv_inv] using hR_norm.conj_mem _ (R.inv_mem hu) u⁻¹
      }
      have hle : (⨆ (a : ℕ) (_ : a ≤ k), fittingGrid M N a (k - a)) ≤ P :=
        iSup₂_le fun a ha z hz => hstep a ha (commutator_mem_commutator hz hy)
      exact hle hx
  refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := c + d + 1) ?_
  rw [eq_bot_iff]
  refine (hgrid (c + d + 1)).trans (iSup₂_le fun a ha => ?_)
  by_cases hac : c + 1 ≤ a
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have ha'c : c ≤ a' := by omega
    have hM0 : M.lowerCentralSeries a' = ⊥ :=
      le_bot_iff.mp ((M.lowerCentralSeries_antitone ha'c).trans hc'.le)
    cases c + d + 1 - (a' + 1) with
    | zero => simp [fittingGrid, hM0]
    | succ b' => simp [fittingGrid, hM0]
  · obtain ⟨b', hb'⟩ : ∃ b', c + d + 1 - a = b' + 1 := ⟨c + d - a, by omega⟩
    have hb'd : d ≤ b' := by omega
    have hN0 : N.lowerCentralSeries b' = ⊥ :=
      le_bot_iff.mp ((N.lowerCentralSeries_antitone hb'd).trans hd'.le)
    rw [hb']
    cases a with
    | zero => simp [fittingGrid, hN0]
    | succ a' => simp [fittingGrid, hN0]

def fittingSubgroup (G : Type) [Group G] : Subgroup G :=
  sSup { N : Subgroup G | N.Normal ∧ Group.IsNilpotent N }

lemma le_fittingSubgroup {G : Type} [Group G] {N : Subgroup G}
    [h1 : N.Normal] [h2 : Group.IsNilpotent N] : N ≤ fittingSubgroup G :=
  le_sSup ⟨h1, h2⟩

instance fittingSubgroup_normal (G : Type) [Group G] : (fittingSubgroup G).Normal := by
  unfold fittingSubgroup
  rw [sSup_eq_iSup']
  exact normal_iSup_of_normal _ fun N => N.2.1

instance fittingSubgroup_characteristic (G : Type) [Group G] :
    (fittingSubgroup G).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun φ => ?_
  intro x hx
  have hmap : (fittingSubgroup G).map φ.symm.toMonoidHom ≤ fittingSubgroup G := by
    conv_lhs => unfold fittingSubgroup
    rw [sSup_eq_iSup', Subgroup.map_iSup]
    refine iSup_le fun ⟨N, hN, hNil⟩ => ?_
    have : N.Normal := hN
    have : (N.map φ.symm.toMonoidHom).Normal :=
      Subgroup.Normal.map hN φ.symm.toMonoidHom φ.symm.surjective
    have : Group.IsNilpotent (N.map φ.symm.toMonoidHom) :=
      Group.nilpotent_of_mulEquiv (MulEquiv.subgroupMap φ.symm N)
    exact le_fittingSubgroup (N := N.map φ.symm.toMonoidHom)
  have : φ.symm (φ x) ∈ (fittingSubgroup G).map φ.symm.toMonoidHom := ⟨φ x, hx, rfl⟩
  simpa using hmap this

instance fittingSubgroup_isNilpotent (G : Type) [Group G] [Finite G] :
    Group.IsNilpotent (fittingSubgroup G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter fun N => N.Normal ∧ Group.IsNilpotent N
  have hEq : fittingSubgroup G = S.sup id := by
    unfold fittingSubgroup
    rw [Finset.sup_id_eq_sSup]
    congr 1
    ext N
    simp [S]
  rw [hEq]
  suffices h : ∀ (T : Finset (Subgroup G)),
      (∀ N ∈ T, N.Normal ∧ Group.IsNilpotent N) →
      (T.sup id).Normal ∧ Group.IsNilpotent (T.sup id : Subgroup G) by
    exact (h S (fun N hN => (Finset.mem_filter.mp hN).2)).2
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    change (⊥ : Subgroup G).Normal ∧ Group.IsNilpotent (⊥ : Subgroup G)
    exact ⟨inferInstance, inferInstance⟩
  | @insert A T hAT ih =>
    intro hT
    rw [Finset.sup_insert, id_eq]
    have ⟨hA1, hA2⟩ := hT A (Finset.mem_insert_self A T)
    have ⟨hT1, hT2⟩ := ih (fun N hN => hT N (Finset.mem_insert_of_mem hN))
    exact ⟨normal_sup_of_normal A (T.sup id), isNilpotent_sup_of_normal A (T.sup id)⟩

lemma normal_map_subtype_of_characteristic {G : Type} [Group G] (M : Subgroup G) [hM : M.Normal]
    (K : Subgroup M) [hK : K.Characteristic] : (K.map M.subtype).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨y, hyK, rfl⟩ := hx
  let φ : MulAut M := {
    toFun := fun m => ⟨g * m.1 * g⁻¹, hM.conj_mem m.1 m.2 g⟩
    invFun := fun m => ⟨g⁻¹ * m.1 * g, by simpa [inv_inv] using hM.conj_mem m.1 m.2 g⁻¹⟩
    left_inv := fun m => Subtype.ext (by group)
    right_inv := fun m => Subtype.ext (by group)
    map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  }
  have hy' : φ y ∈ K := by
    have h1 := hK.fixed φ.symm
    have h2 : φ y ∈ K.comap φ.symm.toMonoidHom := by simpa [Subgroup.mem_comap] using hyK
    rwa [h1] at h2
  exact ⟨φ y, hy', rfl⟩

lemma centralizer_fittingSubgroup_le (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  set F := fittingSubgroup G
  set C := Subgroup.centralizer (F : Set G)
  have hC_norm : C.Normal := centralizer_normal_of_normal F
  by_contra hnot
  let q : G →* G ⧸ F := QuotientGroup.mk' F
  set M : Subgroup (G ⧸ F) := C.map q
  have hM_ne : M ≠ ⊥ := by
    intro hM
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hM
    exact hnot hM
  have hM_norm : M.Normal := Subgroup.Normal.map hC_norm q (QuotientGroup.mk'_surjective F)
  have : Group.IsSolvable M := inferInstance
  obtain ⟨k, hk⟩ := (Group.isSolvable_def M).mp inferInstance
  have hex : ∃ n, derivedSeries M n ≠ ⊥ ∧ derivedSeries M (n + 1) = ⊥ := by
    by_contra hall
    push Not at hall
    have hne : ∀ n, derivedSeries M n ≠ ⊥ := by
      intro n
      induction n with
      | zero =>
        rw [derivedSeries_zero]
        intro htop
        apply hM_ne
        rw [eq_bot_iff]
        intro x hx
        have : (⟨x, hx⟩ : M) ∈ (⊤ : Subgroup M) := trivial
        rw [htop, mem_bot] at this
        exact congrArg Subtype.val this
      | succ n ih => exact hall n ih
    exact hne k hk
  obtain ⟨n, hn_ne, hn_bot⟩ := hex
  set A : Subgroup (G ⧸ F) := (derivedSeries M n).map M.subtype
  have hA_le_M : A ≤ M := Subgroup.map_subtype_le _
  have hA_ne : A ≠ ⊥ := by
    intro hA
    apply hn_ne
    rw [eq_bot_iff]
    intro x hx
    have : x.1 ∈ A := ⟨x, hx, rfl⟩
    rw [hA, mem_bot] at this
    exact Subtype.ext this
  have hA_comm : ⁅A, A⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← derivedSeries_succ, hn_bot, Subgroup.map_bot]
  have hA_norm : A.Normal := normal_map_subtype_of_characteristic M (derivedSeries M n)
  set B : Subgroup G := A.comap q ⊓ C
  have hB_norm : B.Normal := Subgroup.normal_inf_normal _ _
  have hB_not_le : ¬ B ≤ F := by
    have hexA : ∃ y ∈ A, y ≠ 1 := by
      by_contra h1
      push Not at h1
      exact hA_ne (eq_bot_iff.mpr h1)
    obtain ⟨y, hyA, hy1⟩ := hexA
    obtain ⟨c, hcC, rfl⟩ := hA_le_M hyA
    intro hBF
    have hcB : c ∈ B := ⟨hyA, hcC⟩
    have hcF : c ∈ F := hBF hcB
    exact hy1 ((QuotientGroup.eq_one_iff c).mpr hcF)
  have hB_comm_le : ⁅B, B⁆ ≤ F ⊓ C := by
    refine le_inf ?_ ?_
    · rw [← QuotientGroup.ker_mk' F, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator]
      have hBA : B.map q ≤ A := (Subgroup.map_mono inf_le_left).trans (Subgroup.map_comap_le q A)
      exact le_bot_iff.mp ((commutator_mono hBA hBA).trans hA_comm.le)
    · exact (commutator_mono inf_le_right inf_le_right).trans (commutator_le_left C C)
  have hB_nil : Group.IsNilpotent B := by
    refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := 2) ?_
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero, eq_bot_iff]
    refine (commutator_mono hB_comm_le inf_le_right).trans ?_
    rw [← eq_bot_iff, commutator_eq_bot_iff_le_centralizer]
    intro x hx y hy
    exact (hy x hx.1).symm
  exact hB_not_le (le_fittingSubgroup (N := B))

end Fitting

section NumberTheory

lemma dvd_of_pow_sub_one_dvd {q a b : ℕ} (hq : 2 ≤ q) (h : (q ^ a - 1) ∣ (q ^ b - 1)) :
    a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    simp only [pow_zero, Nat.sub_self, zero_dvd_iff] at h
    have hb0 : b = 0 := by
      by_contra hb
      have : 1 < q ^ b := one_lt_pow₀ (by omega) hb
      omega
    simp [hb0]
  · have hmod : q ^ (b % a) ≡ 1 [MOD (q ^ a - 1)] := by
      have h1 : q ^ a ≡ 1 [MOD (q ^ a - 1)] := by
        rw [Nat.ModEq]
        have hpos : 1 ≤ q ^ a := Nat.one_le_pow a q (by omega)
        have heq : q ^ a = (q ^ a - 1) + 1 := by omega
        calc q ^ a % (q ^ a - 1) = ((q ^ a - 1) + 1) % (q ^ a - 1) := by rw [← heq]
          _ = 1 % (q ^ a - 1) := Nat.add_mod_left _ _
      have h2 : q ^ (a * (b / a)) ≡ 1 [MOD (q ^ a - 1)] := by
        rw [pow_mul]
        simpa using h1.pow (b / a)
      have h3 : 1 ≡ q ^ b [MOD (q ^ a - 1)] := by
        rw [Nat.modEq_iff_dvd' (Nat.one_le_pow b q (by omega))]
        exact h
      have hdiv : a * (b / a) + b % a = b := Nat.div_add_mod b a
      rw [← hdiv, pow_add] at h3
      have h4 : q ^ (b % a) ≡ q ^ (a * (b / a)) * q ^ (b % a) [MOD (q ^ a - 1)] := by
        simpa using h2.symm.mul_right (q ^ (b % a))
      exact h4.trans h3.symm
    have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
    have hpow_lt : q ^ (b % a) - 1 < q ^ a - 1 := by
      have hlt' : q ^ (b % a) < q ^ a := Nat.pow_lt_pow_right (by omega) hlt
      have h1 : 1 ≤ q ^ (b % a) := Nat.one_le_pow _ _ (by omega)
      omega
    have hdvd : (q ^ a - 1) ∣ (q ^ (b % a) - 1) := by
      rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]
      exact hmod.symm
    have hzero : q ^ (b % a) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hpow_lt
    have hrem : b % a = 0 := by
      by_contra hr
      have : 1 < q ^ (b % a) := one_lt_pow₀ (by omega) hr
      omega
    exact Nat.dvd_of_mod_eq_zero hrem

lemma geom_mul_sub_one (x k : ℕ) : (∑ i ∈ Finset.range k, x ^ i) * (x - 1) = x ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    rcases eq_or_ne x 0 with rfl | hx
    · cases k <;> simp
    · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
      have hxk : 1 ≤ x ^ k := Nat.one_le_pow k x hx1
      have hle : x ^ k ≤ x ^ k * x := Nat.le_mul_of_pos_right _ hx1
      rw [mul_tsub, mul_one, pow_succ]
      omega

lemma prime_pow_of_prime_quot {q p n m : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hm : 1 ≤ m) (h : q ^ n - 1 = p * (q ^ m - 1)) :
    ∃ k e : ℕ, k.Prime ∧ n = k ^ (e + 1) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hm_dvd : m ∣ n := dvd_of_pow_sub_one_dvd hq2 ⟨p, by rw [mul_comm, h]⟩
  obtain ⟨k, rfl⟩ := hm_dvd
  have hqm_pos : 0 < q ^ m - 1 := by
    have : 1 < q ^ m := one_lt_pow₀ (by omega) (by omega)
    omega
  have hk2 : 2 ≤ k := by
    by_contra hk
    interval_cases k
    · simp only [mul_zero, pow_zero, Nat.sub_self] at h
      have hpos : 0 < p * (q ^ m - 1) := Nat.mul_pos hp.pos hqm_pos
      omega
    · rw [mul_one] at h
      have hp1 : p = 1 := by nlinarith
      exact hp.ne_one hp1
  have hk_prime : k.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨hk2, fun d hd2 hdlt hd => ?_⟩
    obtain ⟨e, rfl⟩ := hd
    have he2 : 2 ≤ e := by
      rcases eq_or_ne e 0 with rfl | he0
      · simp at hk2
      · rcases eq_or_ne e 1 with rfl | he1
        · simp at hdlt
        · omega
    let A := ∑ i ∈ Finset.range d, (q ^ m) ^ i
    let B := ∑ i ∈ Finset.range e, (q ^ (m * d)) ^ i
    have hAB : p = A * B := by
      have h1 : (A * B) * (q ^ m - 1) = q ^ (m * (d * e)) - 1 := by
        calc (A * B) * (q ^ m - 1) = B * (A * (q ^ m - 1)) := by ring
          _ = B * ((q ^ m) ^ d - 1) := by rw [geom_mul_sub_one]
          _ = B * (q ^ (m * d) - 1) := by rw [pow_mul]
          _ = (q ^ (m * d)) ^ e - 1 := geom_mul_sub_one _ _
          _ = q ^ (m * (d * e)) - 1 := by rw [← pow_mul, mul_assoc]
      have h2 : p * (q ^ m - 1) = (A * B) * (q ^ m - 1) := by rw [← h, h1]
      exact Nat.eq_of_mul_eq_mul_right hqm_pos h2
    have hA2 : 2 ≤ A := by
      have h0 : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have h1 : (1 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have hsum : (q ^ m) ^ 0 + (q ^ m) ^ 1 ≤ A := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (q ^ m) ^ i) hsub
          (fun _ _ _ => Nat.zero_le _)
        simpa [A, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hle
      have : 2 ≤ q ^ m := by
        calc 2 ≤ q := hq2
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
      simp only [pow_zero, pow_one] at hsum
      omega
    have hB2 : 2 ≤ B := by
      have h0 : (0 : ℕ) ∈ Finset.range e := Finset.mem_range.mpr (by omega)
      have h1 : (1 : ℕ) ∈ Finset.range e := Finset.mem_range.mpr (by omega)
      have hsum : (q ^ (m * d)) ^ 0 + (q ^ (m * d)) ^ 1 ≤ B := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range e := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (q ^ (m * d)) ^ i) hsub
          (fun _ _ _ => Nat.zero_le _)
        simpa [B, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hle
      have hmd : 1 ≤ m * d := Nat.mul_pos (by omega) (by omega)
      have : 2 ≤ q ^ (m * d) := by
        calc 2 ≤ q := hq2
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (m * d) := Nat.pow_le_pow_right (by omega) hmd
      simp only [pow_zero, pow_one] at hsum
      omega
    rcases hp.eq_one_or_self_of_dvd A ⟨B, hAB⟩ with hA1 | hAp
    · omega
    · rw [hAp] at hAB
      have : B = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hAB.symm)
      omega
  have hm_pow : ∀ l : ℕ, l.Prime → l ∣ m → l = k := by
    intro l hl hlm
    by_contra hlk
    obtain ⟨s, rfl⟩ := hlm
    have hs : 1 ≤ s := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simp at hm
      · omega
    set x := q ^ s
    have hx2 : 2 ≤ x := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ s := Nat.pow_le_pow_right (by omega) hs
    have hEq : p * (x ^ l - 1) = x ^ (l * k) - 1 := by
      have hxl : x ^ l = q ^ (l * s) := by simp [x, ← pow_mul, mul_comm]
      have hxlk : x ^ (l * k) = q ^ (l * s * k) := by
        simp [x, ← pow_mul]; congr 1; ring
      rw [hxl, hxlk, h]
    have hfac : x ^ (l * k) - 1 = (∑ i ∈ Finset.range l, (x ^ k) ^ i) * (x ^ k - 1) := by
      rw [geom_mul_sub_one]
      congr 1
      simp only [x, ← pow_mul]; congr 1; ring
    have hp_dvd : p ∣ (∑ i ∈ Finset.range l, (x ^ k) ^ i) * (x ^ k - 1) :=
      ⟨x ^ l - 1, by rw [← hfac, ← hEq]⟩
    rcases hp.dvd_mul.mp hp_dvd with hpL | hpK
    · obtain ⟨d, hd⟩ := hpL
      have h1 : (x ^ (l * k) - 1) * (x ^ l - 1) = (x ^ (l * k) - 1) * (d * (x ^ k - 1)) := by
        calc (x ^ (l * k) - 1) * (x ^ l - 1)
            = ((∑ i ∈ Finset.range l, (x ^ k) ^ i) * (x ^ k - 1)) * (x ^ l - 1) := by rw [hfac]
          _ = (p * d * (x ^ k - 1)) * (x ^ l - 1) := by rw [hd]
          _ = (p * (x ^ l - 1)) * (d * (x ^ k - 1)) := by ring
          _ = (x ^ (l * k) - 1) * (d * (x ^ k - 1)) := by rw [hEq]
      have hpos : 0 < x ^ (l * k) - 1 := by
        have : 1 < x ^ (l * k) := one_lt_pow₀ (by omega) (by nlinarith [hl.two_le])
        omega
      have h2 : x ^ l - 1 = d * (x ^ k - 1) := Nat.eq_of_mul_eq_mul_left hpos h1
      have hk_dvd_l : k ∣ l := dvd_of_pow_sub_one_dvd hx2 ⟨d, by rw [mul_comm, h2]⟩
      rcases hl.eq_one_or_self_of_dvd k hk_dvd_l with h1 | h2
      · exact hk_prime.ne_one h1
      · exact hlk h2.symm
    · have hp_gt : x ^ k - 1 < p := by
        have hp_eq : p = ∑ i ∈ Finset.range k, (x ^ l) ^ i := by
          have hx_pos : 0 < x ^ l - 1 := by
            have : 1 < x ^ l := one_lt_pow₀ (by omega) (by linarith [hl.two_le])
            omega
          apply Nat.eq_of_mul_eq_mul_right hx_pos
          rw [hEq, geom_mul_sub_one]
          congr 1
          simp only [x, ← pow_mul]; congr 1; ring
        have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have hle : (x ^ l) ^ (k - 1) ≤ p := by
          rw [hp_eq]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        rw [← pow_mul] at hle
        have hexp : k ≤ l * (k - 1) := by
          have hl2 := hl.two_le
          by_cases hk2' : k = 2
          · subst hk2'
            have hl3 : 3 ≤ l := by
              have : l ≠ 2 := fun h => hlk h
              omega
            simp; omega
          · have hk3 : 3 ≤ k := by omega
            have h1 : 2 * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right (k - 1) hl2
            omega
        have hpow : x ^ k ≤ x ^ (l * (k - 1)) := Nat.pow_le_pow_right (by omega) hexp
        have hxk_pos : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
        omega
      have hxk_pos : 0 < x ^ k - 1 := by
        have : 1 < x ^ k := one_lt_pow₀ (by omega) (by omega)
        omega
      have hp_le : p ≤ x ^ k - 1 := Nat.le_of_dvd hxk_pos hpK
      omega
  have hm_eq : m = k ^ (m.factorization k) := by
    have hm0 : m ≠ 0 := by omega
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rw [Finsupp.prod]
    have hsub : m.factorization.support ⊆ {k} := by
      intro l hl
      rw [Finset.mem_singleton]
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hl
      exact hm_pow l hl.1 hl.2.1
    by_cases hk_mem : k ∈ m.factorization.support
    · have hEq : m.factorization.support = {k} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hk_mem)
      rw [hEq, Finset.prod_singleton]
    · have hEmpty : m.factorization.support = ∅ := by
        ext l
        simp only [Finset.notMem_empty, iff_false]
        intro hl
        have := Finset.mem_singleton.mp (hsub hl)
        exact hk_mem (this ▸ hl)
      have hzero : m.factorization k = 0 := Finsupp.notMem_support_iff.mp hk_mem
      rw [hEmpty, Finset.prod_empty, hzero, pow_zero]
  refine ⟨k, m.factorization k, hk_prime, ?_⟩
  rw [pow_succ, ← hm_eq]

end NumberTheory

end Part2

end ModPart2

section ModPart2B

open Subgroup
open scoped commutatorElement

namespace Part2B

section NilpotentDecomp

lemma mem_sup_of_normal_left {G : Type} [Group G] (M N : Subgroup G) [hM : M.Normal] {x : G} :
    x ∈ M ⊔ N ↔ ∃ m ∈ M, ∃ n ∈ N, m * n = x := by
  let S : Subgroup G := {
    carrier := { x | ∃ m ∈ M, ∃ n ∈ N, m * n = x }
    one_mem' := ⟨1, M.one_mem, 1, N.one_mem, mul_one 1⟩
    mul_mem' := by
      rintro _ _ ⟨m₁, hm₁, n₁, hn₁, rfl⟩ ⟨m₂, hm₂, n₂, hn₂, rfl⟩
      refine ⟨m₁ * (n₁ * m₂ * n₁⁻¹), M.mul_mem hm₁ (hM.conj_mem m₂ hm₂ n₁), n₁ * n₂,
        N.mul_mem hn₁ hn₂, ?_⟩
      group
    inv_mem' := by
      rintro _ ⟨m, hm, n, hn, rfl⟩
      refine ⟨n⁻¹ * m⁻¹ * n, by simpa [inv_inv] using hM.conj_mem m⁻¹ (M.inv_mem hm) n⁻¹,
        n⁻¹, N.inv_mem hn, ?_⟩
      group
  }
  have hS : M ⊔ N = S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro m hm; exact ⟨m, hm, 1, N.one_mem, mul_one m⟩
    · intro n hn; exact ⟨1, M.one_mem, n, hn, one_mul n⟩
    · rintro _ ⟨m, hm, n, hn, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hm) (Subgroup.mem_sup_right hn)
  rw [hS]
  rfl

lemma nilpotent_sylow_unique {F : Type} [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [Fact t.Prime] (P Q : Sylow t F) : P = Q := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq F P Q
  exact Sylow.smul_eq_of_normal.symm

noncomputable def nilpotentSylowEquiv (F : Type) [Group F] [Finite F] [Group.IsNilpotent F] :
    ((p : (Nat.card F).primeFactors) → (P : Sylow (p : ℕ) F) → (P : Subgroup F)) ≃* F :=
  Classical.choice ((Group.isNilpotent_of_finite_tfae (G := F)).out 0 4 rfl rfl |>.mp inferInstance)

lemma orderOf_pi_dvd_prod {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (x : ∀ i, G i) : orderOf x ∣ ∏ i, orderOf (x i) := by
  rw [orderOf_dvd_iff_pow_eq_one]
  ext i
  simp only [Pi.pow_apply, Pi.one_apply]
  have hdvd : orderOf (x i) ∣ ∏ j, orderOf (x j) := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd

lemma orderOf_eval_dvd {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (x : ∀ i, G i) (i : ι) : orderOf (x i) ∣ orderOf x := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have := pow_orderOf_eq_one x
  exact congrFun this i

lemma orderOf_eq_pow_of_sylow {F : Type} [Group F] [Finite F]
    {p : ℕ} [Fact p.Prime] {P : Sylow p F} (x : (P : Subgroup F)) :
    ∃ k, orderOf x = p ^ k :=
  P.isPGroup'.exists_orderOf_eq_pow x

lemma coprime_orderOf_of_nilpotent_mul {F : Type} [Group F] [Finite F] [Group.IsNilpotent F]
    {t : ℕ} {a b : F} (ha : (orderOf a).Coprime t) (hb : (orderOf b).Coprime t) :
    (orderOf (a * b)).Coprime t := by
  classical
  let e := nilpotentSylowEquiv F
  have hcoord : ∀ x : F, (orderOf x).Coprime t ↔
      ∀ (p : (Nat.card F).primeFactors) (P : Sylow (p : ℕ) F),
        (p : ℕ) ∣ t → e.symm x p P = 1 := by
    intro x
    have hord : orderOf x = orderOf (e.symm x) := (e.symm.orderOf_eq x).symm
    rw [hord]
    constructor
    · intro hcop p P hp
      have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      obtain ⟨k, hk⟩ := orderOf_eq_pow_of_sylow (e.symm x p P)
      have hd1 : orderOf (e.symm x p P) ∣ orderOf (e.symm x) := by
        have h1 := orderOf_eval_dvd (e.symm x) p
        have h2 := orderOf_eval_dvd (e.symm x p) P
        exact h2.trans h1
      have hcop' : (orderOf (e.symm x p P)).Coprime t := hcop.coprime_dvd_left hd1
      rw [hk] at hcop'
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [pow_zero] at hk
        exact orderOf_eq_one_iff.mp hk
      · exfalso
        have hp_dvd_pk : (p : ℕ) ∣ (p : ℕ) ^ k := dvd_pow_self _ hk0
        have hcop_p : (p : ℕ).Coprime (p : ℕ) :=
          (hcop'.coprime_dvd_left hp_dvd_pk).coprime_dvd_right hp
        have hp1 : (p : ℕ) = 1 := by
          have hg := hcop_p.gcd_eq_one
          rwa [Nat.gcd_self] at hg
        exact (Nat.prime_of_mem_primeFactors p.2).ne_one hp1
    · intro hzero
      have hfinSylow : ∀ p : (Nat.card F).primeFactors, Finite (Sylow (p : ℕ) F) := fun p => by
        have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        have : Subsingleton (Sylow (p : ℕ) F) := ⟨nilpotent_sylow_unique (p : ℕ)⟩
        infer_instance
      let _ : ∀ p : (Nat.card F).primeFactors, Fintype (Sylow (p : ℕ) F) :=
        fun p => Fintype.ofFinite _
      have hdvd : orderOf (e.symm x) ∣
          ∏ p : (Nat.card F).primeFactors, ∏ P : Sylow (p : ℕ) F, orderOf (e.symm x p P) := by
        refine (orderOf_pi_dvd_prod (e.symm x)).trans ?_
        exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => orderOf_pi_dvd_prod (e.symm x p)
      refine Nat.Coprime.coprime_dvd_left hdvd ?_
      refine Nat.Coprime.prod_left fun p _ => Nat.Coprime.prod_left fun P _ => ?_
      have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      by_cases hpt : (p : ℕ) ∣ t
      · rw [hzero p P hpt, orderOf_one]
        exact Nat.coprime_one_left t
      · obtain ⟨k, hk⟩ := orderOf_eq_pow_of_sylow (e.symm x p P)
        rw [hk]
        exact ((Nat.prime_of_mem_primeFactors p.2).coprime_iff_not_dvd.mpr hpt).pow_left k
  rw [hcoord] at ha hb ⊢
  intro p P hp
  simp only [map_mul, Pi.mul_apply, ha p P hp, hb p P hp, mul_one]

def nilpotentHallCompl (F : Type) [Group F] [Finite F] [Group.IsNilpotent F] (t : ℕ) :
    Subgroup F where
  carrier := { x : F | (orderOf x).Coprime t }
  one_mem' := by simp
  mul_mem' := fun ha hb => coprime_orderOf_of_nilpotent_mul ha hb
  inv_mem' := fun hx => by simpa [orderOf_inv] using hx

noncomputable def nilpotentSylowSub (F : Type) [Group F] [Finite F] [Group.IsNilpotent F] (t : ℕ)
    [Fact t.Prime] : Subgroup F :=
  (Classical.arbitrary (Sylow t F) : Subgroup F)

lemma nilpotentSylowSub_isPGroup (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [Fact t.Prime] : IsPGroup t (nilpotentSylowSub F t) :=
  (Classical.arbitrary (Sylow t F)).isPGroup'

lemma mem_nilpotentSylowSub_iff {F : Type} [Group F] [Finite F] [Group.IsNilpotent F]
    {t : ℕ} [Fact t.Prime] {x : F} :
    x ∈ nilpotentSylowSub F t ↔ ∃ k, x ^ t ^ k = 1 := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (nilpotentSylowSub_isPGroup F t) ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · intro ⟨k, hk⟩
    have hpg : IsPGroup t (Subgroup.zpowers x) := by
      refine IsPGroup.of_card_dvd_pow (n := k) ?_
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one hk
    obtain ⟨P, hP⟩ := hpg.exists_le_sylow
    have hEq : P = Classical.arbitrary (Sylow t F) := nilpotent_sylow_unique t P _
    unfold nilpotentSylowSub
    rw [← hEq]
    exact hP (Subgroup.mem_zpowers x)

instance nilpotentSylowSub_characteristic (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [Fact t.Prime] : (nilpotentSylowSub F t).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun φ x hx => ?_
  change φ x ∈ nilpotentSylowSub F t at hx
  rw [mem_nilpotentSylowSub_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, φ.injective ?_⟩
  rw [map_pow, map_one]
  exact hk

instance nilpotentHallCompl_characteristic (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) : (nilpotentHallCompl F t).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun φ x hx => ?_
  change (orderOf (φ x)).Coprime t at hx
  change (orderOf x).Coprime t
  rwa [φ.orderOf_eq x] at hx

lemma nilpotentHallCompl_card_coprime (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [hp : Fact t.Prime] : (Nat.card (nilpotentHallCompl F t)).Coprime t := by
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' t hdvd
  have hcop : (orderOf (g : F)).Coprime t := g.2
  rw [Subgroup.orderOf_coe, hg] at hcop
  have ht1 : t = 1 := by
    have hg1 := hcop.gcd_eq_one
    rwa [Nat.gcd_self] at hg1
  exact hp.out.ne_one ht1

lemma nilpotent_sylow_inf_hallCompl (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [hp : Fact t.Prime] :
    nilpotentSylowSub F t ⊓ nilpotentHallCompl F t = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx1 : x ∈ nilpotentSylowSub F t := hx.1
  have hx2 : (orderOf x).Coprime t := hx.2
  rw [mem_nilpotentSylowSub_iff] at hx1
  obtain ⟨k, hk⟩ := hx1
  have hdvd : orderOf x ∣ t ^ k := orderOf_dvd_of_pow_eq_one hk
  have hcop : (orderOf x).Coprime (t ^ k) := hx2.pow_right k
  have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  exact orderOf_eq_one_iff.mp h1

lemma nilpotent_sylow_sup_hallCompl (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [hp : Fact t.Prime] :
    nilpotentSylowSub F t ⊔ nilpotentHallCompl F t = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hfin : 0 < orderOf x := orderOf_pos x
  set a := (orderOf x).factorization t
  set m := orderOf x / t ^ a
  have hta_dvd : t ^ a ∣ orderOf x := Nat.ordProj_dvd (orderOf x) t
  have hmul : t ^ a * m = orderOf x := Nat.mul_div_cancel' hta_dvd
  have hcop : (t ^ a).Coprime m := by
    refine Nat.Coprime.pow_left a ?_
    rw [hp.out.coprime_iff_not_dvd]
    intro htm
    have h1 : t ^ (a + 1) ∣ orderOf x := by
      rw [pow_succ, ← hmul]
      exact Nat.mul_dvd_mul_left (t ^ a) htm
    have h2 : a + 1 ≤ (orderOf x).factorization t :=
      (hp.out.pow_dvd_iff_le_factorization hfin.ne').mp h1
    omega
  have hbez := Nat.gcd_eq_gcd_ab (t ^ a) m
  rw [hcop.gcd_eq_one] at hbez
  let u := (Nat.gcdA (t ^ a) m)
  let v := (Nat.gcdB (t ^ a) m)
  have hx_eq : x = x ^ (m * v) * x ^ ((t ^ a : ℕ) * u) := by
    rw [← zpow_add]
    have hexp : (m : ℤ) * v + (t ^ a : ℕ) * u = 1 := by
      have : (1 : ℤ) = (t ^ a : ℕ) * u + (m : ℕ) * v := hbez
      linarith
    rw [hexp, zpow_one]
  rw [hx_eq]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ?_)
  · rw [mem_nilpotentSylowSub_iff]
    refine ⟨a, ?_⟩
    rw [← zpow_natCast, ← zpow_mul]
    have h1 : (m : ℤ) * v * (t ^ a : ℕ) = (orderOf x : ℤ) * v := by
      rw [← hmul]; push_cast; ring
    rw [h1, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  · change (orderOf (x ^ ((t ^ a : ℕ) * u))).Coprime t
    have hdvd : orderOf (x ^ ((t ^ a : ℕ) * u)) ∣ m := by
      rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul]
      have h1 : (t ^ a : ℕ) * u * (m : ℤ) = (orderOf x : ℤ) * u := by
        rw [← hmul]; push_cast; ring
      rw [h1, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hcop_mt : m.Coprime t := by
      rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
      intro htm
      have h1 : t ^ (a + 1) ∣ orderOf x := by
        rw [pow_succ, ← hmul]
        exact Nat.mul_dvd_mul_left (t ^ a) htm
      have h2 : a + 1 ≤ (orderOf x).factorization t :=
        (hp.out.pow_dvd_iff_le_factorization hfin.ne').mp h1
      omega
    exact hcop_mt.coprime_dvd_left hdvd

lemma nilpotent_sylow_comm_hallCompl (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (t : ℕ) [Fact t.Prime] :
    ⁅nilpotentSylowSub F t, nilpotentHallCompl F t⁆ = ⊥ := by
  rw [eq_bot_iff]
  have h1 : ⁅nilpotentSylowSub F t, nilpotentHallCompl F t⁆ ≤ nilpotentSylowSub F t :=
    commutator_le_left _ _
  have h2 : ⁅nilpotentSylowSub F t, nilpotentHallCompl F t⁆ ≤ nilpotentHallCompl F t :=
    commutator_le_right _ _
  exact (le_inf h1 h2).trans (nilpotent_sylow_inf_hallCompl F t).le

noncomputable def nilpotentMulEquivSylowProdHallCompl (F : Type) [Group F] [Finite F]
    [Group.IsNilpotent F] (t : ℕ) [Fact t.Prime] :
    nilpotentSylowSub F t × nilpotentHallCompl F t ≃* F := by
  let S := nilpotentSylowSub F t
  let H := nilpotentHallCompl F t
  have hcomm : ∀ (a : S) (b : H), (a : F) * b = b * a := fun a b => by
    have h1 := nilpotent_sylow_comm_hallCompl F t
    rw [commutator_eq_bot_iff_le_centralizer] at h1
    exact (h1 a.2 b.1 b.2).symm
  let f : S × H →* F := {
    toFun := fun p => p.1.1 * p.2.1
    map_one' := by simp
    map_mul' := fun p q => by
      simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
      calc p.1.1 * q.1.1 * (p.2.1 * q.2.1)
          = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
        _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hcomm q.1 p.2]
        _ = p.1.1 * p.2.1 * (q.1.1 * q.2.1) := by group
  }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have h1 : q.1.1⁻¹ * p.1.1 = q.2.1 * p.2.1⁻¹ := by
      have : p.1.1 * p.2.1 = q.1.1 * q.2.1 := hpq
      calc q.1.1⁻¹ * p.1.1 = q.1.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
        _ = q.1.1⁻¹ * (q.1.1 * q.2.1) * p.2.1⁻¹ := by rw [this]
        _ = q.2.1 * p.2.1⁻¹ := by group
    have hmem : q.1.1⁻¹ * p.1.1 ∈ S ⊓ H :=
      ⟨S.mul_mem (S.inv_mem q.1.2) p.1.2, h1 ▸ H.mul_mem q.2.2 (H.inv_mem p.2.2)⟩
    rw [nilpotent_sylow_inf_hallCompl, mem_bot] at hmem
    have h1eq : p.1 = q.1 := Subtype.ext (inv_mul_eq_one.mp hmem).symm
    have h2eq : p.2 = q.2 := by
      rw [hmem] at h1
      exact Subtype.ext (mul_inv_eq_one.mp h1.symm).symm
    exact Prod.ext h1eq h2eq
  · intro x
    have hx : x ∈ S ⊔ H := by rw [nilpotent_sylow_sup_hallCompl]; trivial
    rw [mem_sup_of_normal_left S H] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

lemma isCyclic_of_nilpotent_sylow_card_le (F : Type) [Group F] [Finite F] [Group.IsNilpotent F]
    (h : ∀ (p : ℕ) [Fact p.Prime], Nat.card (nilpotentSylowSub F p) ≤ p) :
    IsCyclic F ∧ Squarefree (Nat.card F) := by
  have hcomm : IsMulCommutative F := by
    let e := nilpotentSylowEquiv F
    have hcomm_pi : ∀ (p : (Nat.card F).primeFactors) (P : Sylow (p : ℕ) F),
        IsMulCommutative (P : Subgroup F) := by
      intro p P
      have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      have hEq : (P : Subgroup F) = nilpotentSylowSub F (p : ℕ) :=
        congrArg (fun S : Sylow (p : ℕ) F => (S : Subgroup F)) (nilpotent_sylow_unique _ P _)
      have hcard : Nat.card (P : Subgroup F) ≤ p := hEq ▸ h (p : ℕ)
      obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
      have hk1 : k ≤ 1 := by
        by_contra hk2
        have hp2 : (p : ℕ) ^ 2 ≤ (p : ℕ) ^ k :=
          Nat.pow_le_pow_right (Fact.out : (p : ℕ).Prime).pos (by omega)
        have hlt : (p : ℕ) < (p : ℕ) ^ 2 := by nlinarith [(Fact.out : (p : ℕ).Prime).two_le]
        omega
      interval_cases k
      · rw [pow_zero] at hk
        have : Subsingleton (P : Subgroup F) := (Nat.card_eq_one_iff_unique.mp hk).1
        infer_instance
      · rw [pow_one] at hk
        have : IsCyclic (P : Subgroup F) := isCyclic_of_prime_card hk
        infer_instance
    exact ⟨⟨fun a b => by
      apply e.symm.injective
      rw [map_mul, map_mul]
      ext p P
      exact congrArg Subtype.val ((hcomm_pi p P).is_comm.comm (e.symm a p P) (e.symm b p P))⟩⟩
  let _ : CommGroup F := { ‹Group F› with mul_comm := hcomm.is_comm.comm }
  have hprime_sq : ∀ p : ℕ, p.Prime → ¬ p * p ∣ Nat.card F := by
    intro p hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have hle : Nat.card (nilpotentSylowSub F p) ≤ p := h p
    have hcard : Nat.card (nilpotentSylowSub F p) = p ^ (Nat.card F).factorization p :=
      (Classical.arbitrary (Sylow p F)).card_eq_multiplicity
    have h2le : 2 ≤ (Nat.card F).factorization p := by
      have hne : Nat.card F ≠ 0 := Nat.card_pos.ne'
      exact (hp.pow_dvd_iff_le_factorization hne).mp (by simpa [sq] using hp2)
    have hp2le : p ^ 2 ≤ p ^ (Nat.card F).factorization p := Nat.pow_le_pow_right hp.pos h2le
    have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hsq : Squarefree (Nat.card F) := by
    intro x hx
    rw [Nat.isUnit_iff]
    by_contra hx1
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
    exact hprime_sq p hp ((mul_dvd_mul hpx hpx).trans hx)
  have hcyc : IsCyclic F := by
    let _ : Fintype F := Fintype.ofFinite F
    rw [IsCyclic.iff_exponent_eq_card]
    refine Nat.dvd_antisymm
      (Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one) ?_
    have hne : Nat.card F ≠ 0 := Nat.card_pos.ne'
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
    rw [Finsupp.prod]
    have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        (∀ p ∈ s, p ^ (Nat.card F).factorization p ∣ Monoid.exponent F) →
        ∏ p ∈ s, p ^ (Nat.card F).factorization p ∣ Monoid.exponent F := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hpr hd
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
        have hcop : (a ^ (Nat.card F).factorization a).Coprime
            (∏ p ∈ s, p ^ (Nat.card F).factorization p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hp_pr : p.Prime := hpr p (Finset.mem_insert_of_mem hp)
          have hap : a ≠ p := fun hEq => ha (hEq ▸ hp)
          exact ((Nat.coprime_primes ha_pr hp_pr).mpr hap).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
          (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hd p (Finset.mem_insert_of_mem hp)))
    refine hprod_dvd _ ?_ ?_
    · intro p hp
      exact (Nat.mem_primeFactors.mp (Nat.support_factorization (Nat.card F) ▸ hp)).1
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp (Nat.support_factorization (Nat.card F) ▸ hp)
      have hfac1 : (Nat.card F).factorization p = 1 := by
        have hpos : 1 ≤ (Nat.card F).factorization p :=
          (hp'.1.dvd_iff_one_le_factorization hne).mp hp'.2.1
        have hle1 : (Nat.card F).factorization p ≤ 1 := by
          by_contra h2
          have hd : p * p ∣ Nat.card F := by
            rw [← sq]
            exact (hp'.1.pow_dvd_iff_le_factorization hne).mpr (by omega)
          exact hprime_sq p hp'.1 hd
        omega
      rw [hfac1, pow_one]
      have : Fact p.Prime := ⟨hp'.1⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := F) p hp'.2.1
      rw [← hg]
      exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
  exact ⟨hcyc, hsq⟩

end NilpotentDecomp

section CoprimeStability

lemma commutator_lowerCentralSeries_le {G : Type} [Group G] (N : Subgroup G) (m : ℕ) :
    ⁅⁅N, N⁆, N.lowerCentralSeries m⁆ ≤ N.lowerCentralSeries (m + 2) := by
  let L := N.lowerCentralSeries (m + 2)
  have hN_norm_L : ∀ x ∈ N, ∀ y ∈ L, x * y * x⁻¹ ∈ L := by
    intro x hx y hy
    have hnorm := Subgroup.self_le_normalizer_lowerCentralSeries N (m + 2) hx
    rw [Subgroup.mem_normalizer_iff] at hnorm
    exact (hnorm y).mp hy
  let M : Subgroup N := (N.lowerCentralSeries (m + 2)).comap N.subtype
  have hM_norm : M.Normal := ⟨fun y hy x => hN_norm_L x.1 x.2 y.1 hy⟩
  have h1 : ∀ a b c : Subgroup N,
      ⁅⁅b, c⁆, a⁆ ≤ M → ⁅⁅c, a⁆, b⁆ ≤ M → ⁅⁅a, b⁆, c⁆ ≤ M := by
    intro a b c hab hbc
    rw [← QuotientGroup.ker_mk' M, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
      Subgroup.map_commutator]
    apply Subgroup.commutator_commutator_eq_bot_of_rotate
    · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
      exact hab
    · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
      exact hbc
  let Lm : Subgroup N := (N.lowerCentralSeries m).comap N.subtype
  have htop_map : ∀ k, (⊤ : Subgroup N).lowerCentralSeries k =
      (N.lowerCentralSeries k).comap N.subtype := by
    intro k
    have h := Subgroup.top_subtype_lowerCentralSeries N k
    rw [← h, Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective]
  have hLm : Lm = (⊤ : Subgroup N).lowerCentralSeries m := (htop_map m).symm
  have hM : M = (⊤ : Subgroup N).lowerCentralSeries (m + 2) := (htop_map (m + 2)).symm
  have hstep : ⁅⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆, Lm⁆ ≤ M := by
    apply h1 (⊤ : Subgroup N) (⊤ : Subgroup N) Lm
    · rw [hLm, hM, Subgroup.lowerCentralSeries_succ (⊤ : Subgroup N) (m + 1),
        Subgroup.lowerCentralSeries_succ (⊤ : Subgroup N) m]
      rw [commutator_comm (⊤ : Subgroup N) _, commutator_comm _ (⊤ : Subgroup N)]
    · rw [hLm, hM, Subgroup.lowerCentralSeries_succ (⊤ : Subgroup N) (m + 1),
        Subgroup.lowerCentralSeries_succ (⊤ : Subgroup N) m]
  have hmap := Subgroup.map_mono (f := N.subtype) hstep
  rw [Subgroup.map_commutator, Subgroup.map_commutator] at hmap
  have htopN : (⊤ : Subgroup N).map N.subtype = N := by
    ext x; simp
  have hLm_map : Lm.map N.subtype = N.lowerCentralSeries m := by
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype]
    exact inf_eq_right.mpr (Subgroup.lowerCentralSeries_le_self N m)
  have hM_map : M.map N.subtype = N.lowerCentralSeries (m + 2) := by
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype]
    exact inf_eq_right.mpr (Subgroup.lowerCentralSeries_le_self N (m + 2))
  rw [htopN, hLm_map, hM_map] at hmap
  exact hmap

lemma coprime_stability {G : Type} [Group G] [Finite G] {t : ℕ} [hp : Fact t.Prime]
    (N P : Subgroup G) [hNil : Group.IsNilpotent N]
    (hP : IsPGroup t P) (hcop : (Nat.card N).Coprime t)
    (hnorm : ⁅N, P⁆ ≤ N) (htriv : ⁅N, P⁆ ≤ ⁅N, N⁆) :
    ⁅N, P⁆ = ⊥ := by
  let H : Subgroup G := N ⊔ P
  let N' : Subgroup H := N.comap H.subtype
  let P' : Subgroup H := P.comap H.subtype
  have hN'_map : N'.map H.subtype = N := by
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype]
    exact inf_eq_right.mpr le_sup_left
  have hP'_map : P'.map H.subtype = P := by
    rw [Subgroup.map_comap_eq, Subgroup.range_subtype]
    exact inf_eq_right.mpr le_sup_right
  have hN'_norm : N'.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hg : g.1 ∈ N ⊔ P := g.2
    rw [Subgroup.sup_eq_closure] at hg
    have hmem : ∀ z ∈ Subgroup.closure (N ∪ P : Set G), ∀ y ∈ N, z * y * z⁻¹ ∈ N := by
      intro z hz
      refine Subgroup.closure_induction (p := fun z _ => ∀ y ∈ N, z * y * z⁻¹ ∈ N)
        ?_ ?_ ?_ ?_ hz
      · rintro z (hzN | hzP) y hy
        · exact N.mul_mem (N.mul_mem hzN hy) (N.inv_mem hzN)
        · have hc : ⁅z, y⁆ ∈ N := by
            rw [← commutatorElement_inv]
            exact N.inv_mem (hnorm (commutator_mem_commutator hy hzP))
          have : z * y * z⁻¹ = ⁅z, y⁆ * y := by group
          rw [this]
          exact N.mul_mem hc hy
      · intro y hy; simpa using hy
      · intro a b _ _ ha hb y hy
        have h1 := ha (b * y * b⁻¹) (hb y hy)
        simpa [mul_assoc] using h1
      · intro a _ ha y hy
        have hbij : Function.Bijective (fun u : N => (⟨a * u.1 * a⁻¹, ha u.1 u.2⟩ : N)) := by
          refine (Finite.injective_iff_bijective).mp fun u v huv => Subtype.ext ?_
          have : a * u.1 * a⁻¹ = a * v.1 * a⁻¹ := congrArg Subtype.val huv
          exact mul_left_cancel (mul_right_cancel this)
        obtain ⟨u, hu⟩ := hbij.2 ⟨y, hy⟩
        have hEq : a⁻¹ * y * a⁻¹⁻¹ = u.1 := by
          have : a * u.1 * a⁻¹ = y := congrArg Subtype.val hu
          rw [← this]; group
        rw [hEq]
        exact u.2
    exact hmem g.1 hg x.1 hx
  have hstep : ∀ m, ⁅N.lowerCentralSeries m, P⁆ ≤ N.lowerCentralSeries (m + 1) := by
    intro m
    induction m with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero, Subgroup.lowerCentralSeries_succ,
        Subgroup.lowerCentralSeries_zero]
      exact htriv
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      let L' : Subgroup H := (N.lowerCentralSeries (m + 2)).comap H.subtype
      have hL'_eq : L' = N'.lowerCentralSeries (m + 2) := by
        have hm := Subgroup.map_lowerCentralSeries N' H.subtype (m + 2)
        rw [hN'_map] at hm
        change (N.lowerCentralSeries (m + 2)).comap H.subtype = N'.lowerCentralSeries (m + 2)
        rw [← hm, Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective]
      have hL'_norm : L'.Normal := by
        rw [hL'_eq]
        have h : ∀ k, (N'.lowerCentralSeries k).Normal := by
          intro k; induction k with
          | zero => simpa [Subgroup.lowerCentralSeries_zero] using hN'_norm
          | succ k _ => rw [Subgroup.lowerCentralSeries_succ]; exact Subgroup.commutator_normal _ _
        exact h (m + 2)
      let Lm' : Subgroup H := (N.lowerCentralSeries m).comap H.subtype
      have hgoal' : ⁅⁅Lm', N'⁆, P'⁆ ≤ L' := by
        rw [← QuotientGroup.ker_mk' L', ← Subgroup.map_eq_bot_iff,
          Subgroup.map_commutator, Subgroup.map_commutator]
        apply Subgroup.commutator_commutator_eq_bot_of_rotate
        · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
            QuotientGroup.ker_mk']
          intro x hx
          have hxG : x.1 ∈ ⁅⁅N, P⁆, N.lowerCentralSeries m⁆ := by
            have hmem : x.1 ∈ (⁅⁅N', P'⁆, Lm'⁆).map H.subtype := ⟨x, hx, rfl⟩
            rw [Subgroup.map_commutator, Subgroup.map_commutator, hN'_map, hP'_map] at hmem
            have hLm_le : Lm'.map H.subtype ≤ N.lowerCentralSeries m := Subgroup.map_comap_le _ _
            exact (commutator_mono le_rfl hLm_le) hmem
          exact (commutator_mono htriv le_rfl).trans (commutator_lowerCentralSeries_le N m) hxG
        · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
            QuotientGroup.ker_mk']
          intro x hx
          have hmem : x.1 ∈ (⁅⁅P', Lm'⁆, N'⁆).map H.subtype := ⟨x, hx, rfl⟩
          rw [Subgroup.map_commutator, Subgroup.map_commutator, hP'_map, hN'_map] at hmem
          have hLm_le : Lm'.map H.subtype ≤ N.lowerCentralSeries m := Subgroup.map_comap_le _ _
          have h1 : ⁅P, N.lowerCentralSeries m⁆ ≤ N.lowerCentralSeries (m + 1) := by
            rw [commutator_comm]; exact ih
          have h2 : ⁅⁅P, N.lowerCentralSeries m⁆, N⁆ ≤ N.lowerCentralSeries (m + 2) := by
            rw [Subgroup.lowerCentralSeries_succ]
            exact commutator_mono h1 le_rfl
          exact h2 ((commutator_mono (commutator_mono le_rfl hLm_le) le_rfl) hmem)
      have hmap := Subgroup.map_mono (f := H.subtype) hgoal'
      rw [Subgroup.map_commutator, Subgroup.map_commutator, hN'_map, hP'_map] at hmap
      have hLm_eq : Lm'.map H.subtype = N.lowerCentralSeries m := by
        rw [Subgroup.map_comap_eq, Subgroup.range_subtype]
        exact inf_eq_right.mpr ((Subgroup.lowerCentralSeries_le_self N m).trans le_sup_left)
      have hL_le : L'.map H.subtype ≤ N.lowerCentralSeries (m + 2) := Subgroup.map_comap_le _ _
      rw [hLm_eq] at hmap
      exact hmap.trans hL_le
  obtain ⟨c, hc⟩ := (isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup N)).mp
    (Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := N)).symm)
  have hc' : N.lowerCentralSeries c = ⊥ := by
    have h1 := Subgroup.top_subtype_lowerCentralSeries N c
    rw [hc, Subgroup.map_bot] at h1
    exact h1.symm
  have hrev : ∀ k ≤ c, ⁅N.lowerCentralSeries (c - k), P⁆ = ⊥ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hc', eq_bot_iff, commutator_le]
      intro x hx y _
      rw [mem_bot] at hx
      simp [hx]
    | succ k ih =>
      intro hk
      have hprev : ⁅N.lowerCentralSeries (c - k), P⁆ = ⊥ := ih (by omega)
      have hsucc : c - (k + 1) + 1 = c - k := by omega
      rw [eq_bot_iff, commutator_le]
      intro x hx g hg
      set z := ⁅g, x⁆
      have hz_mem : z ∈ N.lowerCentralSeries (c - k) := by
        rw [← hsucc]
        dsimp [z]
        have : ⁅g, x⁆ = ⁅x, g⁆⁻¹ := (commutatorElement_inv x g).symm
        rw [this]
        exact (N.lowerCentralSeries (c - (k + 1) + 1)).inv_mem
          (hstep (c - (k + 1)) (commutator_mem_commutator hx hg))
      have hgz : g * z * g⁻¹ = z := by
        rw [commutator_eq_bot_iff_le_centralizer] at hprev
        have hcomm := hprev hz_mem g hg
        calc g * z * g⁻¹ = z * g * g⁻¹ := by rw [hcomm]
          _ = z := by group
      have hpow : ∀ n : ℕ, g ^ n * x * (g ^ n)⁻¹ = z ^ n * x := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          calc g ^ (n + 1) * x * (g ^ (n + 1))⁻¹
              = g * (g ^ n * x * (g ^ n)⁻¹) * g⁻¹ := by rw [pow_succ']; group
            _ = g * (z ^ n * x) * g⁻¹ := by rw [ihn]
            _ = (g * z ^ n * g⁻¹) * (g * x * g⁻¹) := by group
            _ = z ^ n * (z * x) := by
              have hzn : g * z ^ n * g⁻¹ = z ^ n := by
                have := map_pow (MulAut.conj g) z n
                simpa [MulAut.conj_apply, hgz] using this
              have hgx : g * x * g⁻¹ = z * x := by simp [z, commutatorElement_def]
              rw [hzn, hgx]
            _ = z ^ (n + 1) * x := by rw [pow_succ, mul_assoc]
      have hord_g := hpow (orderOf g)
      rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hord_g
      have hzpow : z ^ orderOf g = 1 := mul_right_cancel (hord_g.symm.trans (one_mul x).symm)
      have hd1 : orderOf z ∣ orderOf g := orderOf_dvd_of_pow_eq_one hzpow
      obtain ⟨e, he⟩ := hP.exists_orderOf_eq_pow ⟨g, hg⟩
      have hd1' : orderOf z ∣ t ^ e := by
        have hg_ord : orderOf g = t ^ e := by
          have h1 : orderOf (⟨g, hg⟩ : P) = orderOf g := (Subgroup.orderOf_coe ⟨g, hg⟩).symm
          exact h1.symm.trans he
        rwa [hg_ord] at hd1
      have hzN : z ∈ N := Subgroup.lowerCentralSeries_le_self N (c - k) hz_mem
      have hd2 : orderOf z ∣ Nat.card N := by
        have hz_ord : orderOf (⟨z, hzN⟩ : N) = orderOf z := (Subgroup.orderOf_coe ⟨z, hzN⟩).symm
        rw [← hz_ord]
        exact _root_.orderOf_dvd_natCard (⟨z, hzN⟩ : N)
      have hcop_z : (orderOf z).Coprime (t ^ e) := (hcop.coprime_dvd_left hd2).pow_right e
      have hord1 : orderOf z = 1 :=
        Nat.eq_one_of_dvd_one (hcop_z.dvd_of_dvd_mul_left (by simpa using hd1'))
      have hz1 : z = 1 := orderOf_eq_one_iff.mp hord1
      rw [mem_bot, ← commutatorElement_inv, inv_eq_one]
      exact hz1
  simpa [Nat.sub_self, Subgroup.lowerCentralSeries_zero] using hrev c le_rfl

end CoprimeStability

section CentralizerSplitting

lemma centralizer_sup_eq_of_coprime {G : Type} [Group G] [Finite G] {t : ℕ} [_hp : Fact t.Prime]
    (N S : Subgroup G) [hN : N.Normal] (hS : IsPGroup t S) (hcop : (Nat.card N).Coprime t) :
    N ⊔ (Subgroup.centralizer (N : Set G) ⊓ (N ⊔ S)) =
      N ⊔ (Subgroup.centralizer (N : Set G) ⊓ S) := by
  refine le_antisymm ?_ (sup_le_sup_left (inf_le_inf_left _ le_sup_right) N)
  refine sup_le le_sup_left ?_
  intro x hx
  have hxC : x ∈ Subgroup.centralizer (N : Set G) := hx.1
  have hxNS : x ∈ N ⊔ S := hx.2
  rw [mem_sup_of_normal_left N S] at hxNS
  obtain ⟨n, hn, s, hs, rfl⟩ := hxNS
  have hsC : s ∈ Subgroup.centralizer (N : Set G) := by
    rw [Subgroup.mem_centralizer_iff] at hxC ⊢
    intro y hy
    have hconj : ∀ u : N, s * u.1 * s⁻¹ = n⁻¹ * u.1 * n := fun u => by
      have h1 := hxC u.1 u.2
      calc s * u.1 * s⁻¹ = n⁻¹ * (n * s * u.1) * s⁻¹ := by group
        _ = n⁻¹ * (u.1 * (n * s)) * s⁻¹ := by rw [← h1]
        _ = n⁻¹ * u.1 * n := by group
    let φ : MulAut N := {
      toFun := fun u => ⟨s * u.1 * s⁻¹, hN.conj_mem u.1 u.2 s⟩
      invFun := fun u => ⟨s⁻¹ * u.1 * s, by simpa [inv_inv] using hN.conj_mem u.1 u.2 s⁻¹⟩
      left_inv := fun u => Subtype.ext (by group)
      right_inv := fun u => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group)
    }
    obtain ⟨e, he⟩ := hS ⟨s, hs⟩
    have hste : s ^ t ^ e = 1 := congrArg Subtype.val he
    have hφ1 : φ ^ t ^ e = 1 := by
      ext u
      have hgen : ∀ (k : ℕ) (u : N), ((φ ^ k) u).1 = s ^ k * u.1 * (s ^ k)⁻¹ := by
        intro k
        induction k with
        | zero => intro u; simp
        | succ k ih =>
          intro u
          rw [pow_succ', MulAut.mul_apply]
          change s * ((φ ^ k) u).1 * s⁻¹ = _
          rw [ih u, pow_succ']; group
      rw [hgen (t ^ e) u, hste]; simp
    have hφ2 : φ ^ Nat.card N = 1 := by
      ext u
      have hgen : ∀ (k : ℕ) (u : N), ((φ ^ k) u).1 = (n⁻¹) ^ k * u.1 * ((n⁻¹) ^ k)⁻¹ := by
        intro k
        induction k with
        | zero => intro u; simp
        | succ k ih =>
          intro u
          rw [pow_succ', MulAut.mul_apply]
          change s * ((φ ^ k) u).1 * s⁻¹ = _
          rw [hconj ((φ ^ k) u), ih u, pow_succ']; group
      have hn_pow : (n⁻¹) ^ Nat.card N = 1 := by
        let _ : Fintype N := Fintype.ofFinite N
        have : (⟨n⁻¹, N.inv_mem hn⟩ : N) ^ Nat.card N = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        exact congrArg Subtype.val this
      rw [hgen (Nat.card N) u, hn_pow]; simp
    have hd1 : orderOf φ ∣ t ^ e := orderOf_dvd_of_pow_eq_one hφ1
    have hd2 : orderOf φ ∣ Nat.card N := orderOf_dvd_of_pow_eq_one hφ2
    have hcop_φ : (orderOf φ).Coprime (t ^ e) := (hcop.coprime_dvd_left hd2).pow_right e
    have hφ_eq : φ = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (hcop_φ.dvd_of_dvd_mul_left (by simpa using hd1)))
    have hy_eq : s * y * s⁻¹ = y := by
      have := congrArg (fun ψ : MulAut N => (ψ ⟨y, hy⟩).1) hφ_eq
      simpa [φ] using this
    calc y * s = (s * y * s⁻¹) * s := by rw [hy_eq]
      _ = s * y := by group
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right ⟨hsC, hs⟩)

lemma isNilpotent_sup_of_central {G : Type} [Group G] (N C : Subgroup G)
    [Group.IsNilpotent N] [Group.IsNilpotent C] (hcomm : C ≤ Subgroup.centralizer (N : Set G)) :
    Group.IsNilpotent (N ⊔ C : Subgroup G) := by
  let f : N × C →* G := {
    toFun := fun p => p.1.1 * p.2.1
    map_one' := by simp
    map_mul' := fun p q => by
      simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
      have h : q.1.1 * p.2.1 = p.2.1 * q.1.1 := hcomm p.2.2 q.1.1 q.1.2
      calc p.1.1 * q.1.1 * (p.2.1 * q.2.1)
          = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
        _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [h]
        _ = p.1.1 * p.2.1 * (q.1.1 * q.2.1) := by group
  }
  have hrange : f.range = N ⊔ C := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
    · refine sup_le ?_ ?_
      · intro a ha; exact ⟨(⟨a, ha⟩, 1), by simp [f]⟩
      · intro b hb; exact ⟨(1, ⟨b, hb⟩), by simp [f]⟩
  have hsurj : Function.Surjective f.rangeRestrict := f.rangeRestrict_surjective
  have hnil : Group.IsNilpotent f.range := Group.nilpotent_of_surjective f.rangeRestrict hsurj
  rwa [hrange] at hnil

end CentralizerSplitting

section Averaging

lemma card_le_prime_of_index_stabilizer_dvd {t : ℕ} [hp : Fact t.Prime]
    {Q W : Type} [CommGroup Q] [Finite Q] [CommGroup W] [Finite W]
    [MulDistribMulAction Q W]
    (hQ : IsPGroup t Q) (hW : (Nat.card W).Coprime t)
    (hfaith : ∀ q : Q, (∀ w : W, q • w = w) → q = 1)
    (hstab : ∀ w : W, (MulAction.stabilizer Q w).index ∣ t) :
    Nat.card Q ≤ t := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype W := Fintype.ofFinite W
  by_contra hgt
  push Not at hgt
  have hnot_all : ¬ ∃ M : Subgroup Q, M.index = t ∧ ∀ w : W, M ≤ MulAction.stabilizer Q w := by
    rintro ⟨M, hMidx, hMle⟩
    have hMcard : Nat.card M * t = Nat.card Q := by
      rw [← hMidx, Subgroup.card_mul_index]
    have hMgt1 : 1 < Nat.card M := by nlinarith [hp.out.pos]
    have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp hMgt1
    obtain ⟨m, hm1⟩ := exists_ne (1 : M)
    have htriv : ∀ w : W, m.1 • w = w := fun w => hMle w m.2
    exact hm1 (Subtype.ext (hfaith m.1 htriv))
  have hex1 : ∃ w₁ : W, (MulAction.stabilizer Q w₁).index = t := by
    by_contra h1
    push Not at h1
    have htriv : ∀ w : W, MulAction.stabilizer Q w = ⊤ := by
      intro w
      rcases hp.out.eq_one_or_self_of_dvd _ (hstab w) with hidx1 | hidxt
      · exact Subgroup.index_eq_one.mp hidx1
      · exact False.elim (h1 w hidxt)
    have hQ1 : Nat.card Q = 1 := by
      have : Subsingleton Q := ⟨fun a b => by
        have ha : a = 1 := hfaith a fun w => by
          have : a ∈ MulAction.stabilizer Q w := by rw [htriv w]; trivial
          exact this
        have hb : b = 1 := hfaith b fun w => by
          have : b ∈ MulAction.stabilizer Q w := by rw [htriv w]; trivial
          exact this
        rw [ha, hb]⟩
      exact Nat.card_unique
    linarith [hp.out.two_le]
  obtain ⟨w₁, hw₁⟩ := hex1
  set M₁ := MulAction.stabilizer Q w₁
  have hex2 : ∃ w₂ : W, ¬ M₁ ≤ MulAction.stabilizer Q w₂ := by
    by_contra h2
    push Not at h2
    exact hnot_all ⟨M₁, hw₁, h2⟩
  obtain ⟨w₂, hw₂⟩ := hex2
  have hM₁_pg : IsPGroup t M₁ := hQ.to_subgroup M₁
  have hM₁_cop : (Nat.card W).Coprime (Nat.card M₁) := by
    obtain ⟨k, hk⟩ := hM₁_pg.exists_card_eq
    rw [hk]
    exact hW.pow_right k
  have hpow_bij : Function.Bijective (fun w : W => w ^ Nat.card M₁) := by
    refine (Finite.injective_iff_bijective).mp fun a b hab => ?_
    have h1 : (a * b⁻¹) ^ Nat.card M₁ = 1 := by rw [mul_pow, inv_pow, hab, mul_inv_cancel]
    have hd1 : orderOf (a * b⁻¹) ∣ Nat.card M₁ := orderOf_dvd_of_pow_eq_one h1
    have hd2 : orderOf (a * b⁻¹) ∣ Nat.card W := _root_.orderOf_dvd_natCard (a * b⁻¹)
    have hcop_ab : (orderOf (a * b⁻¹)).Coprime (Nat.card M₁) := hM₁_cop.coprime_dvd_left hd2
    have hord1 : orderOf (a * b⁻¹) = 1 :=
      Nat.eq_one_of_dvd_one (hcop_ab.dvd_of_dvd_mul_left (by simpa using hd1))
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord1)
  let rootM₁ : W → W := Function.surjInv hpow_bij.2
  have hroot_pow : ∀ w : W, (rootM₁ w) ^ Nat.card M₁ = w := fun w =>
    Function.surjInv_eq hpow_bij.2 w
  have hroot_inj : ∀ a b : W, a ^ Nat.card M₁ = b ^ Nat.card M₁ → a = b := hpow_bij.1
  let π : W → W := fun w => rootM₁ (∏ m : M₁, m.1 • w)
  have hπ_pow : ∀ w : W, (π w) ^ Nat.card M₁ = ∏ m : M₁, m.1 • w := fun w => hroot_pow _
  have hπ_smul : ∀ (q : Q) (w : W), q • π w = π (q • w) := by
    intro q w
    apply hroot_inj
    rw [← smul_pow', hπ_pow, hπ_pow]
    change (MulDistribMulAction.toMonoidHom W q) (∏ m : M₁, m.1 • w) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    change q • (m.1 • w) = m.1 • (q • w)
    rw [smul_smul, smul_smul, mul_comm]
  have hπ_fix : ∀ (m : M₁) (w : W), m.1 • π w = π w := by
    intro m w
    apply hroot_inj
    rw [← smul_pow', hπ_pow]
    change (MulDistribMulAction.toMonoidHom W m.1) (∏ x : M₁, x.1 • w) = _
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft m) _ _ fun x => ?_
    change m.1 • (x.1 • w) = (m.1 * x.1) • w
    rw [smul_smul]
  have hπ_idem : ∀ w : W, π (π w) = π w := by
    intro w
    apply hroot_inj
    rw [hπ_pow]
    have hfix : ∀ m : M₁, m.1 • π w = π w := fun m => hπ_fix m w
    simp_rw [hfix]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  have hπ_mul : ∀ a b : W, π (a * b) = π a * π b := by
    intro a b
    apply hroot_inj
    rw [mul_pow, hπ_pow, hπ_pow, hπ_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => smul_mul' m.1 a b
  have hπ_inv : ∀ a : W, π a⁻¹ = (π a)⁻¹ := by
    intro a
    apply hroot_inj
    rw [inv_pow, hπ_pow, hπ_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun m _ => smul_inv' m.1 a
  let b : W := w₂ * (π w₂)⁻¹
  have hπ_b : π b = 1 := by
    rw [hπ_mul, hπ_inv, hπ_idem, mul_inv_cancel]
  have hb_not_fix : ¬ M₁ ≤ MulAction.stabilizer Q b := by
    intro hle
    have hπb_eq : π b = b := by
      apply hroot_inj
      rw [hπ_pow]
      have hfix : ∀ m : M₁, m.1 • b = b := fun m => hle m.2
      simp_rw [hfix]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
    have hb1 : b = 1 := hπb_eq.symm.trans hπ_b
    have hw2_eq : w₂ = π w₂ := mul_inv_eq_one.mp hb1
    apply hw₂
    intro m hm
    show m • w₂ = w₂
    rw [hw2_eq]
    exact hπ_fix ⟨m, hm⟩ w₂
  set M₃ := MulAction.stabilizer Q b
  have hM₃_idx : M₃.index = t := by
    rcases hp.out.eq_one_or_self_of_dvd _ (hstab b) with h1 | ht
    · exfalso
      rw [Subgroup.index_eq_one] at h1
      exact hb_not_fix (by dsimp [M₃]; rw [h1]; exact le_top)
    · exact ht
  have hM₁_ne_M₃ : M₁ ≠ M₃ := fun h => hb_not_fix (h ▸ le_rfl)
  have hπ_w₁ : π w₁ = w₁ := by
    apply hroot_inj
    rw [hπ_pow]
    have hfix : ∀ m : M₁, m.1 • w₁ = w₁ := fun m => m.2
    simp_rw [hfix]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  have hstab_prod : MulAction.stabilizer Q (w₁ * b) = M₁ ⊓ M₃ := by
    ext q
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_inf]
    constructor
    · intro hq
      have h1 : π (q • (w₁ * b)) = π (w₁ * b) := congrArg π hq
      rw [← hπ_smul, hπ_mul, hπ_w₁, hπ_b, mul_one] at h1
      have h2 : q • w₁ = w₁ := h1
      have h3 : q • b = b := by
        rw [smul_mul', h2] at hq
        exact mul_left_cancel hq
      exact ⟨h2, h3⟩
    · rintro ⟨h1, h2⟩
      rw [smul_mul', h1, h2]
  have hsup_top : M₁ ⊔ M₃ = ⊤ := by
    have hdvd : (M₁ ⊔ M₃).index ∣ M₁.index := Subgroup.index_dvd_of_le le_sup_left
    rw [hw₁] at hdvd
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | ht
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      have hEq1 : M₁ = M₁ ⊔ M₃ :=
        Subgroup.eq_of_le_of_card_ge le_sup_left (by
          have c1 := Subgroup.card_mul_index M₁
          have c2 := Subgroup.card_mul_index (M₁ ⊔ M₃)
          rw [hw₁] at c1; rw [ht] at c2
          nlinarith [hp.out.pos])
      have hle : M₃ ≤ M₁ := hEq1 ▸ le_sup_right
      have hEq2 : M₃ = M₁ :=
        Subgroup.eq_of_le_of_card_ge hle (by
          have c1 := Subgroup.card_mul_index M₁
          have c2 := Subgroup.card_mul_index M₃
          rw [hw₁] at c1; rw [hM₃_idx] at c2
          nlinarith [hp.out.pos])
      exact hM₁_ne_M₃ hEq2.symm
  have hidx_inf : (M₁ ⊓ M₃).index = t * t := by
    let φ : Q →* (Q ⧸ M₁) × (Q ⧸ M₃) :=
      MonoidHom.prod (QuotientGroup.mk' M₁) (QuotientGroup.mk' M₃)
    have hker : φ.ker = M₁ ⊓ M₃ := by
      ext q
      simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    have hsurj : Function.Surjective φ := by
      rintro ⟨a, b⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M₁ a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M₃ b
      have hxy : x⁻¹ * y ∈ M₁ ⊔ M₃ := by rw [hsup_top]; trivial
      rw [mem_sup_of_normal_left M₁ M₃] at hxy
      obtain ⟨m₁, hm₁, m₃, hm₃, hEq⟩ := hxy
      refine ⟨x * m₁, Prod.ext ?_ ?_⟩
      · change QuotientGroup.mk' M₁ (x * m₁) = QuotientGroup.mk' M₁ x
        rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff m₁).mpr hm₁, mul_one]
      · change QuotientGroup.mk' M₃ (x * m₁) = QuotientGroup.mk' M₃ y
        have hxm : x * m₁ = y * m₃⁻¹ := by
          calc x * m₁ = x * (m₁ * m₃) * m₃⁻¹ := by group
            _ = x * (x⁻¹ * y) * m₃⁻¹ := by rw [hEq]
            _ = y * m₃⁻¹ := by group
        rw [hxm, map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff m₃⁻¹).mpr (M₃.inv_mem hm₃), mul_one]
    have heq := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    change Nat.card (Q ⧸ (M₁ ⊓ M₃)) = t * t
    rw [Nat.card_congr heq.toEquiv, Nat.card_prod]
    change M₁.index * M₃.index = t * t
    rw [hw₁, hM₃_idx]
  have hdvd_t := hstab (w₁ * b)
  rw [hstab_prod, hidx_inf] at hdvd_t
  have hlt : t < t * t := by nlinarith [hp.out.two_le]
  have hle : t * t ≤ t := Nat.le_of_dvd hp.out.pos hdvd_t
  omega

end Averaging

end Part2B

end ModPart2B

section ModPart2C

open Subgroup

namespace Part2C

lemma zpow_zmod_add {F : Type*} [Field F] {p : ℕ} [NeZero p] {ζ : F} (hζ : ζ ^ p = 1)
    (a b : ZMod p) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv : p * ((a.val + b.val) / p) + (a.val + b.val) % p = a.val + b.val :=
    Nat.div_add_mod _ _
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

lemma sum_zmod_root {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] {ζ : F}
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (j : ZMod p) :
    ∑ i : ZMod p, ζ ^ (j * i).val = if j = 0 then (p : F) else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [if_neg hj]
    have hmul : ∀ i : ZMod p, ζ ^ (j * i).val = (ζ ^ j.val) ^ i.val := by
      intro i
      rw [← pow_mul, ZMod.val_mul]
      have hdiv : p * ((j.val * i.val) / p) + (j.val * i.val) % p = j.val * i.val :=
        Nat.div_add_mod _ _
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hζp, one_pow, one_mul]
    simp_rw [hmul]
    set ω := ζ ^ j.val
    have hωp : ω ^ p = 1 := by
      dsimp [ω]; rw [← pow_mul, mul_comm, pow_mul, hζp, one_pow]
    have hω1 : ω ≠ 1 := by
      intro hEq
      have hord : orderOf ζ = p := by
        have hdvd : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζp
        rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
        · exact False.elim (hζ1 (orderOf_eq_one_iff.mp h1))
        · exact hp'
      have hdvd : p ∣ j.val := by
        have h1 : orderOf ζ ∣ j.val := orderOf_dvd_of_pow_eq_one (show ζ ^ j.val = 1 from hEq)
        rwa [hord] at h1
      have hlt : j.val < p := ZMod.val_lt j
      have hj0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact hj ((ZMod.val_eq_zero j).mp hj0)
    have hsum_range : ∑ i : ZMod p, ω ^ i.val = ∑ k ∈ Finset.range p, ω ^ k := by
      let eqv : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
      have hval : ∀ k : Fin p, (eqv k).val = k.val := fun k => by
        cases p with
        | zero => exact False.elim (hp.out.ne_zero rfl)
        | succ m => rfl
      have h1 : ∑ i : ZMod p, ω ^ i.val = ∑ k : Fin p, ω ^ k.val := by
        refine (Fintype.sum_equiv eqv _ _ fun k => by rw [hval k]).symm
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ k ∈ Finset.range p, ω ^ k) * (ω - 1) = ω ^ p - 1 := geom_sum_mul ω p
    rw [hωp, sub_self] at hgeom
    rw [hsum_range]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1)

lemma exists_prime_root_of_unity {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime] (hpq : p ≠ q) :
    ∃ ζ : AlgebraicClosure (ZMod q), ζ ^ p = 1 ∧ ζ ≠ 1 := by
  let F := AlgebraicClosure (ZMod q)
  have : CharP F q := charP_of_injective_algebraMap (algebraMap (ZMod q) F).injective q
  let P : Polynomial F := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hp2 : 2 ≤ p := hp.out.two_le
  have hP_deg : P.natDegree = p - 1 := by
    have hsplit : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      have : p = (p - 1) + 1 := by omega
      conv_lhs => rw [this, Finset.range_add_one]
    have hnotmem : p - 1 ∉ Finset.range (p - 1) := by simp
    have hP_eq : P = Polynomial.X ^ (p - 1) + ∑ i ∈ Finset.range (p - 1), Polynomial.X ^ i := by
      dsimp [P]; rw [hsplit, Finset.sum_insert hnotmem]
    rw [hP_eq]
    have hlt : (∑ i ∈ Finset.range (p - 1), (Polynomial.X : Polynomial F) ^ i).natDegree <
        (Polynomial.X ^ (p - 1) : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      change Finset.sup (Finset.range (p - 1)) (fun i => ((Polynomial.X : Polynomial F) ^ i).natDegree) < p - 1
      rw [Finset.sup_lt_iff (by omega : 0 < p - 1)]
      intro i hi
      rw [Polynomial.natDegree_X_pow]
      exact Finset.mem_range.mp hi
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdeg_ne : P.degree ≠ 0 := by
    intro h0
    have hnat0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P hdeg_ne
  refine ⟨ζ, ?_, ?_⟩
  · have heval : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
      simpa [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        Polynomial.eval_X] using hζ
    have hgeom : (∑ i ∈ Finset.range p, ζ ^ i) * (ζ - 1) = ζ ^ p - 1 := geom_sum_mul ζ p
    rw [heval, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  · intro h1
    subst h1
    have heval : (p : F) = 0 := by
      simpa [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        Polynomial.eval_X] using hζ
    have hdvd : q ∣ p := (CharP.cast_eq_zero_iff F q p).mp heval
    rcases hp.out.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
    · exact hq.out.ne_one hq1
    · exact hpq hqp.symm

lemma mul_dvd_finrank_of_frobenius_action
    {q p r : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hpq : p ≠ q)
    {K U : Type} [Group K] [Finite K]
    [AddCommGroup U] [Module (ZMod q) U] [FiniteDimensional (ZMod q) U]
    (ρ₀ : Representation (ZMod q) K U)
    (Cp : Subgroup K) [hCp_norm : Cp.Normal] (hCp_card : Nat.card Cp = p)
    (hCp_free : ∀ u : U, (∀ c ∈ Cp, ρ₀ c u = u) → u = 0)
    (hconj : q * r ∣ Nat.card (MonoidHom.range (MulAut.conjNormal (H := Cp) : K →* MulAut Cp))) :
    q * r ∣ Module.finrank (ZMod q) U := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  set n := Module.finrank (ZMod q) U
  let b : Module.Basis (Fin n) (ZMod q) U := Module.finBasis (ZMod q) U
  let F := AlgebraicClosure (ZMod q)
  have : CharP F q := charP_of_injective_algebraMap (algebraMap (ZMod q) F).injective q
  let alg : ZMod q →+* F := algebraMap (ZMod q) F
  let V := Fin n → F
  let mat : K →* Matrix (Fin n) (Fin n) F := {
    toFun := fun k => (LinearMap.toMatrix b b (ρ₀ k)).map alg
    map_one' := by
      simp only [map_one, LinearMap.toMatrix_one]
      ext i j; simp [Matrix.one_apply]
    map_mul' := fun k₁ k₂ => by
      simp only [map_mul, LinearMap.toMatrix_mul, Matrix.map_mul]
  }
  let ρ : K →* (V →ₗ[F] V) := {
    toFun := fun k => Matrix.toLin' (mat k)
    map_one' := by simp only [map_one, Matrix.toLin'_one]; rfl
    map_mul' := fun k₁ k₂ => by simp only [map_mul, Matrix.toLin'_mul]; rfl
  }
  have : IsCyclic Cp := isCyclic_of_prime_card hCp_card
  obtain ⟨c, hc_gen⟩ := IsCyclic.exists_generator (α := Cp)
  have hc_ord : orderOf c = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc_gen, hCp_card]
  have hcp_one : c.1 ^ p = 1 := by
    have : c ^ p = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one c
    exact congrArg Subtype.val this
  have hker_sub : LinearMap.ker (ρ c.1 - 1) = ⊥ := by
    have hker₀ : LinearMap.ker (ρ₀ c.1 - 1) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro u hu
      have hfix : ρ₀ c.1 u = u := sub_eq_zero.mp hu
      refine hCp_free u fun x hx => ?_
      obtain ⟨m, hm⟩ := hc_gen ⟨x, hx⟩
      have hxm : x = c.1 ^ m := congrArg Subtype.val hm.symm
      rw [hxm]
      have hfix_zpow : ∀ m : ℤ, ρ₀ (c.1 ^ m) u = u := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [zpow_add, zpow_one, map_mul, Module.End.mul_apply, hfix, ih]
        | pred k ih =>
          have hinv : ρ₀ c.1⁻¹ u = u := by
            have h1 : ρ₀ c.1⁻¹ (ρ₀ c.1 u) = ρ₀ c.1⁻¹ u := congrArg (ρ₀ c.1⁻¹) hfix
            have h2 : ρ₀ c.1⁻¹ (ρ₀ c.1 u) = u := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            exact h1.symm.trans h2
          rw [zpow_sub, zpow_one, map_mul, Module.End.mul_apply, hinv, ih]
      exact hfix_zpow m
    let M₀ : Matrix (Fin n) (Fin n) (ZMod q) := LinearMap.toMatrix b b (ρ₀ c.1 - 1)
    have hdet₀ : M₀.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hu : (ρ₀ c.1 - 1) (b.equivFun.symm v) = 0 := by
        apply b.equivFun.injective
        have h1 := LinearMap.toMatrix_mulVec_repr b b (ρ₀ c.1 - 1) (b.equivFun.symm v)
        have hrepr : (b.repr (b.equivFun.symm v) : Fin n → ZMod q) = v := by
          ext i; exact congrFun (b.equivFun.apply_symm_apply v) i
        have h2 : (b.repr ((ρ₀ c.1 - 1) (b.equivFun.symm v)) : Fin n → ZMod q) = 0 := by
          rw [← h1, hrepr]; exact hv0
        ext i
        simpa using congrFun h2 i
      have hzero := LinearMap.ker_eq_bot'.mp hker₀ _ hu
      have hvzero : v = 0 := by
        ext i
        have h1 := congrArg b.equivFun hzero
        have h2 := congrFun (b.equivFun.apply_symm_apply v) i
        rw [← h2]
        simpa using congrFun h1 i
      exact hv_ne hvzero
    have hM_eq : mat c.1 - 1 = M₀.map alg := by
      dsimp [mat, M₀]
      rw [map_sub, LinearMap.toMatrix_one]
      ext i j
      simp [Matrix.one_apply]
    have hdetF : (mat c.1 - 1).det ≠ 0 := by
      rw [hM_eq]
      have hmd : (M₀.map alg).det = alg M₀.det := (RingHom.map_det alg M₀).symm
      rw [hmd]
      exact fun h => hdet₀ (alg.injective (by simpa using h))
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    have hmul : (mat c.1 - 1).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact hv
    exact hdetF (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hmul⟩)
  obtain ⟨ζ, hζp, hζ1⟩ := exists_prime_root_of_unity (q := q) (p := p) hpq
  have hp_neF : (p : F) ≠ 0 := by
    intro h0
    have hdvd : q ∣ p := (CharP.cast_eq_zero_iff F q p).mp h0
    rcases hp.out.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
    · exact hq.out.ne_one hq1
    · exact hpq hqp.symm
  have hcpow_add : ∀ a b : ZMod p, c.1 ^ (a + b).val = c.1 ^ a.val * c.1 ^ b.val := by
    intro a b
    rw [← pow_add, ZMod.val_add]
    have hdiv : p * ((a.val + b.val) / p) + (a.val + b.val) % p = a.val + b.val :=
      Nat.div_add_mod _ _
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hcp_one, one_pow, one_mul]
  let e : ZMod p → (V →ₗ[F] V) := fun j =>
    (p : F)⁻¹ • ∑ i : ZMod p, (ζ ^ (-(j * i)).val) • ρ (c.1 ^ i.val)
  have he_mul : ∀ j l : ZMod p, e j ∘ₗ e l = if j = l then e j else 0 := by
    intro j l
    apply LinearMap.ext
    intro v
    simp only [e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum, Finset.smul_sum, smul_smul, ← mul_assoc]
    trans ∑ i₁ : ZMod p, ∑ t : ZMod p,
        ((p : F)⁻¹ * (p : F)⁻¹ * ζ ^ (-(j * t)).val * ζ ^ ((j - l) * i₁).val) •
          ρ (c.1 ^ t.val) v
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      refine Fintype.sum_equiv (Equiv.addLeft i₁) _ _ fun i₂ => ?_
      change _ = ((p : F)⁻¹ * (p : F)⁻¹ * ζ ^ (-(j * (i₁ + i₂))).val * ζ ^ ((j - l) * i₁).val) •
        ρ (c.1 ^ (i₁ + i₂).val) v
      rw [add_comm i₁ i₂, hcpow_add, map_mul, Module.End.mul_apply, add_comm i₂ i₁]
      congr 1
      have hexp : -(j * (i₁ + i₂)) + (j - l) * i₁ = -(l * i₁) + -(j * i₂) := by ring
      have hζeq : ζ ^ (-(j * (i₁ + i₂))).val * ζ ^ ((j - l) * i₁).val =
          ζ ^ (-(l * i₁)).val * ζ ^ (-(j * i₂)).val := by
        rw [← zpow_zmod_add hζp, hexp, zpow_zmod_add hζp]
      calc (p : F)⁻¹ * ζ ^ (-(l * i₁)).val * (p : F)⁻¹ * ζ ^ (-(j * i₂)).val
          = (p : F)⁻¹ * (p : F)⁻¹ * (ζ ^ (-(l * i₁)).val * ζ ^ (-(j * i₂)).val) := by ring
        _ = (p : F)⁻¹ * (p : F)⁻¹ * (ζ ^ (-(j * (i₁ + i₂))).val * ζ ^ ((j - l) * i₁).val) := by
          rw [hζeq]
        _ = (p : F)⁻¹ * (p : F)⁻¹ * ζ ^ (-(j * (i₁ + i₂))).val * ζ ^ ((j - l) * i₁).val := by ring
    rw [Finset.sum_comm]
    have hfactor : ∀ t : ZMod p,
        ∑ i₁ : ZMod p,
          ((p : F)⁻¹ * (p : F)⁻¹ * ζ ^ (-(j * t)).val * ζ ^ ((j - l) * i₁).val) •
            ρ (c.1 ^ t.val) v =
        ((p : F)⁻¹ * (p : F)⁻¹ * ζ ^ (-(j * t)).val *
          (∑ i₁ : ZMod p, ζ ^ ((j - l) * i₁).val)) • ρ (c.1 ^ t.val) v := by
      intro t
      rw [Finset.mul_sum, Finset.sum_smul]
    simp_rw [hfactor, sum_zmod_root hζp hζ1]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl]
      simp only [sub_self, ↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      calc (p : F)⁻¹ * (p : F)⁻¹ * ζ ^ (-(j * t)).val * (p : F)
          = (p : F)⁻¹ * ((p : F)⁻¹ * (p : F)) * ζ ^ (-(j * t)).val := by ring
        _ = (p : F)⁻¹ * ζ ^ (-(j * t)).val := by rw [inv_mul_cancel₀ hp_neF, mul_one]
    · have hsub_ne : j - l ≠ 0 := sub_ne_zero.mpr hjl
      rw [if_neg hjl]
      simp only [if_neg hsub_ne, mul_zero, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply]
  have he_sum : ∑ j : ZMod p, e j = 1 := by
    apply LinearMap.ext
    intro v
    simp only [e, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hterm : ∀ i : ZMod p,
        ∑ j : ZMod p, ((p : F)⁻¹ * ζ ^ (-(j * i)).val) • ρ (c.1 ^ i.val) v =
        ((p : F)⁻¹ * ∑ j : ZMod p, ζ ^ ((-i) * j).val) • ρ (c.1 ^ i.val) v := by
      intro i
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      have : -(j * i) = (-i) * j := by ring
      rw [this]
    simp_rw [hterm, sum_zmod_root hζp hζ1]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp [inv_mul_cancel₀ hp_neF]
    · intro i _ hi
      have hni : -i ≠ 0 := neg_ne_zero.mpr hi
      simp [hni]
    · intro h; exact False.elim (h (Finset.mem_univ 0))
  have he0 : e 0 = 0 := by
    have hcomp : (ρ c.1 - 1) ∘ₗ e 0 = 0 := by
      apply LinearMap.ext
      intro v
      simp only [e, zero_mul, neg_zero, ZMod.val_zero, pow_zero, one_smul, LinearMap.comp_apply,
        LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.zero_apply, map_smul, map_sum]
      suffices h : ∑ i : ZMod p, (ρ c.1 (ρ (c.1 ^ i.val) v) - ρ (c.1 ^ i.val) v) = 0 by
        rw [h, smul_zero]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun i => ?_
      change ρ c.1 (ρ (c.1 ^ i.val) v) = ρ (c.1 ^ (1 + i).val) v
      rw [hcpow_add, map_mul, Module.End.mul_apply]
      have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
      rw [h1val, pow_one]
    apply LinearMap.ext
    intro v
    have hv : e 0 v ∈ LinearMap.ker (ρ c.1 - 1) := by
      change (ρ c.1 - 1) (e 0 v) = 0
      simpa using congrArg (fun f : V →ₗ[F] V => f v) hcomp
    rw [hker_sub, Submodule.mem_bot] at hv
    exact hv
  let equivPi : V ≃ₗ[F] (∀ j : ZMod p, LinearMap.range (e j)) := {
    toFun := fun v j => ⟨e j v, ⟨v, rfl⟩⟩
    map_add' := fun u v => by ext j; simp
    map_smul' := fun a v => by ext j; simp
    invFun := fun f => ∑ j : ZMod p, (f j).1
    left_inv := fun v => by
      have := congrArg (fun g : V →ₗ[F] V => g v) he_sum
      simpa using this
    right_inv := fun f => by
      funext j
      apply Subtype.ext
      change e j (∑ l : ZMod p, (f l).1) = (f j).1
      rw [map_sum, Finset.sum_eq_single j]
      · obtain ⟨w, hw⟩ := (f j).2
        rw [← hw]
        have := congrArg (fun g : V →ₗ[F] V => g w) (he_mul j j)
        simpa using this
      · intro l _ hlj
        obtain ⟨w, hw⟩ := (f l).2
        rw [← hw]
        have := congrArg (fun g : V →ₗ[F] V => g w) (he_mul j l)
        simpa [Ne.symm hlj] using this
      · intro h; exact False.elim (h (Finset.mem_univ j))
  }
  have hfinrank_sum : n = ∑ j : ZMod p, Module.finrank F (LinearMap.range (e j)) := by
    have h1 : Module.finrank F V = n := Module.finrank_fin_fun F
    exact h1.symm.trans ((LinearEquiv.finrank_eq equivPi).trans (Module.finrank_pi_fintype F))
  have hfinrank_units : n = ∑ u : (ZMod p)ˣ, Module.finrank F (LinearMap.range (e (u : ZMod p))) := by
    refine hfinrank_sum.trans ?_
    have h0 : Module.finrank F (LinearMap.range (e 0)) = 0 := by
      rw [he0, LinearMap.range_zero, finrank_bot]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h0, zero_add]
    let emb : (ZMod p)ˣ ≃ (Finset.univ.erase (0 : ZMod p)) := {
      toFun := fun u => ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩
      invFun := fun j => Units.mk0 j.1 (Finset.mem_erase.mp j.2).1
      left_inv := fun u => by ext; rfl
      right_inv := fun j => by ext; rfl
    }
    rw [← Finset.sum_coe_sort]
    exact (Fintype.sum_equiv emb _ _ fun _ => rfl).symm
  have hconj_spec : ∀ (k : K), ∃ u : (ZMod p)ˣ, k * c.1 * k⁻¹ = c.1 ^ (u : ZMod p).val := by
    intro k
    have hmem : k * c.1 * k⁻¹ ∈ Cp := hCp_norm.conj_mem c.1 c.2 k
    obtain ⟨m, hm⟩ := hc_gen ⟨k * c.1 * k⁻¹, hmem⟩
    have h1 : (⟨k * c.1 * k⁻¹, hmem⟩ : Cp) = c ^ m := hm.symm
    let u0 : ZMod p := (m : ZMod p)
    have hu0_ne : u0 ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0
      obtain ⟨t, rfl⟩ := hdvd
      have hpow : c ^ ((p : ℤ) * t) = 1 := by
        rw [zpow_mul, zpow_natCast, ← hc_ord, pow_orderOf_eq_one, one_zpow]
      rw [hpow] at h1
      have hc1 : c.1 = 1 := by
        have hEq : k * c.1 * k⁻¹ = 1 := congrArg Subtype.val h1
        calc c.1 = k⁻¹ * (k * c.1 * k⁻¹) * k := by group
          _ = k⁻¹ * 1 * k := by rw [hEq]
          _ = 1 := by group
      have : orderOf c = 1 := orderOf_eq_one_iff.mpr (Subtype.ext hc1)
      rw [hc_ord] at this
      exact hp.out.ne_one this
    refine ⟨Units.mk0 u0 hu0_ne, ?_⟩
    have hEq : k * c.1 * k⁻¹ = c.1 ^ m := congrArg Subtype.val h1
    rw [hEq]
    have hmod : (m : ℤ) - (u0.val : ℤ) = (p : ℤ) * ((m - u0.val) / p) := by
      have hd : (p : ℤ) ∣ m - (u0.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [u0]
      exact (Int.mul_ediv_cancel' hd).symm
    have hm_eq : m = (u0.val : ℤ) + (p : ℤ) * ((m - u0.val) / p) := by omega
    rw [hm_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hcp_one, one_zpow, mul_one]
    rfl
  have hunit_unique : ∀ (u₁ u₂ : (ZMod p)ˣ),
      c.1 ^ (u₁ : ZMod p).val = c.1 ^ (u₂ : ZMod p).val → u₁ = u₂ := by
    intro u₁ u₂ hEq
    have hEqc : c ^ (u₁ : ZMod p).val = c ^ (u₂ : ZMod p).val := Subtype.ext hEq
    have hsub : c ^ (((u₁ : ZMod p).val : ℤ) - ((u₂ : ZMod p).val : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, hEqc, mul_inv_cancel]
    have hdvd : (p : ℤ) ∣ ((u₁ : ZMod p).val : ℤ) - ((u₂ : ZMod p).val : ℤ) := by
      have h1 : (orderOf c : ℤ) ∣ ((u₁ : ZMod p).val : ℤ) - ((u₂ : ZMod p).val : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hsub
      rwa [hc_ord] at h1
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    ext
    simpa [sub_eq_zero] using hz
  let φ : K →* (ZMod p)ˣ := {
    toFun := fun k => Classical.choose (hconj_spec k)
    map_one' := by
      set u : (ZMod p)ˣ := Classical.choose (hconj_spec 1)
      have hspec : (1 : K) * c.1 * (1 : K)⁻¹ = c.1 ^ (u : ZMod p).val :=
        Classical.choose_spec (hconj_spec 1)
      simp only [one_mul, inv_one, mul_one] at hspec
      apply hunit_unique
      have h1val : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := ZMod.val_one p
      change c.1 ^ (u : ZMod p).val = c.1 ^ ((1 : (ZMod p)ˣ) : ZMod p).val
      rw [h1val, pow_one]
      exact hspec.symm
    map_mul' := fun k₁ k₂ => by
      have h1 := Classical.choose_spec (hconj_spec k₁)
      have h2 := Classical.choose_spec (hconj_spec k₂)
      have h12 := Classical.choose_spec (hconj_spec (k₁ * k₂))
      set u₁ := Classical.choose (hconj_spec k₁)
      set u₂ := Classical.choose (hconj_spec k₂)
      set u₁₂ := Classical.choose (hconj_spec (k₁ * k₂))
      apply hunit_unique
      have hconj12 : (k₁ * k₂) * c.1 * (k₁ * k₂)⁻¹ = c.1 ^ ((u₁ * u₂ : (ZMod p)ˣ) : ZMod p).val := by
        have hstep1 : (k₁ * k₂) * c.1 * (k₁ * k₂)⁻¹ = k₁ * (k₂ * c.1 * k₂⁻¹) * k₁⁻¹ := by group
        rw [hstep1, h2]
        have hpow_conj : k₁ * c.1 ^ (u₂ : ZMod p).val * k₁⁻¹ = (k₁ * c.1 * k₁⁻¹) ^ (u₂ : ZMod p).val := by
          have := map_pow (MulAut.conj k₁) c.1 (u₂ : ZMod p).val
          simp only [MulAut.conj_apply] at this
          exact this
        rw [hpow_conj, h1, ← pow_mul]
        change _ = c.1 ^ ((u₁ : ZMod p) * (u₂ : ZMod p)).val
        rw [ZMod.val_mul]
        have hdiv : p * (((u₁ : ZMod p).val * (u₂ : ZMod p).val) / p) +
            ((u₁ : ZMod p).val * (u₂ : ZMod p).val) % p =
            (u₁ : ZMod p).val * (u₂ : ZMod p).val := Nat.div_add_mod _ _
        conv_lhs => rw [← hdiv, pow_add, pow_mul, hcp_one, one_pow, one_mul]
      exact h12.symm.trans hconj12
  }
  have hker_eq : φ.ker = (MulAut.conjNormal (H := Cp) : K →* MulAut Cp).ker := by
    ext k
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hk
      have hspec : k * c.1 * k⁻¹ = c.1 ^ (φ k : ZMod p).val := Classical.choose_spec (hconj_spec k)
      rw [hk] at hspec
      have h1val : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := ZMod.val_one p
      rw [h1val, pow_one] at hspec
      ext ⟨x, hx⟩
      obtain ⟨m, hm⟩ := hc_gen ⟨x, hx⟩
      have hxm : x = c.1 ^ m := congrArg Subtype.val hm.symm
      change k * x * k⁻¹ = x
      rw [hxm]
      have := map_zpow (MulAut.conj k) c.1 m
      simpa [MulAut.conj_apply, hspec] using this
    · intro hk
      have hfix : k * c.1 * k⁻¹ = c.1 := by
        have h1 := congrArg (fun ψ : MulAut Cp => (ψ c).1) hk
        exact h1
      have hspec : k * c.1 * k⁻¹ = c.1 ^ (φ k : ZMod p).val := Classical.choose_spec (hconj_spec k)
      apply hunit_unique
      have h1val : ((1 : (ZMod p)ˣ) : ZMod p).val = 1 := ZMod.val_one p
      rw [h1val, pow_one]
      exact hspec.symm.trans hfix
  have hcard_range : Nat.card φ.range =
      Nat.card (MonoidHom.range (MulAut.conjNormal (H := Cp) : K →* MulAut Cp)) := by
    have e1 := QuotientGroup.quotientKerEquivRange φ
    have e2 := QuotientGroup.quotientKerEquivRange (MulAut.conjNormal (H := Cp) : K →* MulAut Cp)
    have e3 := QuotientGroup.quotientMulEquivOfEq hker_eq
    rw [← Nat.card_congr e1.toEquiv, ← Nat.card_congr e2.toEquiv, Nat.card_congr e3.toEquiv]
  have hconj_e : ∀ (k : K) (j : ZMod p),
      ρ k ∘ₗ e j ∘ₗ ρ k⁻¹ = e (((φ k)⁻¹ : (ZMod p)ˣ) * j) := by
    intro k j
    have hspec : k * c.1 * k⁻¹ = c.1 ^ (φ k : ZMod p).val := Classical.choose_spec (hconj_spec k)
    have hpow_conj : ∀ i : ZMod p, k * c.1 ^ i.val * k⁻¹ = c.1 ^ ((φ k : ZMod p) * i).val := by
      intro i
      have := map_pow (MulAut.conj k) c.1 i.val
      simp only [MulAut.conj_apply] at this
      rw [this, hspec, ← pow_mul, ZMod.val_mul]
      have hdiv : p * (((φ k : ZMod p).val * i.val) / p) +
          ((φ k : ZMod p).val * i.val) % p = (φ k : ZMod p).val * i.val := Nat.div_add_mod _ _
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hcp_one, one_pow, one_mul]
    apply LinearMap.ext
    intro v
    simp only [e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum, Finset.smul_sum]
    let mulU : ZMod p ≃ ZMod p := {
      toFun := fun i => (φ k : ZMod p) * i
      invFun := fun i => (((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * i
      left_inv := fun i => by
        dsimp
        rw [← mul_assoc]
        have hu : (((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * (φ k : ZMod p) = 1 := by
          exact_mod_cast Units.inv_mul (φ k)
        rw [hu, one_mul]
      right_inv := fun i => by
        dsimp
        rw [← mul_assoc]
        have hu : (φ k : ZMod p) * (((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          exact_mod_cast Units.mul_inv (φ k)
        rw [hu, one_mul]
    }
    rw [← Finset.smul_sum, ← Finset.smul_sum]
    congr 1
    refine Fintype.sum_equiv mulU _ _ fun i => ?_
    have hrho : ρ k (ρ (c.1 ^ i.val) (ρ k⁻¹ v)) = ρ (c.1 ^ ((φ k : ZMod p) * i).val) v := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hpow_conj i]
    change ζ ^ (-(j * i)).val • ρ k (ρ (c.1 ^ i.val) (ρ k⁻¹ v)) =
      ζ ^ (-((((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * j * ((φ k : ZMod p) * i))).val •
        ρ (c.1 ^ ((φ k : ZMod p) * i).val) v
    rw [hrho]
    congr 2
    have hinv : (((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * j * ((φ k : ZMod p) * i) = j * i := by
      have hu : (((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * (φ k : ZMod p) = 1 := by
        exact_mod_cast Units.inv_mul (φ k)
      calc (((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * j * ((φ k : ZMod p) * i)
          = ((((φ k)⁻¹ : (ZMod p)ˣ) : ZMod p) * (φ k : ZMod p)) * (j * i) := by ring
        _ = j * i := by rw [hu, one_mul]
    exact congrArg (fun x : ZMod p => (-x).val) hinv.symm
  have hdim_eq : ∀ (k : K) (u : (ZMod p)ˣ),
      Module.finrank F (LinearMap.range (e ((φ k * u : (ZMod p)ˣ) : ZMod p))) =
      Module.finrank F (LinearMap.range (e (u : ZMod p))) := by
    intro k u
    let k' := k⁻¹
    have hk' : ((φ k')⁻¹ : (ZMod p)ˣ) = φ k := by simp [k']
    have hconj' : ρ k' ∘ₗ e (u : ZMod p) ∘ₗ ρ k'⁻¹ = e ((φ k * u : (ZMod p)ˣ) : ZMod p) := by
      rw [hconj_e k' (u : ZMod p), hk']
      rfl
    have hmap : LinearMap.range (e ((φ k * u : (ZMod p)ˣ) : ZMod p)) =
        (LinearMap.range (e (u : ZMod p))).map (ρ k') := by
      rw [← hconj', LinearMap.range_comp, LinearMap.range_comp]
      have hsurj : LinearMap.range (ρ k'⁻¹) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro y
        exact ⟨ρ k' y, by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
      rw [hsurj, Submodule.map_top]
    rw [hmap]
    have hinj : Function.Injective (ρ k') := fun x y hxy => by
      have := congrArg (ρ k'⁻¹) hxy
      simpa [← Module.End.mul_apply, ← map_mul] using this
    exact (LinearEquiv.ofBijective ((ρ k').submoduleMap (LinearMap.range (e (u : ZMod p))))
      ⟨fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)),
       fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩).finrank_eq.symm
  set H : Subgroup (ZMod p)ˣ := φ.range
  have hdim_orbit : ∀ (h : H) (u : (ZMod p)ˣ),
      Module.finrank F (LinearMap.range (e ((h.1 * u : (ZMod p)ˣ) : ZMod p))) =
      Module.finrank F (LinearMap.range (e (u : ZMod p))) := by
    rintro ⟨_, k, rfl⟩ u
    exact hdim_eq k u
  have hH_dvd : Nat.card H ∣ n := by
    rw [hfinrank_units]
    let eqv : H × ((ZMod p)ˣ ⧸ H) ≃ (ZMod p)ˣ := {
      toFun := fun p' => p'.1.1 * p'.2.out
      invFun := fun u => (⟨u * (QuotientGroup.mk' H u).out⁻¹, by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' H (u * (QuotientGroup.mk' H u).out⁻¹) = 1
        rw [map_mul, map_inv]
        have hout : QuotientGroup.mk' H (QuotientGroup.mk' H u).out = QuotientGroup.mk' H u := by
          rw [QuotientGroup.mk'_apply]
          exact Quotient.out_eq (QuotientGroup.mk' H u)
        rw [hout, mul_inv_cancel]⟩, QuotientGroup.mk' H u)
      left_inv := fun ⟨h, q'⟩ => by
        have hq : QuotientGroup.mk' H (h.1 * q'.out) = q' := by
          rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul,
            QuotientGroup.mk'_apply]
          exact Quotient.out_eq q'
        refine Prod.ext (Subtype.ext ?_) hq
        dsimp only
        rw [hq]
        group
      right_inv := fun u => by simp
    }
    have hsum : ∑ u : (ZMod p)ˣ, Module.finrank F (LinearMap.range (e (u : ZMod p))) =
        ∑ p' : H × ((ZMod p)ˣ ⧸ H),
          Module.finrank F (LinearMap.range (e ((eqv p' : (ZMod p)ˣ) : ZMod p))) := by
      exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    rw [hsum, Fintype.sum_prod_type]
    have hconst : ∀ (h : H) (q' : (ZMod p)ˣ ⧸ H),
        Module.finrank F (LinearMap.range (e ((eqv (h, q') : (ZMod p)ˣ) : ZMod p))) =
        Module.finrank F (LinearMap.range (e ((q'.out : (ZMod p)ˣ) : ZMod p))) := by
      intro h q'
      exact hdim_orbit h q'.out
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card]
    exact dvd_mul_right (Nat.card H) _
  rw [hcard_range] at hH_dvd
  exact hconj.trans hH_dvd

end Part2C

end ModPart2C

section ModPart1A

open Module Representation

namespace Part1A

abbrev cd (G : Type) [Group G] : Set ℕ := OMA.S_mo_327987.cd G

lemma isIrreducible_of_equiv {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (h : ρ.IsIrreducible) : σ.IsIrreducible := by
  let iso : Subrepresentation ρ ≃o Subrepresentation σ := {
    toFun := fun S => {
      toSubmodule := S.toSubmodule.map e.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := fun g w hw => by
        obtain ⟨v, hv, rfl⟩ := hw
        refine ⟨ρ g v, S.apply_mem_toSubmodule g hv, ?_⟩
        exact IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
    }
    invFun := fun T => {
      toSubmodule := T.toSubmodule.comap e.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := fun g v hv => by
        change e.toLinearEquiv (ρ g v) ∈ T.toSubmodule
        have hcomm : e.toLinearEquiv (ρ g v) = σ g (e.toLinearEquiv v) :=
          IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
        rw [hcomm]
        exact T.apply_mem_toSubmodule g hv
    }
    left_inv := fun S => by
      ext v
      change e.toLinearEquiv v ∈ S.toSubmodule.map e.toLinearEquiv.toLinearMap ↔ v ∈ S.toSubmodule
      simp
    right_inv := fun T => by
      ext w
      change w ∈ (T.toSubmodule.comap e.toLinearEquiv.toLinearMap).map e.toLinearEquiv.toLinearMap ↔
        w ∈ T.toSubmodule
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hw
        refine ⟨e.toLinearEquiv.symm w, ?_, e.toLinearEquiv.apply_symm_apply w⟩
        change e.toLinearEquiv (e.toLinearEquiv.symm w) ∈ T.toSubmodule
        rwa [e.toLinearEquiv.apply_symm_apply]
    map_rel_iff' := fun {S₁ S₂} => by
      constructor
      · intro hle v hv
        have h1 : e.toLinearEquiv v ∈ S₂.toSubmodule.map e.toLinearEquiv.toLinearMap :=
          hle ⟨v, hv, rfl⟩
        obtain ⟨u, hu, heq⟩ := h1
        exact e.toLinearEquiv.injective heq ▸ hu
      · intro hle w hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact ⟨v, hle hv, rfl⟩
  }
  exact iso.isSimpleOrder_iff.mp h

lemma finrank_pos_of_isIrreducible {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) : 0 < finrank ℂ V := by
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := h.bot_ne_top
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    ext v
    change v ∈ (⊥ : Submodule ℂ V) ↔ v ∈ (⊤ : Submodule ℂ V)
    simp [Subsingleton.elim v 0]
  exact Module.finrank_pos

lemma cd_mono_of_surjective {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : cd H ⊆ cd G := by
  rintro d ⟨V, hA, hM, hFD, ρ, hirr, hdim⟩
  refine ⟨V, hA, hM, hFD, ρ.comp f, ?_, hdim⟩
  let iso : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ := {
    toFun := fun S => {
      toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun h v hv => by
        obtain ⟨g, rfl⟩ := hf h
        exact S.apply_mem_toSubmodule g hv
    }
    invFun := fun S => {
      toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (f g) hv
    }
    left_inv := fun S => by ext v; rfl
    right_inv := fun S => by ext v; rfl
    map_rel_iff' := fun {S T} => Iff.rfl
  }
  exact iso.isSimpleOrder_iff.mpr hirr

lemma cd_eq_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) : cd G = cd H :=
  Set.Subset.antisymm
    (cd_mono_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (cd_mono_of_surjective e.toMonoidHom e.surjective)

lemma isIrreducible_iff_finrank_intertwining_eq_one {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ finrank ℂ (IntertwiningMap ρ ρ) = 1 := by
  constructor
  · intro h
    have : ρ.IsIrreducible := h
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · intro hfin
    have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have : Subsingleton (IntertwiningMap ρ ρ) := ⟨fun a b => by
        ext v; exact Subsingleton.elim _ _⟩
      have h0 : finrank ℂ (IntertwiningMap ρ ρ) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
      intro hEq
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hv_top : v ∈ (⊤ : Subrepresentation ρ) := trivial
      rw [← hEq] at hv_top
      exact hv hv_top
    have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
    have h1_ne : (1 : IntertwiningMap ρ ρ) ≠ 0 := by
      intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have := congrArg (fun f : IntertwiningMap ρ ρ => f v) h0
      exact hv (by simpa using this)
    refine ⟨fun S => ?_⟩
    have hss : IsSemisimpleRepresentation ρ := inferInstance
    obtain ⟨T, hcompl⟩ := hss.exists_isCompl S
    have hcompl_sub : IsCompl S.toSubmodule T.toSubmodule := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff]
        exact congrArg Subrepresentation.toSubmodule hcompl.disjoint.eq_bot
      · rw [codisjoint_iff]
        exact congrArg Subrepresentation.toSubmodule hcompl.codisjoint.eq_top
    let p_lin : V →ₗ[ℂ] V := S.toSubmodule.projection T.toSubmodule hcompl_sub
    have hps_fn : ∀ {s : V}, s ∈ S.toSubmodule → p_lin s = s := fun {s} hs =>
      Submodule.projection_apply_left hcompl_sub ⟨s, hs⟩
    have hpt_fn : ∀ {t : V}, t ∈ T.toSubmodule → p_lin t = 0 := fun {t} ht =>
      Submodule.projection_apply_right hcompl_sub ⟨t, ht⟩
    have hp_comm : ∀ g : G, p_lin ∘ₗ ρ g = ρ g ∘ₗ p_lin := by
      intro g
      ext v
      have hmem : v ∈ S.toSubmodule ⊔ T.toSubmodule := by
        rw [hcompl_sub.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨s, hs, t, ht, rfl⟩ := hmem
      simp [map_add, hps_fn hs, hpt_fn ht, hps_fn (S.apply_mem_toSubmodule g hs),
        hpt_fn (T.apply_mem_toSubmodule g ht)]
    let p : IntertwiningMap ρ ρ := ⟨p_lin, hp_comm⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : IntertwiningMap ρ ρ) h1_ne).mp hfin p
    have hpidem : p * p = p := by
      ext v
      have hmem : v ∈ S.toSubmodule ⊔ T.toSubmodule := by
        rw [hcompl_sub.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨s, hs, t, ht, rfl⟩ := hmem
      change p_lin (p_lin (s + t)) = p_lin (s + t)
      simp [map_add, hps_fn hs, hpt_fn ht]
    have hc2 : c * c = c := by
      have hEq : (c * c) • (1 : IntertwiningMap ρ ρ) = c • (1 : IntertwiningMap ρ ρ) := by
        calc (c * c) • (1 : IntertwiningMap ρ ρ)
            = (c • (1 : IntertwiningMap ρ ρ)) * (c • (1 : IntertwiningMap ρ ρ)) := by
              ext v; simp [mul_smul]
          _ = p * p := by rw [hc]
          _ = p := hpidem
          _ = c • 1 := hc.symm
      have hsub : (c * c - c) • (1 : IntertwiningMap ρ ρ) = 0 := by
        rw [sub_smul, hEq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h1_ne)
    have hcor : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by linear_combination hc2
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hcor with rfl | rfl
    · left
      ext v
      change v ∈ S.toSubmodule ↔ v = 0
      constructor
      · intro hv
        have hpv : p v = v := hps_fn hv
        have hp0 : p v = 0 := by rw [← hc]; simp
        exact hpv.symm.trans hp0
      · intro hv; rw [hv]; exact S.toSubmodule.zero_mem
    · right
      ext v
      change v ∈ S.toSubmodule ↔ True
      simp only [iff_true]
      have hpv : p v = v := by rw [← hc]; simp
      have hmem : p v ∈ S.toSubmodule := Submodule.projection_apply_mem hcompl_sub v
      rwa [hpv] at hmem

lemma exists_irred_subrep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hnt : Nontrivial V) :
    ∃ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible := by
  suffices h : ∀ n : ℕ, ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W), finrank ℂ W = n → Nontrivial W →
      ∃ S : Subrepresentation σ, S.toRepresentation.IsIrreducible by
    exact h (finrank ℂ V) V ρ rfl hnt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ _ σ hdim hWnt
    by_cases hirr : σ.IsIrreducible
    · refine ⟨⊤, ?_⟩
      let e : σ.Equiv (⊤ : Subrepresentation σ).toRepresentation := {
        toLinearEquiv := {
          toFun := fun w => ⟨w, trivial⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun w => w.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        isIntertwining' := fun g => by ext w; rfl
      }
      exact isIrreducible_of_equiv e hirr
    · have hbot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤ := by
        intro hEq
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        have : w ∈ (⊥ : Subrepresentation σ) := hEq.symm ▸ (trivial : w ∈ (⊤ : Subrepresentation σ))
        exact hw this
      have : Nontrivial (Subrepresentation σ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
      have hex : ∃ S : Subrepresentation σ, S ≠ ⊥ ∧ S ≠ ⊤ := by
        by_contra hall
        push Not at hall
        have hord : IsSimpleOrder (Subrepresentation σ) :=
          ⟨fun S => by
            by_cases hS : S = ⊥
            · exact Or.inl hS
            · exact Or.inr (hall S hS)⟩
        exact hirr hord
      obtain ⟨S, hSbot, hStop⟩ := hex
      have hSnt : Nontrivial S.toSubmodule := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        apply hSbot
        ext w
        change w ∈ S.toSubmodule ↔ w = 0
        constructor
        · intro hw
          have : (⟨w, hw⟩ : S.toSubmodule) = 0 := Subsingleton.elim _ _
          exact congrArg Subtype.val this
        · intro hw; rw [hw]; exact S.toSubmodule.zero_mem
      have hSlt : finrank ℂ S.toSubmodule < n := by
        rw [← hdim]
        refine Submodule.finrank_lt ?_
        intro hEq
        apply hStop
        ext w
        change w ∈ S.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ W)
        rw [hEq]
      obtain ⟨T, hTirr⟩ := ih (finrank ℂ S.toSubmodule) hSlt S.toSubmodule S.toRepresentation rfl hSnt
      let T' : Subrepresentation σ := {
        toSubmodule := T.toSubmodule.map S.toSubmodule.subtype
        apply_mem_toSubmodule := fun g v hv => by
          obtain ⟨⟨u, huS⟩, huT, rfl⟩ := hv
          exact ⟨⟨σ g u, S.apply_mem_toSubmodule g huS⟩, T.apply_mem_toSubmodule g huT, rfl⟩
      }
      refine ⟨T', ?_⟩
      let e : T.toRepresentation.Equiv T'.toRepresentation := {
        toLinearEquiv := {
          toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y =>
            let hyS : y.1 ∈ S.toSubmodule := by obtain ⟨u, _, hu⟩ := y.2; exact hu ▸ u.2
            ⟨⟨y.1, hyS⟩, by
              obtain ⟨u, huT, hu⟩ := y.2
              have hEq : (⟨y.1, hyS⟩ : S.toSubmodule) = u := Subtype.ext hu.symm
              exact hEq ▸ huT⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun y => by ext; rfl
        }
        isIntertwining' := fun g => by ext x; rfl
      }
      exact isIrreducible_of_equiv e hTirr

lemma sSup_irred_subreps_eq_top {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    sSup { M : Submodule ℂ V | ∃ S : Subrepresentation ρ,
      S.toRepresentation.IsIrreducible ∧ S.toSubmodule = M } = ⊤ := by
  set M : Submodule ℂ V :=
    sSup { M : Submodule ℂ V | ∃ S : Subrepresentation ρ,
      S.toRepresentation.IsIrreducible ∧ S.toSubmodule = M }
  have hM_inv : ∀ g : G, ∀ v ∈ M, ρ g v ∈ M := by
    intro g v hv
    have hle : M ≤ M.comap (ρ g) := by
      refine sSup_le ?_
      rintro _ ⟨S, hSirr, rfl⟩ w hw
      have hgw : ρ g w ∈ S.toSubmodule := S.apply_mem_toSubmodule g hw
      exact le_sSup (s := { M : Submodule ℂ V | ∃ S : Subrepresentation ρ,
        S.toRepresentation.IsIrreducible ∧ S.toSubmodule = M })
        (a := S.toSubmodule) ⟨S, hSirr, rfl⟩ hgw
    exact hle hv
  let Mrep : Subrepresentation ρ := ⟨M, hM_inv⟩
  have hss : IsSemisimpleRepresentation ρ := inferInstance
  obtain ⟨C, hcompl⟩ := hss.exists_isCompl Mrep
  have hCbot : C = ⊥ := by
    by_contra hCne
    have hCnt : Nontrivial C.toSubmodule := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hCne
      ext v
      change v ∈ C.toSubmodule ↔ v = 0
      constructor
      · intro hv
        exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : C.toSubmodule) 0)
      · intro hv; rw [hv]; exact C.toSubmodule.zero_mem
    obtain ⟨T, hTirr⟩ := exists_irred_subrep C.toRepresentation hCnt
    let T' : Subrepresentation ρ := {
      toSubmodule := T.toSubmodule.map C.toSubmodule.subtype
      apply_mem_toSubmodule := fun g v hv => by
        obtain ⟨⟨u, huC⟩, huT, rfl⟩ := hv
        exact ⟨⟨ρ g u, C.apply_mem_toSubmodule g huC⟩, T.apply_mem_toSubmodule g huT, rfl⟩
    }
    have hT'irr : T'.toRepresentation.IsIrreducible := by
      let e : T.toRepresentation.Equiv T'.toRepresentation := {
        toLinearEquiv := {
          toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y =>
            let hyC : y.1 ∈ C.toSubmodule := by obtain ⟨u, _, hu⟩ := y.2; exact hu ▸ u.2
            ⟨⟨y.1, hyC⟩, by
              obtain ⟨u, huT, hu⟩ := y.2
              have hEq : (⟨y.1, hyC⟩ : C.toSubmodule) = u := Subtype.ext hu.symm
              exact hEq ▸ huT⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun y => by ext; rfl
        }
        isIntertwining' := fun g => by ext x; rfl
      }
      exact isIrreducible_of_equiv e hTirr
    have hT'_le_M : T' ≤ Mrep := le_sSup (a := T'.toSubmodule) ⟨T', hT'irr, rfl⟩
    have hT'_le_C : T' ≤ C := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := hv
      exact u.2
    have hT'_bot : T' = ⊥ := le_bot_iff.mp (hcompl.disjoint hT'_le_M hT'_le_C)
    have hpos := finrank_pos_of_isIrreducible hT'irr
    have h0 : finrank ℂ T'.toSubmodule = 0 := by
      have : T'.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hT'_bot
      rw [this, finrank_bot]
    omega
  have htop : Mrep = ⊤ := by
    have := hcompl.codisjoint.eq_top
    rwa [hCbot, sup_bot_eq] at this
  exact congrArg Subrepresentation.toSubmodule htop

lemma ker_eq_bot_of_forall_irred_trivial {G : Type} [Group G] [Finite G] (x : G)
    (hx : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible → ρ x = 1) : x = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  let ρ := Representation.leftRegular ℂ G
  have hker : LinearMap.ker (ρ x - 1) = ⊤ := by
    rw [eq_top_iff, ← sSup_irred_subreps_eq_top ρ]
    refine sSup_le ?_
    rintro _ ⟨S, hSirr, rfl⟩ v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have hxS := hx S.toSubmodule S.toRepresentation hSirr
    have := congrArg (fun f : S.toSubmodule →ₗ[ℂ] S.toSubmodule => (f ⟨v, hv⟩).1) hxS
    simpa [Subrepresentation.toRepresentation] using this
  have h1 : (ρ x - 1) (MonoidAlgebra.single (1 : G) (1 : ℂ)) = 0 := by
    have : MonoidAlgebra.single (1 : G) (1 : ℂ) ∈ LinearMap.ker (ρ x - 1) := by
      rw [hker]; trivial
    exact this
  have h2 : MonoidAlgebra.single x (1 : ℂ) = MonoidAlgebra.single (1 : G) (1 : ℂ) := by
    have h3 : ρ x (MonoidAlgebra.single (1 : G) (1 : ℂ)) = MonoidAlgebra.single (1 : G) (1 : ℂ) :=
      sub_eq_zero.mp h1
    simpa [ρ, Representation.leftRegular, Representation.ofMulAction_single] using h3
  exact (MonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℂ) ≠ 0)).mp h2

lemma isMulCommutative_of_cd_subset_one {G : Type} [Group G] [Finite G]
    (h : ∀ d ∈ cd G, d = 1) : IsMulCommutative G := by
  refine ⟨⟨fun a b => ?_⟩⟩
  suffices hcomm : a * b * a⁻¹ * b⁻¹ = 1 by
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [hcomm, one_mul]
  refine ker_eq_bot_of_forall_irred_trivial (a * b * a⁻¹ * b⁻¹) ?_
  intro V _ _ _ ρ hirr
  have hdim1 : finrank ℂ V = 1 :=
    h (finrank ℂ V) ⟨V, inferInstance, inferInstance, inferInstance, ρ, hirr, rfl⟩
  have hnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsc : ∀ f : V →ₗ[ℂ] V, ∃ c : ℂ, f = c • 1 := by
    intro f
    have hv₀_span : ∀ v : V, ∃ c : ℂ, c • v₀ = v :=
      (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hdim1
    obtain ⟨c, hc⟩ := hv₀_span (f v₀)
    refine ⟨c, LinearMap.ext fun v => ?_⟩
    obtain ⟨t, rfl⟩ := hv₀_span v
    simp only [map_smul, hc, LinearMap.smul_apply, Module.End.one_apply]
  obtain ⟨ca, hca⟩ := hsc (ρ a)
  obtain ⟨cb, hcb⟩ := hsc (ρ b)
  obtain ⟨cai, hcai⟩ := hsc (ρ a⁻¹)
  obtain ⟨cbi, hcbi⟩ := hsc (ρ b⁻¹)
  have hca_inv : ca * cai = 1 := by
    have h1 : (ca * cai) • (1 : V →ₗ[ℂ] V) = 1 := by
      calc (ca * cai) • (1 : V →ₗ[ℂ] V) = (ca • 1) * (cai • 1) := by
            ext v; simp [smul_smul, mul_comm]
        _ = ρ a * ρ a⁻¹ := by rw [hca, hcai]
        _ = ρ (a * a⁻¹) := (map_mul ρ a a⁻¹).symm
        _ = 1 := by simp
    have h2 := congrArg (fun f : V →ₗ[ℂ] V => f v₀) h1
    simp only [LinearMap.smul_apply, Module.End.one_apply] at h2
    have hsub : (ca * cai - 1) • v₀ = 0 := by rw [sub_smul, one_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  have hcb_inv : cb * cbi = 1 := by
    have h1 : (cb * cbi) • (1 : V →ₗ[ℂ] V) = 1 := by
      calc (cb * cbi) • (1 : V →ₗ[ℂ] V) = (cb • 1) * (cbi • 1) := by
            ext v; simp [smul_smul, mul_comm]
        _ = ρ b * ρ b⁻¹ := by rw [hcb, hcbi]
        _ = ρ (b * b⁻¹) := (map_mul ρ b b⁻¹).symm
        _ = 1 := by simp
    have h2 := congrArg (fun f : V →ₗ[ℂ] V => f v₀) h1
    simp only [LinearMap.smul_apply, Module.End.one_apply] at h2
    have hsub : (cb * cbi - 1) • v₀ = 0 := by rw [sub_smul, one_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  simp only [map_mul, hca, hcb, hcai, hcbi]
  ext v
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul]
  have hprod : ca * (cb * (cai * cbi)) = 1 := by
    calc ca * (cb * (cai * cbi)) = (ca * cai) * (cb * cbi) := by ring
      _ = 1 * 1 := by rw [hca_inv, hcb_inv]
      _ = 1 := one_mul 1
  rw [hprod, one_smul]

lemma exists_linChar_ne_one {A : Type} [CommGroup A] [Finite A] {a : A} (ha : a ≠ 1) :
    ∃ χ : A →* ℂˣ, χ a ≠ 1 := by
  by_contra hall
  push Not at hall
  apply ha
  refine ker_eq_bot_of_forall_irred_trivial a ?_
  intro V _ _ _ ρ hirr
  have : ρ.IsIrreducible := hirr
  have hdim1 : finrank ℂ V = 1 := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  have hnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hspan : ∀ v : V, ∃ c : ℂ, c • v₀ = v := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hdim1
  have hex : ∀ x : A, ∃ c : ℂ, ρ x = c • 1 := fun x => by
    obtain ⟨c, hc⟩ := hspan (ρ x v₀)
    refine ⟨c, LinearMap.ext fun v => ?_⟩
    obtain ⟨t, rfl⟩ := hspan v
    simp only [map_smul, hc, LinearMap.smul_apply, Module.End.one_apply]
  have hne0 : ∀ x : A, Classical.choose (hex x) ≠ 0 := by
    intro x h0
    have hEq := Classical.choose_spec (hex x)
    rw [h0, zero_smul] at hEq
    have h1 : ρ x⁻¹ (ρ x v₀) = v₀ := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hEq, LinearMap.zero_apply, map_zero] at h1
    exact hv₀ h1.symm
  let χ : A →* ℂˣ := {
    toFun := fun x => Units.mk0 (Classical.choose (hex x)) (hne0 x)
    map_one' := by
      ext
      change Classical.choose (hex 1) = 1
      set c1 := Classical.choose (hex 1)
      have h1 : ρ 1 = c1 • 1 := Classical.choose_spec (hex 1)
      have h2 : (1 : V →ₗ[ℂ] V) v₀ = (c1 • (1 : V →ₗ[ℂ] V)) v₀ :=
        congrArg (fun f : V →ₗ[ℂ] V => f v₀) ((map_one ρ).symm.trans h1)
      simp only [Module.End.one_apply, LinearMap.smul_apply] at h2
      have hsub : (c1 - 1) • v₀ = 0 := by
        rw [sub_smul, one_smul, ← h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
    map_mul' := fun x y => by
      ext
      change Classical.choose (hex (x * y)) = Classical.choose (hex x) * Classical.choose (hex y)
      set cx := Classical.choose (hex x)
      set cy := Classical.choose (hex y)
      set cxy := Classical.choose (hex (x * y))
      have hx : ρ x = cx • 1 := Classical.choose_spec (hex x)
      have hy : ρ y = cy • 1 := Classical.choose_spec (hex y)
      have hxy : ρ (x * y) = cxy • 1 := Classical.choose_spec (hex (x * y))
      have hEq : cxy • (1 : V →ₗ[ℂ] V) = (cx • (1 : V →ₗ[ℂ] V)) * (cy • (1 : V →ₗ[ℂ] V)) := by
        rw [← hxy, map_mul, hx, hy]
      have h2 := congrArg (fun f : V →ₗ[ℂ] V => f v₀) hEq
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul] at h2
      have hsub : (cxy - cx * cy) • v₀ = 0 := by
        rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  }
  have hχa := hall χ
  have hca : Classical.choose (hex a) = 1 := congrArg Units.val hχa
  have ha_eq := Classical.choose_spec (hex a)
  rw [hca, one_smul] at ha_eq
  exact ha_eq

lemma mul_mem_cd_prod {G₁ G₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    {d₁ d₂ : ℕ} (h₁ : d₁ ∈ cd G₁) (h₂ : d₂ ∈ cd G₂) : d₁ * d₂ ∈ cd (G₁ × G₂) := by
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  let _ : Fintype G₂ := Fintype.ofFinite G₂
  obtain ⟨V₁, _, _, _, ρ₁, hirr₁, hdim₁⟩ := h₁
  obtain ⟨V₂, _, _, _, ρ₂, hirr₂, hdim₂⟩ := h₂
  let ρ₁' : Representation ℂ (G₁ × G₂) V₁ := ρ₁.comp (MonoidHom.fst G₁ G₂)
  let ρ₂' : Representation ℂ (G₁ × G₂) V₂ := ρ₂.comp (MonoidHom.snd G₁ G₂)
  let ρ : Representation ℂ (G₁ × G₂) (TensorProduct ℂ V₁ V₂) := Representation.tprod ρ₁' ρ₂'
  refine ⟨TensorProduct ℂ V₁ V₂, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_⟩
  · rw [isIrreducible_iff_finrank_intertwining_eq_one]
    have hcard₁_ne : (Nat.card G₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcard₂_ne : (Nat.card G₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcard12_ne : (Nat.card (G₁ × G₂) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    let _ : Invertible (Nat.card G₁ : ℂ) := invertibleOfNonzero hcard₁_ne
    let _ : Invertible (Nat.card G₂ : ℂ) := invertibleOfNonzero hcard₂_ne
    let _ : Invertible (Nat.card (G₁ × G₂) : ℂ) := invertibleOfNonzero hcard12_ne
    have hsum₁ : (Nat.card G₁ : ℂ)⁻¹ * ∑ g : G₁, ρ₁.character g * ρ₁.character g⁻¹ = 1 := by
      have : ρ₁.IsIrreducible := hirr₁
      have ho := Representation.char_orthonormal ρ₁ ρ₁
      rw [if_pos ⟨Representation.Equiv.refl ρ₁⟩] at ho
      simpa using ho
    have hsum₂ : (Nat.card G₂ : ℂ)⁻¹ * ∑ g : G₂, ρ₂.character g * ρ₂.character g⁻¹ = 1 := by
      have : ρ₂.IsIrreducible := hirr₂
      have ho := Representation.char_orthonormal ρ₂ ρ₂
      rw [if_pos ⟨Representation.Equiv.refl ρ₂⟩] at ho
      simpa using ho
    have hchar : ∀ g : G₁ × G₂, ρ.character g = ρ₁.character g.1 * ρ₂.character g.2 := by
      intro g
      dsimp [ρ]
      rw [Representation.char_tensor]
      rfl
    have hfin := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
    have hval : (Nat.card (G₁ × G₂) : ℂ)⁻¹ * ∑ g : G₁ × G₂, ρ.character g * ρ.character g⁻¹ = 1 := by
      simp_rw [hchar, Prod.fst_inv, Prod.snd_inv]
      have hprod : ∑ g : G₁ × G₂, (ρ₁.character g.1 * ρ₂.character g.2) *
          (ρ₁.character g.1⁻¹ * ρ₂.character g.2⁻¹) =
          (∑ g₁ : G₁, ρ₁.character g₁ * ρ₁.character g₁⁻¹) *
          (∑ g₂ : G₂, ρ₂.character g₂ * ρ₂.character g₂⁻¹) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₂ _ => by ring
      rw [hprod, Nat.card_prod, Nat.cast_mul, mul_inv]
      calc (Nat.card G₁ : ℂ)⁻¹ * (Nat.card G₂ : ℂ)⁻¹ *
          ((∑ g₁ : G₁, ρ₁.character g₁ * ρ₁.character g₁⁻¹) *
           (∑ g₂ : G₂, ρ₂.character g₂ * ρ₂.character g₂⁻¹))
          = ((Nat.card G₁ : ℂ)⁻¹ * ∑ g₁ : G₁, ρ₁.character g₁ * ρ₁.character g₁⁻¹) *
            ((Nat.card G₂ : ℂ)⁻¹ * ∑ g₂ : G₂, ρ₂.character g₂ * ρ₂.character g₂⁻¹) := by ring
        _ = 1 * 1 := by rw [hsum₁, hsum₂]
        _ = 1 := one_mul 1
    rw [hval] at hfin
    exact_mod_cast hfin.symm
  · rw [Module.finrank_tensorProduct, hdim₁, hdim₂]

lemma gallagher_irred {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ (G ⧸ N) V₂)
    (h₁ : Representation.IsIrreducible (ρ₁.comp N.subtype : Representation ℂ N V₁))
    (h₂ : ρ₂.IsIrreducible) :
    (Representation.tprod ρ₁ (ρ₂.comp (QuotientGroup.mk' N) : Representation ℂ G V₂)).IsIrreducible := by
  let ρ₂' : Representation ℂ G V₂ := ρ₂.comp (QuotientGroup.mk' N)
  let ρ : Representation ℂ G (TensorProduct ℂ V₁ V₂) := Representation.tprod ρ₁ ρ₂'
  rw [isIrreducible_iff_finrank_intertwining_eq_one]
  have h1_ne : (1 : IntertwiningMap ρ ρ) ≠ 0 := by
    intro h0
    have hnt : Nontrivial (TensorProduct ℂ V₁ V₂) := (Module.finrank_pos_iff (R := ℂ)).mp (by
      rw [Module.finrank_tensorProduct]
      exact Nat.mul_pos (finrank_pos_of_isIrreducible h₁) (finrank_pos_of_isIrreducible h₂))
    obtain ⟨v, hv⟩ := exists_ne (0 : TensorProduct ℂ V₁ V₂)
    have := congrArg (fun f : IntertwiningMap ρ ρ => f v) h0
    exact hv (by simpa using this)
  rw [finrank_eq_one_iff_of_nonzero' (1 : IntertwiningMap ρ ρ) h1_ne]
  intro f
  set d₂ := finrank ℂ V₂
  let b₂ : Basis (Fin d₂) ℂ V₂ := Module.finBasis ℂ V₂
  have hblock : ∀ (i j : Fin d₂), ∃ c : ℂ,
      ((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i)) ∘ₗ f.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ V₁ V₂).flip (b₂ j) = c • LinearMap.id := by
    intro i j
    let h_lin : V₁ →ₗ[ℂ] V₁ :=
      ((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i)) ∘ₗ f.toLinearMap ∘ₗ
        (TensorProduct.mk ℂ V₁ V₂).flip (b₂ j)
    have h_comm : ∀ n : N,
        h_lin ∘ₗ (ρ₁.comp N.subtype : Representation ℂ N V₁) n =
        (ρ₁.comp N.subtype : Representation ℂ N V₁) n ∘ₗ h_lin := by
      intro n
      ext v₁
      have hn₂ : ρ₂' n.1 = 1 := by
        change ρ₂ (QuotientGroup.mk' N n.1) = 1
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n.1).mpr n.2, map_one]
      have hf_n : f.toLinearMap (ρ n.1 (v₁ ⊗ₜ[ℂ] b₂ j)) = ρ n.1 (f.toLinearMap (v₁ ⊗ₜ[ℂ] b₂ j)) :=
        IntertwiningMap.isIntertwining ρ ρ f n.1 (v₁ ⊗ₜ[ℂ] b₂ j)
      have hact : ρ n.1 (v₁ ⊗ₜ[ℂ] b₂ j) = ρ₁ n.1 v₁ ⊗ₜ[ℂ] b₂ j := by
        change TensorProduct.map (ρ₁ n.1) (ρ₂' n.1) (v₁ ⊗ₜ[ℂ] b₂ j) = _
        rw [TensorProduct.map_tmul, hn₂, Module.End.one_apply]
      rw [hact] at hf_n
      have hcomm_proj : ∀ z : TensorProduct ℂ V₁ V₂,
          ((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i)) (ρ n.1 z) =
          ρ₁ n.1 (((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i)) z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          change (TensorProduct.rid ℂ V₁) (LinearMap.lTensor V₁ (b₂.coord i)
            (TensorProduct.map (ρ₁ n.1) (ρ₂' n.1) (x ⊗ₜ[ℂ] y))) =
            ρ₁ n.1 ((TensorProduct.rid ℂ V₁) (LinearMap.lTensor V₁ (b₂.coord i) (x ⊗ₜ[ℂ] y)))
          rw [TensorProduct.map_tmul, hn₂, Module.End.one_apply, LinearMap.lTensor_tmul,
            LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      change ((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i))
        (f.toLinearMap (ρ₁ n.1 v₁ ⊗ₜ[ℂ] b₂ j)) =
        ρ₁ n.1 (((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i))
          (f.toLinearMap (v₁ ⊗ₜ[ℂ] b₂ j)))
      rw [hf_n, hcomm_proj]
    let ρ₁N : Representation ℂ N V₁ := ρ₁.comp N.subtype
    let h_int : IntertwiningMap ρ₁N ρ₁N := ⟨h_lin, h_comm⟩
    have : ρ₁N.IsIrreducible := h₁
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := ρ₁N)).2 h_int
    refine ⟨c, ?_⟩
    have := congrArg IntertwiningMap.toLinearMap hc
    have h1 : (1 : IntertwiningMap ρ₁N ρ₁N).toLinearMap = LinearMap.id := rfl
    simpa [h_int, Algebra.algebraMap_eq_smul_one, h1] using this.symm
  let M : Matrix (Fin d₂) (Fin d₂) ℂ := fun i j => Classical.choose (hblock i j)
  let g_lin : V₂ →ₗ[ℂ] V₂ := (LinearMap.toMatrix b₂ b₂).symm M
  have hf_eq : f.toLinearMap = TensorProduct.map LinearMap.id g_lin := by
    apply TensorProduct.ext'
    intro v₁ v₂
    have hv₂ : v₂ = ∑ j : Fin d₂, b₂.coord j v₂ • b₂ j := (b₂.sum_repr v₂).symm
    rw [hv₂, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    have hdecomp : ∀ z : TensorProduct ℂ V₁ V₂,
        z = ∑ i : Fin d₂, (((TensorProduct.rid ℂ V₁).toLinearMap ∘ₗ LinearMap.lTensor V₁ (b₂.coord i)) z) ⊗ₜ[ℂ] b₂ i := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have hy : y = ∑ i : Fin d₂, b₂.coord i y • b₂ i := (b₂.sum_repr y).symm
        conv_lhs => rw [hy, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
      | add x y hx hy =>
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [map_add, TensorProduct.add_tmul]
    conv_lhs => rw [hdecomp (f.toLinearMap (v₁ ⊗ₜ[ℂ] b₂ j))]
    have hgj : g_lin (b₂ j) = ∑ i : Fin d₂, M i j • b₂ i := by
      have hM : LinearMap.toMatrix b₂ b₂ g_lin = M := (LinearMap.toMatrix b₂ b₂).apply_symm_apply M
      conv_lhs => rw [← b₂.sum_repr (g_lin (b₂ j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hij : b₂.coord i (g_lin (b₂ j)) = M i j := by
        simpa [LinearMap.toMatrix_apply, hM] using congrFun (congrFun hM i) j
      rw [← hij]; rfl
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hgj, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbij := congrArg (fun φ : V₁ →ₗ[ℂ] V₁ => φ v₁) (Classical.choose_spec (hblock i j))
    dsimp [M]
    simpa [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] using congrArg (· ⊗ₜ[ℂ] b₂ i) hbij
  have hg_comm : ∀ q : G ⧸ N, g_lin ∘ₗ ρ₂ q = ρ₂ q ∘ₗ g_lin := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    ext v₂
    have hnt₁ : Nontrivial V₁ := (Module.finrank_pos_iff (R := ℂ)).mp (finrank_pos_of_isIrreducible h₁)
    obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁)
    have hfx : f.toLinearMap (ρ x (v₁ ⊗ₜ[ℂ] v₂)) = ρ x (f.toLinearMap (v₁ ⊗ₜ[ℂ] v₂)) :=
      IntertwiningMap.isIntertwining ρ ρ f x (v₁ ⊗ₜ[ℂ] v₂)
    rw [hf_eq] at hfx
    change TensorProduct.map LinearMap.id g_lin (TensorProduct.map (ρ₁ x) (ρ₂' x) (v₁ ⊗ₜ[ℂ] v₂)) =
      TensorProduct.map (ρ₁ x) (ρ₂' x) (TensorProduct.map LinearMap.id g_lin (v₁ ⊗ₜ[ℂ] v₂)) at hfx
    simp only [TensorProduct.map_tmul, LinearMap.id_apply] at hfx
    have hrv₁ : ρ₁ x v₁ ≠ 0 := by
      intro h0
      have hinv : ρ₁ x⁻¹ (ρ₁ x v₁) = v₁ := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [h0, map_zero] at hinv
      exact hv₁ hinv.symm
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ V₁, ψ (ρ₁ x v₁) = 1 := by
      let b₁ := Module.finBasis ℂ V₁
      have hne : ∃ i, b₁.coord i (ρ₁ x v₁) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hrv₁
        rw [← b₁.sum_repr (ρ₁ x v₁)]
        exact Finset.sum_eq_zero fun i _ => by
          have h0 : b₁.repr (ρ₁ x v₁) i = 0 := hall i
          rw [h0, zero_smul]
      obtain ⟨i, hi⟩ := hne
      have hi' : b₁.repr (ρ₁ x v₁) i ≠ 0 := hi
      exact ⟨(b₁.repr (ρ₁ x v₁) i)⁻¹ • b₁.coord i, by
        change (b₁.repr (ρ₁ x v₁) i)⁻¹ * b₁.repr (ρ₁ x v₁) i = 1
        exact inv_mul_cancel₀ hi'⟩
    have happ := congrArg (fun z : TensorProduct ℂ V₁ V₂ =>
      (TensorProduct.lid ℂ V₂) (LinearMap.rTensor V₂ ψ z)) hfx
    simpa [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ, ρ₂'] using happ
  let g_int : IntertwiningMap ρ₂ ρ₂ := ⟨g_lin, hg_comm⟩
  have : ρ₂.IsIrreducible := h₂
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ₂)).2 g_int
  refine ⟨c, ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  have hgc : g_lin = c • LinearMap.id := by
    have := congrArg IntertwiningMap.toLinearMap hc
    have h1 : (1 : IntertwiningMap ρ₂ ρ₂).toLinearMap = LinearMap.id := rfl
    simpa [g_int, Algebra.algebraMap_eq_smul_one, h1] using this.symm
  change (c • (1 : IntertwiningMap ρ ρ)).toLinearMap z = f.toLinearMap z
  rw [hf_eq, hgc]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp [TensorProduct.map_tmul, TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Part1A

end ModPart1A

section ModPart1B

open Module Representation Part1A

namespace Part1B

section SchurAndSup

lemma schur_eq_zero_of_not_equiv {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (hne : ¬ Nonempty (ρ.Equiv σ)) (f : IntertwiningMap ρ σ) : f = 0 := by
  by_contra hf
  let K : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker f.toLinearMap
    apply_mem_toSubmodule := fun g v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      have hcomm : f.toLinearMap (ρ g v) = σ g (f.toLinearMap v) :=
        IntertwiningMap.isIntertwining ρ σ f g v
      rw [hcomm, hv, map_zero]
  }
  have hKne : K ≠ ⊤ := by
    intro htop
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ K.toSubmodule := by
      have : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
      rwa [← htop] at this
    exact hv
  have hKbot : K = ⊥ := (hρ.eq_bot_or_eq_top K).resolve_right hKne
  have hinj : Function.Injective f.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    exact congrArg Subrepresentation.toSubmodule hKbot
  let R : Subrepresentation σ := {
    toSubmodule := LinearMap.range f.toLinearMap
    apply_mem_toSubmodule := fun g w hw => by
      obtain ⟨v, rfl⟩ := hw
      refine ⟨ρ g v, ?_⟩
      exact IntertwiningMap.isIntertwining ρ σ f g v
  }
  have hRne : R ≠ ⊥ := by
    intro hbot
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : f.toLinearMap v ∈ R.toSubmodule := ⟨v, rfl⟩
    have hmem : f.toLinearMap v ∈ (⊥ : Subrepresentation σ).toSubmodule := by
      rwa [hbot] at hv
    exact hmem
  have hRtop : R = ⊤ := (hσ.eq_bot_or_eq_top R).resolve_left hRne
  have hsurj : Function.Surjective f.toLinearMap := by
    rw [← LinearMap.range_eq_top]
    exact congrArg Subrepresentation.toSubmodule hRtop
  let e : ρ.Equiv σ := {
    toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap ⟨hinj, hsurj⟩
    isIntertwining' := f.isIntertwining'
  }
  exact hne ⟨e⟩

lemma exists_equiv_of_intertwining_ne_zero {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    {f : IntertwiningMap ρ σ} (hf : f ≠ 0) : Nonempty (ρ.Equiv σ) := by
  by_contra hne
  exact hf (schur_eq_zero_of_not_equiv hρ hσ hne f)

lemma intertwining_eq_zero_of_disjoint_irred {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hdisj : ∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible →
      ∀ T : Subrepresentation σ, T.toRepresentation.IsIrreducible →
        ¬ Nonempty (S.toRepresentation.Equiv T.toRepresentation))
    (f : IntertwiningMap ρ σ) : f = 0 := by
  have hker : LinearMap.ker f.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← sSup_irred_subreps_eq_top ρ]
    refine sSup_le ?_
    rintro _ ⟨S, hSirr, rfl⟩
    let fS : IntertwiningMap S.toRepresentation σ := {
      toLinearMap := f.toLinearMap.comp S.toSubmodule.subtype
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro x
        exact IntertwiningMap.isIntertwining ρ σ f g x.1
    }
    have hfS0 : fS = 0 := by
      by_contra hfS
      let K : Subrepresentation S.toRepresentation := {
        toSubmodule := LinearMap.ker fS.toLinearMap
        apply_mem_toSubmodule := fun g x hx => by
          rw [LinearMap.mem_ker] at hx ⊢
          have hcomm : fS.toLinearMap (S.toRepresentation g x) = σ g (fS.toLinearMap x) :=
            IntertwiningMap.isIntertwining S.toRepresentation σ fS g x
          rw [hcomm, hx, map_zero]
      }
      have hKne : K ≠ ⊤ := by
        intro htop
        apply hfS
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        have hx : x ∈ K.toSubmodule := by
          have : x ∈ (⊤ : Subrepresentation S.toRepresentation).toSubmodule := trivial
          rwa [← htop] at this
        exact hx
      have hKbot : K = ⊥ := (hSirr.eq_bot_or_eq_top K).resolve_right hKne
      have hinj : Function.Injective fS.toLinearMap := by
        rw [← LinearMap.ker_eq_bot]
        exact congrArg Subrepresentation.toSubmodule hKbot
      let T : Subrepresentation σ := {
        toSubmodule := LinearMap.range fS.toLinearMap
        apply_mem_toSubmodule := fun g w hw => by
          obtain ⟨x, rfl⟩ := hw
          exact ⟨S.toRepresentation g x, IntertwiningMap.isIntertwining S.toRepresentation σ fS g x⟩
      }
      let fST : S.toSubmodule →ₗ[ℂ] T.toSubmodule := LinearMap.rangeRestrict fS.toLinearMap
      have hbij : Function.Bijective fST := by
        refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨w, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
      let e : S.toRepresentation.Equiv T.toRepresentation := {
        toLinearEquiv := LinearEquiv.ofBijective fST hbij
        isIntertwining' := fun g => by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          exact IntertwiningMap.isIntertwining S.toRepresentation σ fS g x
      }
      have hTirr : T.toRepresentation.IsIrreducible := isIrreducible_of_equiv e hSirr
      exact hdisj S hSirr T hTirr ⟨e⟩
    intro v hv
    rw [LinearMap.mem_ker]
    have := congrArg (fun φ : IntertwiningMap S.toRepresentation σ => φ ⟨v, hv⟩) hfS0
    exact this
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ LinearMap.ker f.toLinearMap := by rw [hker]; trivial
  exact hv

lemma exists_equiv_of_le_sSup_irred {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V}
    (S₀ : Subrepresentation ρ) (hS₀ : S₀.toRepresentation.IsIrreducible)
    (ℱ : Set (Subrepresentation ρ))
    (hℱ : ∀ S ∈ ℱ, S.toRepresentation.IsIrreducible)
    (hle : S₀.toSubmodule ≤ sSup (Subrepresentation.toSubmodule '' ℱ)) :
    ∃ S ∈ ℱ, Nonempty (S.toRepresentation.Equiv S₀.toRepresentation) := by
  by_contra hnone
  push Not at hnone
  have hss : IsSemisimpleRepresentation ρ := inferInstance
  obtain ⟨C, hcompl⟩ := hss.exists_isCompl S₀
  have hcompl_sub : IsCompl S₀.toSubmodule C.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.disjoint.eq_bot
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.codisjoint.eq_top
  let π_lin : V →ₗ[ℂ] S₀.toSubmodule := S₀.toSubmodule.projectionOnto C.toSubmodule hcompl_sub
  have hπ_comm : ∀ g : G, π_lin ∘ₗ ρ g = S₀.toRepresentation g ∘ₗ π_lin := by
    intro g
    apply LinearMap.ext
    intro v
    have hmem : v ∈ S₀.toSubmodule ⊔ C.toSubmodule := by
      rw [hcompl_sub.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hmem
    obtain ⟨s, hs, c, hc, rfl⟩ := hmem
    simp only [LinearMap.comp_apply, map_add]
    have hps : π_lin s = ⟨s, hs⟩ := Submodule.projectionOnto_apply_left hcompl_sub ⟨s, hs⟩
    have hpc : π_lin c = 0 := Submodule.projectionOnto_apply_right hcompl_sub ⟨c, hc⟩
    have hpgs : π_lin (ρ g s) = ⟨ρ g s, S₀.apply_mem_toSubmodule g hs⟩ :=
      Submodule.projectionOnto_apply_left hcompl_sub ⟨ρ g s, S₀.apply_mem_toSubmodule g hs⟩
    have hpgc : π_lin (ρ g c) = 0 :=
      Submodule.projectionOnto_apply_right hcompl_sub ⟨ρ g c, C.apply_mem_toSubmodule g hc⟩
    rw [hps, hpc, hpgs, hpgc, add_zero, map_zero, add_zero]
    rfl
  let π : IntertwiningMap ρ S₀.toRepresentation := ⟨π_lin, hπ_comm⟩
  have hsup_ker : sSup (Subrepresentation.toSubmodule '' ℱ) ≤ LinearMap.ker π_lin := by
    refine sSup_le ?_
    rintro _ ⟨S, hSℱ, rfl⟩
    let πS : IntertwiningMap S.toRepresentation S₀.toRepresentation := {
      toLinearMap := π_lin.comp S.toSubmodule.subtype
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro x
        exact IntertwiningMap.isIntertwining ρ S₀.toRepresentation π g x.1
    }
    have hπS0 : πS = 0 :=
      schur_eq_zero_of_not_equiv (hℱ S hSℱ) hS₀ (not_nonempty_iff.mpr (hnone S hSℱ)) πS
    intro v hv
    rw [LinearMap.mem_ker]
    exact congrArg (fun φ : IntertwiningMap S.toRepresentation S₀.toRepresentation => φ ⟨v, hv⟩) hπS0
  have hnt : Nontrivial S₀.toSubmodule :=
    (Module.finrank_pos_iff (R := ℂ)).mp (finrank_pos_of_isIrreducible hS₀)
  obtain ⟨x, hx⟩ := exists_ne (0 : S₀.toSubmodule)
  have hx_ker : x.1 ∈ LinearMap.ker π_lin := hsup_ker (hle x.2)
  rw [LinearMap.mem_ker] at hx_ker
  have hx_eq : π_lin x.1 = x := Submodule.projectionOnto_apply_left hcompl_sub x
  exact hx (hx_eq.symm.trans hx_ker)

end SchurAndSup

section ConjugationAndInertia

def conjNormalHom {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) : N →* N where
  toFun n := ⟨g⁻¹ * n.1 * g, by simpa using hN.conj_mem n.1 n.2 g⁻¹⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

@[simp]
lemma conjNormalHom_apply_val {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (conjNormalHom N g n).1 = g⁻¹ * n.1 * g := rfl

lemma conjNormalHom_one {G : Type} [Group G] (N : Subgroup G) [N.Normal] :
    conjNormalHom N 1 = MonoidHom.id N := by
  ext n; simp

lemma conjNormalHom_mul {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g₁ g₂ : G) :
    conjNormalHom N (g₁ * g₂) = (conjNormalHom N g₂).comp (conjNormalHom N g₁) := by
  ext n; simp [mul_assoc]

lemma conjNormalHom_surjective {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g : G) :
    Function.Surjective (conjNormalHom N g) := by
  intro n
  refine ⟨conjNormalHom N g⁻¹ n, Subtype.ext ?_⟩
  simp [mul_assoc]

def conjRep {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) (g : G) : Representation ℂ N W :=
  θ.comp (conjNormalHom N g)

lemma conjRep_isIrreducible {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] {θ : Representation ℂ N W} (hθ : θ.IsIrreducible) (g : G) :
    (conjRep N θ g).IsIrreducible := by
  let iso : Subrepresentation (conjRep N θ g) ≃o Subrepresentation θ := {
    toFun := fun S => {
      toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun n w hw => by
        obtain ⟨m, rfl⟩ := conjNormalHom_surjective N g n
        exact S.apply_mem_toSubmodule m hw
    }
    invFun := fun S => {
      toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun n w hw => S.apply_mem_toSubmodule (conjNormalHom N g n) hw
    }
    left_inv := fun S => by ext w; rfl
    right_inv := fun S => by ext w; rfl
    map_rel_iff' := fun {S T} => Iff.rfl
  }
  exact iso.isSimpleOrder_iff.mpr hθ

def conjRepEquiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (N : Subgroup G) [N.Normal]
    {θ₁ : Representation ℂ N V} {θ₂ : Representation ℂ N W}
    (e : θ₁.Equiv θ₂) (g : G) : (conjRep N θ₁ g).Equiv (conjRep N θ₂ g) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' n := e.isIntertwining' (conjNormalHom N g n)

lemma conjRep_one {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) :
    conjRep N θ 1 = θ := by
  ext n w
  change θ (conjNormalHom N 1 n) w = θ n w
  rw [conjNormalHom_one]; rfl

lemma conjRep_mul {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) (g₁ g₂ : G) :
    conjRep N θ (g₁ * g₂) = conjRep N (conjRep N θ g₂) g₁ := by
  ext n w
  change θ (conjNormalHom N (g₁ * g₂) n) w = θ (conjNormalHom N g₂ (conjNormalHom N g₁ n)) w
  rw [conjNormalHom_mul]; rfl

def inertiaSubgroup {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) : Subgroup G where
  carrier := { g : G | Nonempty (θ.Equiv (conjRep N θ g)) }
  one_mem' := by
    change Nonempty (θ.Equiv (conjRep N θ 1))
    rw [conjRep_one]
    exact ⟨Representation.Equiv.refl θ⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    obtain ⟨e₁⟩ := h₁
    obtain ⟨e₂⟩ := h₂
    have e₂' : (conjRep N θ g₁).Equiv (conjRep N (conjRep N θ g₂) g₁) :=
      conjRepEquiv N e₂ g₁
    rw [← conjRep_mul] at e₂'
    exact ⟨e₁.trans e₂'⟩
  inv_mem' {g} h := by
    obtain ⟨e⟩ := h
    have e' : (conjRep N (conjRep N θ g) g⁻¹).Equiv (conjRep N θ g⁻¹) :=
      conjRepEquiv N e.symm g⁻¹
    rw [← conjRep_mul, inv_mul_cancel, conjRep_one] at e'
    exact ⟨e'⟩

lemma le_inertiaSubgroup {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) :
    N ≤ inertiaSubgroup N θ := by
  intro n hn
  let x : N := ⟨n, hn⟩
  let e : θ.Equiv (conjRep N θ n) := {
    toLinearEquiv := {
      toFun := fun w => θ x⁻¹ w
      map_add' := fun a b => map_add (θ x⁻¹) a b
      map_smul' := fun c a => map_smul (θ x⁻¹) c a
      invFun := fun w => θ x w
      left_inv := fun w => by
        dsimp only
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      right_inv := fun w => by
        dsimp only
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    }
    isIntertwining' := fun m => by
      apply LinearMap.ext
      intro w
      change θ x⁻¹ (θ m w) = θ (conjNormalHom N n m) (θ x⁻¹ w)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      refine congrArg (fun k => θ k w) (Subtype.ext ?_)
      simp [x, mul_assoc]
  }
  exact ⟨e⟩

lemma equiv_conjRep_iff {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) (g₁ g₂ : G) :
    Nonempty ((conjRep N θ g₁).Equiv (conjRep N θ g₂)) ↔ g₁⁻¹ * g₂ ∈ inertiaSubgroup N θ := by
  constructor
  · rintro ⟨e⟩
    have e' := conjRepEquiv N e g₁⁻¹
    rw [← conjRep_mul, ← conjRep_mul, inv_mul_cancel, conjRep_one] at e'
    exact ⟨e'⟩
  · rintro ⟨e⟩
    have e' := conjRepEquiv N e g₁
    rw [← conjRep_mul, mul_inv_cancel_left] at e'
    exact ⟨e'⟩

def repOfLinChar {H : Type} [Group H] (χ : H →* ℂˣ) : Representation ℂ H ℂ where
  toFun h := (χ h : ℂ) • LinearMap.id
  map_one' := by apply LinearMap.ext; intro z; simp
  map_mul' a b := by
    apply LinearMap.ext
    intro z
    simp [Module.End.mul_apply, smul_smul, mul_comm]

lemma repOfLinChar_isIrreducible {H : Type} [Group H] (χ : H →* ℂˣ) :
    (repOfLinChar χ).IsIrreducible := by
  have hbot_ne_top : (⊥ : Subrepresentation (repOfLinChar χ)) ≠ ⊤ := by
    intro hEq
    have h1 : (1 : ℂ) ∈ (⊥ : Subrepresentation (repOfLinChar χ)).toSubmodule :=
      hEq.symm ▸ (trivial : (1 : ℂ) ∈ (⊤ : Subrepresentation (repOfLinChar χ)).toSubmodule)
    exact one_ne_zero h1
  have : Nontrivial (Subrepresentation (repOfLinChar χ)) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases h0 : S.toSubmodule = ⊥
  · left; ext z; change z ∈ S.toSubmodule ↔ z ∈ (⊥ : Submodule ℂ ℂ); rw [h0]
  · right
    have hne : ∃ z ∈ S.toSubmodule, z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h0
      ext z
      exact ⟨fun hz => hall z hz, fun hz => hz.symm ▸ S.toSubmodule.zero_mem⟩
    obtain ⟨z, hz, hz0⟩ := hne
    ext w
    change w ∈ S.toSubmodule ↔ True
    simp only [iff_true]
    have hw : (w * z⁻¹) • z ∈ S.toSubmodule := S.toSubmodule.smul_mem _ hz
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0] using hw

lemma exists_linChar_of_irred_isMulCommutative {H W : Type} [Group H] [Finite H]
    [IsMulCommutative H] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {θ : Representation ℂ H W} (hθ : θ.IsIrreducible) :
    ∃ χ : H →* ℂˣ, Nonempty ((repOfLinChar χ).Equiv θ) := by
  have : θ.IsIrreducible := hθ
  have hdim1 : finrank ℂ W = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative θ
  have hnt : Nontrivial W := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hspan : ∀ w : W, ∃ c : ℂ, c • w₀ = w := (finrank_eq_one_iff_of_nonzero' w₀ hw₀).mp hdim1
  have hex : ∀ x : H, ∃ c : ℂ, θ x = c • 1 := fun x => by
    obtain ⟨c, hc⟩ := hspan (θ x w₀)
    refine ⟨c, LinearMap.ext fun w => ?_⟩
    obtain ⟨t, rfl⟩ := hspan w
    simp only [map_smul, hc, LinearMap.smul_apply, Module.End.one_apply]
  have hne0 : ∀ x : H, Classical.choose (hex x) ≠ 0 := by
    intro x h0
    have hEq := Classical.choose_spec (hex x)
    rw [h0, zero_smul] at hEq
    have h1 : θ x⁻¹ (θ x w₀) = w₀ := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hEq, LinearMap.zero_apply, map_zero] at h1
    exact hw₀ h1.symm
  let χ : H →* ℂˣ := {
    toFun := fun x => Units.mk0 (Classical.choose (hex x)) (hne0 x)
    map_one' := by
      ext
      change Classical.choose (hex 1) = 1
      set c1 := Classical.choose (hex 1)
      have h1 : θ 1 = c1 • 1 := Classical.choose_spec (hex 1)
      have h2 : (1 : W →ₗ[ℂ] W) w₀ = (c1 • (1 : W →ₗ[ℂ] W)) w₀ :=
        congrArg (fun f : W →ₗ[ℂ] W => f w₀) ((map_one θ).symm.trans h1)
      simp only [Module.End.one_apply, LinearMap.smul_apply] at h2
      have hsub : (c1 - 1) • w₀ = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀)
    map_mul' := fun x y => by
      ext
      change Classical.choose (hex (x * y)) = Classical.choose (hex x) * Classical.choose (hex y)
      set cx := Classical.choose (hex x)
      set cy := Classical.choose (hex y)
      set cxy := Classical.choose (hex (x * y))
      have hx : θ x = cx • 1 := Classical.choose_spec (hex x)
      have hy : θ y = cy • 1 := Classical.choose_spec (hex y)
      have hxy : θ (x * y) = cxy • 1 := Classical.choose_spec (hex (x * y))
      have hEq : cxy • (1 : W →ₗ[ℂ] W) = (cx • (1 : W →ₗ[ℂ] W)) * (cy • (1 : W →ₗ[ℂ] W)) := by
        rw [← hxy, map_mul, hx, hy]
      have h2 := congrArg (fun f : W →ₗ[ℂ] W => f w₀) hEq
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, smul_smul] at h2
      have hsub : (cxy - cx * cy) • w₀ = 0 := by rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀)
  }
  let e_lin : ℂ ≃ₗ[ℂ] W := LinearEquiv.ofBijective
    { toFun := fun c => c • w₀
      map_add' := fun a b => add_smul a b w₀
      map_smul' := fun a b => by simp [mul_smul] }
    ⟨fun a b hab => by
        change a • w₀ = b • w₀ at hab
        have hsub : (a - b) • w₀ = 0 := by rw [sub_smul, hab, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀),
     fun w => hspan w⟩
  let e : (repOfLinChar χ).Equiv θ := {
    toLinearEquiv := e_lin
    isIntertwining' := fun x => by
      apply LinearMap.ext
      intro c
      change ((χ x : ℂ) * c) • w₀ = θ x (c • w₀)
      have hx : θ x = (χ x : ℂ) • 1 := Classical.choose_spec (hex x)
      rw [hx, LinearMap.smul_apply, Module.End.one_apply, smul_smul]
  }
  exact ⟨χ, ⟨e⟩⟩

lemma mem_inertiaSubgroup_repOfLinChar {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (χ : N →* ℂˣ) (g : G) :
    g ∈ inertiaSubgroup N (repOfLinChar χ) ↔ ∀ n : N, χ (conjNormalHom N g n) = χ n := by
  constructor
  · rintro ⟨e⟩ n
    have hcomm := IntertwiningMap.isIntertwining (repOfLinChar χ)
      (conjRep N (repOfLinChar χ) g) e.toIntertwiningMap n (1 : ℂ)
    change e.toLinearEquiv ((χ n : ℂ) • (1 : ℂ)) =
      (χ (conjNormalHom N g n) : ℂ) • e.toLinearEquiv (1 : ℂ) at hcomm
    rw [map_smul] at hcomm
    have he1 : e.toLinearEquiv (1 : ℂ) ≠ 0 := by
      intro h0
      exact one_ne_zero (e.toLinearEquiv.injective (h0.trans (map_zero e.toLinearEquiv).symm))
    simp only [smul_eq_mul] at hcomm
    apply Units.ext
    exact (mul_right_cancel₀ he1 hcomm).symm
  · intro hall
    have hEq : conjRep N (repOfLinChar χ) g = repOfLinChar χ := by
      apply MonoidHom.ext; intro n; apply LinearMap.ext; intro z
      change (χ (conjNormalHom N g n) : ℂ) • z = (χ n : ℂ) • z
      rw [hall n]
    change Nonempty ((repOfLinChar χ).Equiv (conjRep N (repOfLinChar χ) g))
    rw [hEq]
    exact ⟨Representation.Equiv.refl _⟩

end ConjugationAndInertia

section CliffordOne

def isoComp {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) (θ : Representation ℂ N W) : Submodule ℂ V :=
  sSup { M : Submodule ℂ V | ∃ S : Subrepresentation (ρ.comp N.subtype),
    Nonempty (θ.Equiv S.toRepresentation) ∧ S.toSubmodule = M }

lemma isoComp_eq_of_equiv {G V W₁ W₂ : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (ρ : Representation ℂ G V) (N : Subgroup G)
    {θ₁ : Representation ℂ N W₁} {θ₂ : Representation ℂ N W₂}
    (e : θ₁.Equiv θ₂) : isoComp ρ N θ₁ = isoComp ρ N θ₂ := by
  unfold isoComp
  congr 1
  ext M
  constructor
  · rintro ⟨S, ⟨eS⟩, rfl⟩; exact ⟨S, ⟨e.symm.trans eS⟩, rfl⟩
  · rintro ⟨S, ⟨eS⟩, rfl⟩; exact ⟨S, ⟨e.trans eS⟩, rfl⟩

lemma isoComp_map_eq {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    (θ : Representation ℂ N W) (g : G) :
    (isoComp ρ N θ).map (ρ g) = isoComp ρ N (conjRep N θ g) := by
  have hle : ∀ (W' : Type) [AddCommGroup W'] [Module ℂ W'] (θ' : Representation ℂ N W') (x : G),
      (isoComp ρ N θ').map (ρ x) ≤ isoComp ρ N (conjRep N θ' x) := by
    intro W' _ _ θ' x
    rw [Submodule.map_le_iff_le_comap]
    refine sSup_le ?_
    rintro _ ⟨S, ⟨e⟩, rfl⟩ v hv
    let Sx : Subrepresentation (ρ.comp N.subtype) := {
      toSubmodule := S.toSubmodule.map (ρ x)
      apply_mem_toSubmodule := fun n w hw => by
        obtain ⟨u, hu, rfl⟩ := hw
        refine ⟨ρ (conjNormalHom N x n).1 u, S.apply_mem_toSubmodule (conjNormalHom N x n) hu, ?_⟩
        change ρ x (ρ (conjNormalHom N x n).1 u) = ρ n.1 (ρ x u)
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        refine congrArg (fun k => ρ k u) ?_
        simp [mul_assoc]
    }
    have hbij : Function.Bijective (fun w : W' => (⟨ρ x (e.toLinearEquiv w).1,
        ⟨(e.toLinearEquiv w).1, (e.toLinearEquiv w).2, rfl⟩⟩ : Sx.toSubmodule)) := by
      refine ⟨fun a b hab => ?_, fun ⟨_, u, hu, rfl⟩ => ?_⟩
      · have h1 : ρ x (e.toLinearEquiv a).1 = ρ x (e.toLinearEquiv b).1 := congrArg Subtype.val hab
        have h2 : (e.toLinearEquiv a).1 = (e.toLinearEquiv b).1 := by
          have := congrArg (ρ x⁻¹) h1
          simpa [← Module.End.mul_apply, ← map_mul] using this
        exact e.toLinearEquiv.injective (Subtype.ext h2)
      · refine ⟨e.toLinearEquiv.symm ⟨u, hu⟩, Subtype.ext ?_⟩
        exact congrArg (ρ x) (congrArg Subtype.val (e.toLinearEquiv.apply_symm_apply ⟨u, hu⟩))
    let ex_lin : W' ≃ₗ[ℂ] Sx.toSubmodule := LinearEquiv.ofBijective
      { toFun := fun w => ⟨ρ x (e.toLinearEquiv w).1, ⟨(e.toLinearEquiv w).1, (e.toLinearEquiv w).2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (by simp [map_add])
        map_smul' := fun c a => Subtype.ext (by simp [map_smul]) } hbij
    let ex : (conjRep N θ' x).Equiv Sx.toRepresentation := {
      toLinearEquiv := ex_lin
      isIntertwining' := fun n => by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        change ρ x (e.toLinearEquiv (θ' (conjNormalHom N x n) w)).1 =
          ρ n.1 (ρ x (e.toLinearEquiv w).1)
        have hcomm := congrArg Subtype.val
          (IntertwiningMap.isIntertwining θ' S.toRepresentation e.toIntertwiningMap
            (conjNormalHom N x n) w)
        change (e.toLinearEquiv (θ' (conjNormalHom N x n) w)).1 =
          ρ (conjNormalHom N x n).1 (e.toLinearEquiv w).1 at hcomm
        rw [hcomm, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        congr 1
        simp [mul_assoc]
    }
    change ρ x v ∈ isoComp ρ N (conjRep N θ' x)
    exact le_sSup (s := { M : Submodule ℂ V | ∃ S : Subrepresentation (ρ.comp N.subtype),
      Nonempty ((conjRep N θ' x).Equiv S.toRepresentation) ∧ S.toSubmodule = M })
      (a := Sx.toSubmodule) ⟨Sx, ⟨ex⟩, rfl⟩ ⟨v, hv, rfl⟩
  refine le_antisymm (hle W θ g) ?_
  have h2 := hle W (conjRep N θ g) g⁻¹
  rw [← conjRep_mul, inv_mul_cancel, conjRep_one] at h2
  intro v hv
  have hv' : ρ g⁻¹ v ∈ isoComp ρ N θ := h2 ⟨v, hv, rfl⟩
  refine ⟨ρ g⁻¹ v, hv', ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

lemma isoComp_invariant_inertia {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    (θ : Representation ℂ N W) {t : G} (ht : t ∈ inertiaSubgroup N θ) :
    (isoComp ρ N θ).map (ρ t) = isoComp ρ N θ := by
  rw [isoComp_map_eq]
  obtain ⟨e⟩ := ht
  exact (isoComp_eq_of_equiv ρ N e).symm

def isoCompSubrep {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    (θ : Representation ℂ N W) : Subrepresentation (ρ.comp (inertiaSubgroup N θ).subtype) where
  toSubmodule := isoComp ρ N θ
  apply_mem_toSubmodule t v hv := by
    rw [← isoComp_invariant_inertia ρ N θ t.2]
    exact ⟨v, hv, rfl⟩

lemma isoComp_mem_N {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    (θ : Representation ℂ N W) (n : N) {v : V} (hv : v ∈ isoComp ρ N θ) :
    ρ n.1 v ∈ isoComp ρ N θ :=
  (isoCompSubrep ρ N θ).apply_mem_toSubmodule ⟨n.1, le_inertiaSubgroup N θ n.2⟩ hv

lemma equiv_of_le_isoComp {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G)
    {θ : Representation ℂ N W} (hθ : θ.IsIrreducible)
    (S₀ : Subrepresentation (ρ.comp N.subtype)) (hS₀ : S₀.toRepresentation.IsIrreducible)
    (hle : S₀.toSubmodule ≤ isoComp ρ N θ) :
    Nonempty (θ.Equiv S₀.toRepresentation) := by
  let ℱ : Set (Subrepresentation (ρ.comp N.subtype)) :=
    { S | Nonempty (θ.Equiv S.toRepresentation) }
  have hℱ : ∀ S ∈ ℱ, S.toRepresentation.IsIrreducible := by
    rintro S ⟨e⟩
    exact isIrreducible_of_equiv e hθ
  have himg : Subrepresentation.toSubmodule '' ℱ =
      { M : Submodule ℂ V | ∃ S : Subrepresentation (ρ.comp N.subtype),
        Nonempty (θ.Equiv S.toRepresentation) ∧ S.toSubmodule = M } := rfl
  unfold isoComp at hle
  rw [← himg] at hle
  obtain ⟨S, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_equiv_of_le_sSup_irred S₀ hS₀ ℱ hℱ hle
  exact ⟨e₁.trans e₂⟩

def diagRep {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W]
    (θ : Representation ℂ H W) (m : ℕ) : Representation ℂ H (Fin m → W) where
  toFun h := {
    toFun := fun f i => θ h (f i)
    map_add' := fun f g => funext fun i => map_add (θ h) (f i) (g i)
    map_smul' := fun c f => funext fun i => map_smul (θ h) c (f i)
  }
  map_one' := by apply LinearMap.ext; intro f; ext i; simp
  map_mul' a b := by apply LinearMap.ext; intro f; ext i; simp [Module.End.mul_apply]

lemma isotypic_equiv_diag {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G)
    {θ : Representation ℂ N W} (hθ : θ.IsIrreducible)
    (M : Subrepresentation (ρ.comp N.subtype))
    (hM : M.toSubmodule ≤ isoComp ρ N θ) :
    ∃ m : ℕ, Nonempty (M.toRepresentation.Equiv (diagRep θ m)) := by
  suffices h : ∀ k : ℕ, ∀ M : Subrepresentation (ρ.comp N.subtype),
      M.toSubmodule ≤ isoComp ρ N θ → finrank ℂ M.toSubmodule = k →
      ∃ m : ℕ, Nonempty (M.toRepresentation.Equiv (diagRep θ m)) by
    exact h (finrank ℂ M.toSubmodule) M hM rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M hM hdim
    by_cases hMbot : M = ⊥
    · refine ⟨0, ⟨{
        toLinearEquiv := {
          toFun := fun _ i => Fin.elim0 i
          map_add' := fun _ _ => funext fun i => Fin.elim0 i
          map_smul' := fun _ _ => funext fun i => Fin.elim0 i
          invFun := fun _ => 0
          left_inv := fun x => by
            apply Subtype.ext
            have : x.1 ∈ (⊥ : Subrepresentation (ρ.comp N.subtype)).toSubmodule :=
              hMbot ▸ x.2
            exact this.symm
          right_inv := fun f => funext fun i => Fin.elim0 i
        }
        isIntertwining' := fun n => by apply LinearMap.ext; intro x; ext i; exact Fin.elim0 i
      }⟩⟩
    · have hMnt : Nontrivial M.toSubmodule := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        apply hMbot
        ext v
        change v ∈ M.toSubmodule ↔ v = 0
        exact ⟨fun hv => congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : M.toSubmodule) 0),
               fun hv => hv.symm ▸ M.toSubmodule.zero_mem⟩
      obtain ⟨S, hSirr⟩ := exists_irred_subrep M.toRepresentation hMnt
      let S_V : Subrepresentation (ρ.comp N.subtype) := {
        toSubmodule := S.toSubmodule.map M.toSubmodule.subtype
        apply_mem_toSubmodule := fun n v hv => by
          obtain ⟨⟨u, huM⟩, huS, rfl⟩ := hv
          exact ⟨⟨ρ n.1 u, M.apply_mem_toSubmodule n huM⟩, S.apply_mem_toSubmodule n huS, rfl⟩
      }
      let eSSV : S.toRepresentation.Equiv S_V.toRepresentation := {
        toLinearEquiv := {
          toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y =>
            let hyM : y.1 ∈ M.toSubmodule := by obtain ⟨u, _, hu⟩ := y.2; exact hu ▸ u.2
            ⟨⟨y.1, hyM⟩, by
              obtain ⟨u, huS, hu⟩ := y.2
              have hEq : (⟨y.1, hyM⟩ : M.toSubmodule) = u := Subtype.ext hu.symm
              exact hEq ▸ huS⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl
        }
        isIntertwining' := fun _ => by apply LinearMap.ext; intro _; rfl
      }
      have hSVirr : S_V.toRepresentation.IsIrreducible := isIrreducible_of_equiv eSSV hSirr
      have hSVle : S_V.toSubmodule ≤ isoComp ρ N θ := by
        intro v hv
        obtain ⟨u, _, rfl⟩ := hv
        exact hM u.2
      obtain ⟨eθSV⟩ := equiv_of_le_isoComp ρ N hθ S_V hSVirr hSVle
      have hSθ : S.toRepresentation.Equiv θ := eSSV.trans eθSV.symm
      have hss : IsSemisimpleRepresentation M.toRepresentation := inferInstance
      obtain ⟨C, hcompl⟩ := hss.exists_isCompl S
      have hcompl_sub : IsCompl S.toSubmodule C.toSubmodule := by
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff]
          exact congrArg Subrepresentation.toSubmodule hcompl.disjoint.eq_bot
        · rw [codisjoint_iff]
          exact congrArg Subrepresentation.toSubmodule hcompl.codisjoint.eq_top
      let C_V : Subrepresentation (ρ.comp N.subtype) := {
        toSubmodule := C.toSubmodule.map M.toSubmodule.subtype
        apply_mem_toSubmodule := fun n v hv => by
          obtain ⟨⟨u, huM⟩, huC, rfl⟩ := hv
          exact ⟨⟨ρ n.1 u, M.apply_mem_toSubmodule n huM⟩, C.apply_mem_toSubmodule n huC, rfl⟩
      }
      let eCCV : C.toRepresentation.Equiv C_V.toRepresentation := {
        toLinearEquiv := {
          toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y =>
            let hyM : y.1 ∈ M.toSubmodule := by obtain ⟨u, _, hu⟩ := y.2; exact hu ▸ u.2
            ⟨⟨y.1, hyM⟩, by
              obtain ⟨u, huC, hu⟩ := y.2
              have hEq : (⟨y.1, hyM⟩ : M.toSubmodule) = u := Subtype.ext hu.symm
              exact hEq ▸ huC⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl
        }
        isIntertwining' := fun _ => by apply LinearMap.ext; intro _; rfl
      }
      have hCVle : C_V.toSubmodule ≤ isoComp ρ N θ := by
        intro v hv
        obtain ⟨u, _, rfl⟩ := hv
        exact hM u.2
      have hCdim_lt : finrank ℂ C_V.toSubmodule < k := by
        rw [← hdim, ← eCCV.toLinearEquiv.finrank_eq]
        have hadd := Submodule.finrank_add_eq_of_isCompl hcompl_sub
        have hSpos := finrank_pos_of_isIrreducible hSirr
        omega
      obtain ⟨m, ⟨eCVm⟩⟩ := ih (finrank ℂ C_V.toSubmodule) hCdim_lt C_V hCVle rfl
      have eCm : C.toRepresentation.Equiv (diagRep θ m) := eCCV.trans eCVm
      let prodEq := (Submodule.prodEquivOfIsCompl S.toSubmodule C.toSubmodule hcompl_sub).symm
      let finEq : (W × (Fin m → W)) ≃ₗ[ℂ] (Fin (m + 1) → W) := {
        toFun := fun p => Fin.cons p.1 p.2
        map_add' := fun a b => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun c a => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨w, f⟩ => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ (fun j => rfl) i; simp
      }
      let combLin : M.toSubmodule ≃ₗ[ℂ] (Fin (m + 1) → W) :=
        prodEq.trans ((LinearEquiv.prodCongr hSθ.toLinearEquiv eCm.toLinearEquiv).trans finEq)
      refine ⟨m + 1, ⟨{
        toLinearEquiv := combLin
        isIntertwining' := fun n => by
          apply LinearMap.ext
          intro x
          have hx : x ∈ S.toSubmodule ⊔ C.toSubmodule := by
            rw [hcompl_sub.sup_eq_top]; trivial
          rw [Submodule.mem_sup] at hx
          obtain ⟨s, hs, c, hc, rfl⟩ := hx
          have hprod_sc : prodEq (s + c) = (⟨s, hs⟩, ⟨c, hc⟩) := by
            apply (Submodule.prodEquivOfIsCompl S.toSubmodule C.toSubmodule hcompl_sub).injective
            rw [LinearEquiv.apply_symm_apply]; rfl
          have hprod_nsc : prodEq (M.toRepresentation n (s + c)) =
              (S.toRepresentation n ⟨s, hs⟩, C.toRepresentation n ⟨c, hc⟩) := by
            apply (Submodule.prodEquivOfIsCompl S.toSubmodule C.toSubmodule hcompl_sub).injective
            rw [LinearEquiv.apply_symm_apply]
            change M.toRepresentation n (s + c) = (S.toRepresentation n ⟨s, hs⟩).1 + (C.toRepresentation n ⟨c, hc⟩).1
            exact map_add (M.toRepresentation n) s c
          ext i
          change combLin (M.toRepresentation n (s + c)) i = θ n (combLin (s + c) i)
          dsimp only [combLin, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
          rw [hprod_sc, hprod_nsc]
          refine Fin.cases ?_ ?_ i
          · simp only [finEq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero]
            exact IntertwiningMap.isIntertwining S.toRepresentation θ hSθ.toIntertwiningMap n ⟨s, hs⟩
          · intro j
            simp only [finEq, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
            exact congrFun (IntertwiningMap.isIntertwining C.toRepresentation (diagRep θ m)
              eCm.toIntertwiningMap n ⟨c, hc⟩) j
      }⟩⟩

lemma iSupIndep_isoComp {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    {θ : Representation ℂ N W} (hθ : θ.IsIrreducible) :
    iSupIndep (fun q : G ⧸ inertiaSubgroup N θ => (isoComp ρ N θ).map (ρ q.out)) := by
  let T := inertiaSubgroup N θ
  rw [iSupIndep_def]
  intro q
  rw [disjoint_iff]
  have hmap_q : (isoComp ρ N θ).map (ρ q.out) = isoComp ρ N (conjRep N θ q.out) :=
    isoComp_map_eq ρ N θ q.out
  let I_q : Subrepresentation (ρ.comp N.subtype) := {
    toSubmodule := isoComp ρ N (conjRep N θ q.out)
    apply_mem_toSubmodule := fun n v hv => isoComp_mem_N ρ N (conjRep N θ q.out) n hv
  }
  let M_rest : Subrepresentation (ρ.comp N.subtype) := {
    toSubmodule := ⨆ q' ≠ q, (isoComp ρ N θ).map (ρ q'.out)
    apply_mem_toSubmodule := fun n v hv => by
      have hle : (⨆ q' ≠ q, (isoComp ρ N θ).map (ρ q'.out)) ≤
          (⨆ q' ≠ q, (isoComp ρ N θ).map (ρ q'.out)).comap (ρ n.1) := by
        refine iSup₂_le fun q' hq' => ?_
        rw [isoComp_map_eq]
        intro w hw
        exact le_iSup₂ (f := fun (q' : G ⧸ T) (_ : q' ≠ q) => (isoComp ρ N θ).map (ρ q'.out))
          q' hq' (isoComp_map_eq ρ N θ q'.out ▸ isoComp_mem_N ρ N (conjRep N θ q'.out) n hw)
      exact hle hv
  }
  rw [hmap_q]
  change (I_q ⊓ M_rest).toSubmodule = ⊥
  by_contra hne
  have hnt : Nontrivial (I_q ⊓ M_rest).toSubmodule := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    ext v
    exact ⟨fun hv => congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : (I_q ⊓ M_rest).toSubmodule) 0),
           fun hv => hv.symm ▸ (I_q ⊓ M_rest).toSubmodule.zero_mem⟩
  obtain ⟨S, hSirr⟩ := exists_irred_subrep (I_q ⊓ M_rest).toRepresentation hnt
  let S_V : Subrepresentation (ρ.comp N.subtype) := {
    toSubmodule := S.toSubmodule.map (I_q ⊓ M_rest).toSubmodule.subtype
    apply_mem_toSubmodule := fun n v hv => by
      obtain ⟨⟨u, hu⟩, huS, rfl⟩ := hv
      exact ⟨⟨ρ n.1 u, (I_q ⊓ M_rest).apply_mem_toSubmodule n hu⟩, S.apply_mem_toSubmodule n huS, rfl⟩
  }
  let eSSV : S.toRepresentation.Equiv S_V.toRepresentation := {
    toLinearEquiv := {
      toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        let hy : y.1 ∈ (I_q ⊓ M_rest).toSubmodule := by obtain ⟨u, _, hu⟩ := y.2; exact hu ▸ u.2
        ⟨⟨y.1, hy⟩, by
          obtain ⟨u, huS, hu⟩ := y.2
          have hEq : (⟨y.1, hy⟩ : (I_q ⊓ M_rest).toSubmodule) = u := Subtype.ext hu.symm
          exact hEq ▸ huS⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
    }
    isIntertwining' := fun _ => by apply LinearMap.ext; intro _; rfl
  }
  have hSVirr : S_V.toRepresentation.IsIrreducible := isIrreducible_of_equiv eSSV hSirr
  have hSV_Iq : S_V.toSubmodule ≤ isoComp ρ N (conjRep N θ q.out) := by
    intro v hv; obtain ⟨u, _, rfl⟩ := hv; exact u.2.1
  obtain ⟨e1⟩ := equiv_of_le_isoComp ρ N (conjRep_isIrreducible N hθ q.out) S_V hSVirr hSV_Iq
  let ℱ : Set (Subrepresentation (ρ.comp N.subtype)) :=
    { K | ∃ q' : G ⧸ T, q' ≠ q ∧ Nonempty ((conjRep N θ q'.out).Equiv K.toRepresentation) }
  have hℱ : ∀ K ∈ ℱ, K.toRepresentation.IsIrreducible := by
    rintro K ⟨q', _, ⟨eK⟩⟩
    exact isIrreducible_of_equiv eK (conjRep_isIrreducible N hθ q'.out)
  have hMle : M_rest.toSubmodule ≤ sSup (Subrepresentation.toSubmodule '' ℱ) := by
    refine iSup₂_le fun q' hq' => ?_
    rw [isoComp_map_eq]
    refine sSup_le ?_
    rintro _ ⟨K, hKeq, rfl⟩
    exact le_sSup (a := K.toSubmodule) ⟨K, ⟨q', hq', hKeq⟩, rfl⟩
  have hSV_M : S_V.toSubmodule ≤ sSup (Subrepresentation.toSubmodule '' ℱ) := by
    refine le_trans ?_ hMle
    intro v hv; obtain ⟨u, _, rfl⟩ := hv; exact u.2.2
  obtain ⟨K, ⟨q', hq', ⟨e2⟩⟩, ⟨e3⟩⟩ := exists_equiv_of_le_sSup_irred S_V hSVirr ℱ hℱ hSV_M
  have heq_qq' : Nonempty ((conjRep N θ q.out).Equiv (conjRep N θ q'.out)) :=
    ⟨(e1.trans e3.symm).trans e2.symm⟩
  have hmemT : q.out⁻¹ * q'.out ∈ T := (equiv_conjRep_iff N θ q.out q'.out).mp heq_qq'
  have hqq' : q = q' := by
    have hmk : (QuotientGroup.mk q.out : G ⧸ T) = QuotientGroup.mk q'.out :=
      QuotientGroup.eq.mpr hmemT
    simpa [Quotient.out_eq] using hmk
  exact hq' hqq'.symm

lemma isoComp_map_eq_out {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    (θ : Representation ℂ N W) (g : G) :
    (isoComp ρ N θ).map (ρ g) =
      (isoComp ρ N θ).map (ρ (QuotientGroup.mk g : G ⧸ inertiaSubgroup N θ).out) := by
  let T := inertiaSubgroup N θ
  set q : G ⧸ T := QuotientGroup.mk g
  have hmemT : q.out⁻¹ * g ∈ T := by
    apply QuotientGroup.eq.mp
    exact Quotient.out_eq q
  have hg : g = q.out * (q.out⁻¹ * g) := by group
  rw [hg, map_mul]
  change (isoComp ρ N θ).map (ρ q.out ∘ₗ ρ (q.out⁻¹ * g)) = _
  rw [Submodule.map_comp, isoComp_invariant_inertia ρ N θ hmemT]

lemma clifford_one {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible)
    (N : Subgroup G) [N.Normal]
    (θ : Representation ℂ N W) (hθ : θ.IsIrreducible)
    (S₀ : Subrepresentation (ρ.comp N.subtype))
    (hS₀ : Nonempty (θ.Equiv S₀.toRepresentation)) :
    let T := inertiaSubgroup N θ
    (isoCompSubrep ρ N θ).toRepresentation.IsIrreducible ∧
    (⨆ g : G, (isoComp ρ N θ).map (ρ g) = ⊤) ∧
    ∃ m : ℕ, 0 < m ∧
      Nonempty (Representation.Equiv
        ((isoCompSubrep ρ N θ).toRepresentation.comp (N.subgroupOf T).subtype :
          Representation ℂ (N.subgroupOf T) (isoCompSubrep ρ N θ).toSubmodule)
        (diagRep (θ.comp (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N θ)).toMonoidHom) m)) ∧
      finrank ℂ (isoComp ρ N θ) = m * finrank ℂ W ∧
      finrank ℂ V = T.index * (m * finrank ℂ W) := by
  let T := inertiaSubgroup N θ
  let I := isoComp ρ N θ
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    have hle : S₀.toSubmodule ≤ I :=
      le_sSup (s := { M : Submodule ℂ V | ∃ S : Subrepresentation (ρ.comp N.subtype),
        Nonempty (θ.Equiv S.toRepresentation) ∧ S.toSubmodule = M })
        (a := S₀.toSubmodule) ⟨S₀, hS₀, rfl⟩
    rw [hbot, le_bot_iff] at hle
    have hpos : 0 < finrank ℂ S₀.toSubmodule := by
      obtain ⟨e⟩ := hS₀
      rw [← e.toLinearEquiv.finrank_eq]
      exact finrank_pos_of_isIrreducible hθ
    rw [hle, finrank_bot] at hpos
    omega
  have hiSup_eq : (⨆ q : G ⧸ T, I.map (ρ q.out)) = ⊤ := by
    let K : Subrepresentation ρ := {
      toSubmodule := ⨆ q : G ⧸ T, I.map (ρ q.out)
      apply_mem_toSubmodule := fun g v hv => by
        have hle : (⨆ q : G ⧸ T, I.map (ρ q.out)) ≤
            (⨆ q : G ⧸ T, I.map (ρ q.out)).comap (ρ g) := by
          refine iSup_le fun q => ?_
          intro w hw
          obtain ⟨u, hu, rfl⟩ := hw
          change ρ g (ρ q.out u) ∈ ⨆ q' : G ⧸ T, I.map (ρ q'.out)
          rw [← Module.End.mul_apply, ← map_mul]
          have hmem : ρ (g * q.out) u ∈ I.map (ρ (g * q.out)) := ⟨u, hu, rfl⟩
          rw [isoComp_map_eq_out ρ N θ (g * q.out)] at hmem
          exact le_iSup (fun q' : G ⧸ T => I.map (ρ q'.out)) (QuotientGroup.mk (g * q.out)) hmem
        exact hle hv
    }
    have hKne : K ≠ ⊥ := by
      intro hbot
      have hI_le_K : I ≤ K.toSubmodule := by
        have h1 : I = I.map (ρ (1 : G)) := by
          rw [map_one]; exact (Submodule.map_id I).symm
        rw [h1, isoComp_map_eq_out ρ N θ 1]
        exact le_iSup (fun q : G ⧸ T => I.map (ρ q.out)) (QuotientGroup.mk (1 : G))
      have hKbot : K.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
      rw [hKbot, le_bot_iff] at hI_le_K
      exact hI_ne_bot hI_le_K
    exact congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top K).resolve_left hKne)
  have hiSup_G : (⨆ g : G, I.map (ρ g)) = ⊤ := by
    rw [eq_top_iff, ← hiSup_eq]
    exact iSup_le fun q => le_iSup (fun g : G => I.map (ρ g)) q.out
  have hIT_irr : (isoCompSubrep ρ N θ).toRepresentation.IsIrreducible := by
    have hbot_ne_top : (⊥ : Subrepresentation (isoCompSubrep ρ N θ).toRepresentation) ≠ ⊤ := by
      intro hEq
      apply hI_ne_bot
      ext v
      exact ⟨fun hv => by
        have hmem : (⟨v, hv⟩ : I) ∈ (⊥ : Subrepresentation (isoCompSubrep ρ N θ).toRepresentation).toSubmodule :=
          hEq.symm ▸ (trivial : (⟨v, hv⟩ : I) ∈ (⊤ : Subrepresentation (isoCompSubrep ρ N θ).toRepresentation).toSubmodule)
        exact congrArg Subtype.val hmem,
        fun hv => hv.symm ▸ I.zero_mem⟩
    have : Nontrivial (Subrepresentation (isoCompSubrep ρ N θ).toRepresentation) :=
      ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
    refine ⟨fun A => ?_⟩
    by_cases hAbot : A = ⊥
    · exact Or.inl hAbot
    · right
      let AV : Submodule ℂ V := A.toSubmodule.map I.subtype
      have hAV_le : AV ≤ I := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hAV_ne : AV ≠ ⊥ := by
        intro hbot
        apply hAbot
        ext ⟨v, hv⟩
        change (⟨v, hv⟩ : I) ∈ A.toSubmodule ↔ (⟨v, hv⟩ : I) = 0
        constructor
        · intro hvA
          have : v ∈ AV := ⟨⟨v, hv⟩, hvA, rfl⟩
          rw [hbot] at this
          exact Subtype.ext this
        · intro h0; rw [h0]; exact A.toSubmodule.zero_mem
      have hAV_T : ∀ t : T, AV.map (ρ t.1) = AV := by
        intro t
        apply le_antisymm
        · rintro _ ⟨_, ⟨u, huA, rfl⟩, rfl⟩
          exact ⟨(isoCompSubrep ρ N θ).toRepresentation t u, A.apply_mem_toSubmodule t huA, rfl⟩
        · rintro _ ⟨u, huA, rfl⟩
          refine ⟨((isoCompSubrep ρ N θ).toRepresentation t⁻¹ u).1,
            ⟨(isoCompSubrep ρ N θ).toRepresentation t⁻¹ u, A.apply_mem_toSubmodule t⁻¹ huA, rfl⟩, ?_⟩
          change ρ t.1 (ρ t.1⁻¹ u.1) = u.1
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      let KA : Subrepresentation ρ := {
        toSubmodule := ⨆ g : G, AV.map (ρ g)
        apply_mem_toSubmodule := fun g v hv => by
          have hle : (⨆ x : G, AV.map (ρ x)) ≤ (⨆ x : G, AV.map (ρ x)).comap (ρ g) := by
            refine iSup_le fun x => ?_
            rintro _ ⟨u, hu, rfl⟩
            change ρ g (ρ x u) ∈ ⨆ y : G, AV.map (ρ y)
            rw [← Module.End.mul_apply, ← map_mul]
            exact le_iSup (fun y : G => AV.map (ρ y)) (g * x) ⟨u, hu, rfl⟩
          exact hle hv
      }
      have hKA_ne : KA ≠ ⊥ := by
        intro hbot
        have hle : AV ≤ KA.toSubmodule := by
          have h1 : AV = AV.map (ρ (1 : G)) := by
            rw [map_one]; exact (Submodule.map_id AV).symm
          rw [h1]; exact le_iSup (fun x : G => AV.map (ρ x)) 1
        have hKAbot : KA.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
        rw [hKAbot, le_bot_iff] at hle
        exact hAV_ne hle
      have hKA_top : KA.toSubmodule = ⊤ :=
        congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top KA).resolve_left hKA_ne)
      have hAV_out : ∀ g : G, AV.map (ρ g) = AV.map (ρ (QuotientGroup.mk g : G ⧸ T).out) := by
        intro g
        set q : G ⧸ T := QuotientGroup.mk g
        have hmemT : q.out⁻¹ * g ∈ T := QuotientGroup.eq.mp (Quotient.out_eq q)
        have hg : g = q.out * (q.out⁻¹ * g) := by group
        rw [hg, map_mul]
        change AV.map (ρ q.out ∘ₗ ρ (⟨q.out⁻¹ * g, hmemT⟩ : T).1) = _
        rw [Submodule.map_comp, hAV_T ⟨q.out⁻¹ * g, hmemT⟩]
      set q₁ : G ⧸ T := QuotientGroup.mk (1 : G)
      have hAV_q1 : AV.map (ρ q₁.out) = AV := by
        rw [← hAV_out (1 : G), map_one]; exact Submodule.map_id AV
      have hI_q1 : I.map (ρ q₁.out) = I := by
        rw [← isoComp_map_eq_out ρ N θ (1 : G), map_one]; exact Submodule.map_id I
      have htop_split : AV ⊔ (⨆ q ≠ q₁, I.map (ρ q.out)) = ⊤ := by
        rw [eq_top_iff, ← hKA_top]
        refine iSup_le fun g => ?_
        rw [hAV_out g]
        by_cases hq : (QuotientGroup.mk g : G ⧸ T) = q₁
        · rw [hq, hAV_q1]; exact le_sup_left
        · refine le_trans (Submodule.map_mono hAV_le) ?_
          exact le_trans (le_iSup₂ (f := fun (q : G ⧸ T) (_ : q ≠ q₁) => I.map (ρ q.out))
            (QuotientGroup.mk g) hq) le_sup_right
      have hind := iSupIndep_def.mp (iSupIndep_isoComp ρ N hθ) q₁
      rw [hI_q1] at hind
      ext ⟨v, hv⟩
      change (⟨v, hv⟩ : I) ∈ A.toSubmodule ↔ True
      simp only [iff_true]
      have hv_top : v ∈ AV ⊔ (⨆ q ≠ q₁, I.map (ρ q.out)) := by rw [htop_split]; trivial
      rw [Submodule.mem_sup] at hv_top
      obtain ⟨a, ha, b, hb, rfl⟩ := hv_top
      have hbI : b ∈ I := by
        have := I.sub_mem hv (hAV_le ha)
        simpa using this
      have hb0 : b = 0 := by
        have : b ∈ I ⊓ (⨆ q ≠ q₁, I.map (ρ q.out)) := ⟨hbI, hb⟩
        rw [hind.eq_bot] at this
        exact this
      obtain ⟨u, huA, hu_eq⟩ := ha
      have hEq : (⟨a + b, hv⟩ : I) = u :=
        Subtype.ext (show a + b = u.1 by rw [hb0, add_zero]; exact hu_eq.symm)
      exact hEq ▸ huA
  let IN : Subrepresentation (ρ.comp N.subtype) := {
    toSubmodule := I
    apply_mem_toSubmodule := fun n v hv => isoComp_mem_N ρ N θ n hv
  }
  obtain ⟨m, ⟨eINm⟩⟩ := isotypic_equiv_diag ρ N hθ IN le_rfl
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    have h0 : finrank ℂ I = 0 := by
      rw [eINm.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
      simp
    apply hI_ne_bot
    ext v
    have hsub : Subsingleton I := (Module.finrank_zero_iff (R := ℂ)).mp h0
    exact ⟨fun hv => congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : I) 0),
           fun hv => hv.symm ▸ I.zero_mem⟩
  have hI_dim : finrank ℂ I = m * finrank ℂ W := by
    rw [eINm.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Finset.sum_const, smul_eq_mul]
  let e_NT : Representation.Equiv
      ((isoCompSubrep ρ N θ).toRepresentation.comp (N.subgroupOf T).subtype :
        Representation ℂ (N.subgroupOf T) (isoCompSubrep ρ N θ).toSubmodule)
      (diagRep (θ.comp (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N θ)).toMonoidHom) m) := {
    toLinearEquiv := eINm.toLinearEquiv
    isIntertwining' := fun n => eINm.isIntertwining' ⟨n.1.1, n.2⟩
  }
  have hV_dim : finrank ℂ V = T.index * (m * finrank ℂ W) := by
    classical
    let _ : Fintype (G ⧸ T) := Fintype.ofFinite (G ⧸ T)
    have hind := iSupIndep_isoComp ρ N hθ
    have hsum : ∀ s : Finset (G ⧸ T),
        finrank ℂ (⨆ q ∈ s, I.map (ρ q.out) : Submodule ℂ V) =
        ∑ q ∈ s, finrank ℂ (I.map (ρ q.out)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ← ih]
        have hsup_ins : (⨆ q ∈ insert a s, I.map (ρ q.out) : Submodule ℂ V) =
            I.map (ρ a.out) ⊔ ⨆ q ∈ s, I.map (ρ q.out) := by
          simp [iSup_or, iSup_sup_eq]
        rw [hsup_ins]
        have hdisj : Disjoint (I.map (ρ a.out)) (⨆ q ∈ s, I.map (ρ q.out)) := by
          have ha_ind := iSupIndep_def.mp hind a
          refine Disjoint.mono_right ?_ ha_ind
          refine iSup₂_le fun q hq => ?_
          have hqa : q ≠ a := fun hEq => ha (hEq ▸ hq)
          exact le_iSup₂ (f := fun (q : G ⧸ T) (_ : q ≠ a) => I.map (ρ q.out)) q hqa
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq
          (I.map (ρ a.out)) (⨆ q ∈ s, I.map (ρ q.out))
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
        exact hadd
    have hall := hsum Finset.univ
    have huniv : (⨆ q ∈ (Finset.univ : Finset (G ⧸ T)), I.map (ρ q.out) : Submodule ℂ V) = ⊤ := by
      simpa using hiSup_eq
    rw [huniv, finrank_top] at hall
    have heach : ∀ q : G ⧸ T, finrank ℂ (I.map (ρ q.out)) = finrank ℂ I := by
      intro q
      have hinj : Function.Injective (ρ q.out) := fun x y hxy => by
        have := congrArg (ρ q.out⁻¹) hxy
        simpa [← Module.End.mul_apply, ← map_mul] using this
      exact (LinearEquiv.ofBijective ((ρ q.out).submoduleMap I)
        ⟨fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)),
         fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩).finrank_eq.symm
    rw [hall]
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card, hI_dim]
    rfl
  exact ⟨hIT_irr, hiSup_G, m, hm_pos, ⟨e_NT⟩, hI_dim, hV_dim⟩

end CliffordOne

section CoinductionAndCliffordTwo

abbrev CoindV {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    (H : Subgroup G) (σ : Representation ℂ H U) : Submodule ℂ (G → U) where
  carrier := { f : G → U | ∀ (h : H) (g : G), f (h.1 * g) = σ h (f g) }
  add_mem' {a b} ha hb h g := by simp [ha h g, hb h g, map_add]
  zero_mem' h g := by simp
  smul_mem' c {a} ha h g := by simp [ha h g, map_smul]

def coindRep {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    (H : Subgroup G) (σ : Representation ℂ H U) : Representation ℂ G (CoindV H σ) where
  toFun x := {
    toFun := fun f => ⟨fun g => f.1 (g * x), fun h g => by
      have := f.2 h (g * x)
      simpa [mul_assoc] using this⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; ext g; simp
  map_mul' x y := by
    apply LinearMap.ext; intro f; apply Subtype.ext; ext g
    change f.1 (g * (x * y)) = f.1 (g * x * y)
    rw [mul_assoc]

noncomputable def coindVEquivQuotFun {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    (H : Subgroup G) (σ : Representation ℂ H U) : CoindV H σ ≃ₗ[ℂ] (G ⧸ H → U) := by
  have hmem : ∀ g : G, g * (QuotientGroup.mk g⁻¹ : G ⧸ H).out ∈ H := by
    intro g
    have hq : (QuotientGroup.mk g⁻¹ : G ⧸ H) = QuotientGroup.mk (QuotientGroup.mk g⁻¹ : G ⧸ H).out :=
      (Quotient.out_eq _).symm
    have := QuotientGroup.eq.mp hq
    simpa using this
  have hq_left : ∀ (h : H) (g : G),
      (QuotientGroup.mk (h.1 * g)⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
    intro h g
    apply QuotientGroup.eq.mpr
    have : (h.1 * g)⁻¹⁻¹ * g⁻¹ = h.1 := by group
    rw [this]; exact h.2
  refine {
    toFun := fun f q => f.1 q.out⁻¹
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun φ => ⟨fun g => σ ⟨g * (QuotientGroup.mk g⁻¹ : G ⧸ H).out, hmem g⟩
        (φ (QuotientGroup.mk g⁻¹)), fun h g => by
      dsimp only
      have hq := hq_left h g
      have hmul : (⟨h.1 * g * (QuotientGroup.mk (h.1 * g)⁻¹ : G ⧸ H).out, hmem (h.1 * g)⟩ : H) =
          h * ⟨g * (QuotientGroup.mk g⁻¹ : G ⧸ H).out, hmem g⟩ := by
        apply Subtype.ext
        change h.1 * g * (QuotientGroup.mk (h.1 * g)⁻¹ : G ⧸ H).out =
          h.1 * (g * (QuotientGroup.mk g⁻¹ : G ⧸ H).out)
        rw [hq, mul_assoc]
      rw [hmul, hq, map_mul, Module.End.mul_apply]⟩
    left_inv := fun f => by
      apply Subtype.ext
      ext g
      change σ ⟨g * (QuotientGroup.mk g⁻¹ : G ⧸ H).out, hmem g⟩
        (f.1 (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹) = f.1 g
      rw [← f.2 ⟨g * (QuotientGroup.mk g⁻¹ : G ⧸ H).out, hmem g⟩
        (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹]
      group
    right_inv := fun φ => by
      ext q
      have hq : (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ H) = q := by
        rw [inv_inv]
        exact Quotient.out_eq q
      change σ ⟨q.out⁻¹ * (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ H).out, hmem q.out⁻¹⟩
        (φ (QuotientGroup.mk (q.out⁻¹)⁻¹)) = φ q
      have h1 : (⟨q.out⁻¹ * (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ H).out, hmem q.out⁻¹⟩ : H) = 1 := by
        apply Subtype.ext
        change q.out⁻¹ * (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ H).out = 1
        rw [hq]
        simp
      rw [h1, hq, map_one]; rfl
  }

lemma finrank_coindV {G U : Type} [Group G] [Finite G]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (H : Subgroup G) (σ : Representation ℂ H U) :
    finrank ℂ (CoindV H σ) = H.index * finrank ℂ U := by
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  rw [(coindVEquivQuotFun H σ).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card]
  rfl

def frobeniusEquiv {G V U : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U]
    (H : Subgroup G) (ρ : Representation ℂ G V) (σ : Representation ℂ H U) :
    IntertwiningMap ρ (coindRep H σ) ≃ₗ[ℂ] IntertwiningMap (ρ.comp H.subtype) σ where
  toFun Φ := {
    toLinearMap := {
      toFun := fun v => (Φ v).1 1
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by simp [map_smul]
    }
    isIntertwining' := fun h => by
      apply LinearMap.ext
      intro v
      change (Φ (ρ h.1 v)).1 1 = σ h ((Φ v).1 1)
      have hcomm := IntertwiningMap.isIntertwining ρ (coindRep H σ) Φ h.1 v
      have h1 := congrArg (fun f : CoindV H σ => f.1 1) hcomm
      change (Φ (ρ h.1 v)).1 1 = (Φ v).1 (1 * h.1) at h1
      rw [h1, one_mul, ← mul_one h.1, (Φ v).2 h 1]
  }
  map_add' _ _ := by apply IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl
  map_smul' _ _ := by apply IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl
  invFun φ := {
    toLinearMap := {
      toFun := fun v => ⟨fun g => φ (ρ g v), fun h g => by
        dsimp only
        rw [map_mul, Module.End.mul_apply]
        exact IntertwiningMap.isIntertwining (ρ.comp H.subtype) σ φ h (ρ g v)⟩
      map_add' := fun a b => Subtype.ext (funext fun g => by simp [map_add])
      map_smul' := fun c a => Subtype.ext (funext fun g => by simp [map_smul])
    }
    isIntertwining' := fun x => by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      ext g
      change φ (ρ g (ρ x v)) = φ (ρ (g * x) v)
      rw [map_mul, Module.End.mul_apply]
  }
  left_inv Φ := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    ext g
    have hcomm := IntertwiningMap.isIntertwining ρ (coindRep H σ) Φ g v
    have h1 := congrArg (fun f : CoindV H σ => f.1 1) hcomm
    change (Φ (ρ g v)).1 1 = (Φ v).1 (1 * g) at h1
    simpa using h1
  right_inv φ := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change φ (ρ 1 v) = φ v
    simp

lemma exists_irred_subrep_not_le_ker {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (f : V →ₗ[ℂ] W) (hf : f ≠ 0) :
    ∃ R : Subrepresentation ρ, R.toRepresentation.IsIrreducible ∧ ¬ (R.toSubmodule ≤ LinearMap.ker f) := by
  by_contra hall
  push Not at hall
  have htop : (⊤ : Submodule ℂ V) ≤ LinearMap.ker f := by
    rw [← sSup_irred_subreps_eq_top ρ]
    refine sSup_le ?_
    rintro _ ⟨R, hRirr, rfl⟩
    exact hall R hRirr
  apply hf
  apply LinearMap.ext
  intro v
  exact htop trivial

lemma exists_irred_lying_over {G W : Type} [Group G] [Finite G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : Subgroup G) (θ : Representation ℂ N W) (hθ : θ.IsIrreducible) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible ∧
        ∃ S : Subrepresentation (ρ.comp N.subtype), Nonempty (θ.Equiv S.toRepresentation) := by
  let Ind : Representation ℂ G (CoindV N θ) := coindRep N θ
  let ev1 : IntertwiningMap (Ind.comp N.subtype) θ :=
    frobeniusEquiv N Ind θ (1 : IntertwiningMap Ind Ind)
  have hev1_ne : ev1.toLinearMap ≠ 0 := by
    intro h0
    have hev0 : ev1 = 0 := IntertwiningMap.ext h0
    have h10 : (1 : IntertwiningMap Ind Ind) = 0 :=
      (frobeniusEquiv N Ind θ).injective (hev0.trans (map_zero _).symm)
    have hpos : 0 < finrank ℂ (CoindV N θ) := by
      rw [finrank_coindV]
      change 0 < Nat.card (G ⧸ N) * finrank ℂ W
      exact Nat.mul_pos Nat.card_pos (finrank_pos_of_isIrreducible hθ)
    have hnt : Nontrivial (CoindV N θ) := (Module.finrank_pos_iff (R := ℂ)).mp hpos
    obtain ⟨f, hf⟩ := exists_ne (0 : CoindV N θ)
    have := congrArg (fun φ : IntertwiningMap Ind Ind => φ f) h10
    exact hf (by simpa using this)
  obtain ⟨R, hRirr, hRne⟩ := exists_irred_subrep_not_le_ker Ind ev1.toLinearMap hev1_ne
  have hstep : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) (f : IntertwiningMap (ρ.comp N.subtype) θ),
      f.toLinearMap ≠ 0 →
      ∃ S : Subrepresentation (ρ.comp N.subtype), Nonempty (θ.Equiv S.toRepresentation) := by
    intro V _ _ _ ρ f hf
    obtain ⟨S, hSirr, hSne⟩ := exists_irred_subrep_not_le_ker (ρ.comp N.subtype) f.toLinearMap hf
    let fS : IntertwiningMap S.toRepresentation θ := {
      toLinearMap := f.toLinearMap.comp S.toSubmodule.subtype
      isIntertwining' := fun n => by
        apply LinearMap.ext; intro x
        exact IntertwiningMap.isIntertwining (ρ.comp N.subtype) θ f n x.1
    }
    have hfS_ne : fS ≠ 0 := fun h0 => hSne fun x hx => by
      rw [LinearMap.mem_ker]
      exact congrArg (fun φ : IntertwiningMap S.toRepresentation θ => φ ⟨x, hx⟩) h0
    obtain ⟨e⟩ := exists_equiv_of_intertwining_ne_zero hSirr hθ hfS_ne
    exact ⟨S, ⟨e.symm⟩⟩
  let ev1R : IntertwiningMap (R.toRepresentation.comp N.subtype) θ := {
    toLinearMap := ev1.toLinearMap.comp R.toSubmodule.subtype
    isIntertwining' := fun n => by
      apply LinearMap.ext
      intro x
      exact IntertwiningMap.isIntertwining (Ind.comp N.subtype) θ ev1 n x.1
  }
  have hev1R_ne : ev1R.toLinearMap ≠ 0 := by
    intro h0
    apply hRne
    intro f hf
    rw [LinearMap.mem_ker]
    exact congrArg (fun φ : R.toSubmodule →ₗ[ℂ] W => φ ⟨f, hf⟩) h0
  obtain ⟨S, hS⟩ := hstep R.toSubmodule R.toRepresentation ev1R hev1R_ne
  exact ⟨R.toSubmodule, inferInstance, inferInstance, inferInstance, R.toRepresentation,
    hRirr, S, hS⟩

lemma clifford_two {G W U : Type} [Group G] [Finite G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (N : Subgroup G) [hN : N.Normal]
    (θ : Representation ℂ N W) (hθ : θ.IsIrreducible)
    (ψ : Representation ℂ (inertiaSubgroup N θ) U) (hψ : ψ.IsIrreducible)
    (hψ_over : ∃ S : Subrepresentation (ψ.comp (N.subgroupOf (inertiaSubgroup N θ)).subtype),
      Nonempty (Representation.Equiv
        (θ.comp (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N θ)).toMonoidHom :
          Representation ℂ (N.subgroupOf (inertiaSubgroup N θ)) W)
        S.toRepresentation)) :
    (coindRep (inertiaSubgroup N θ) ψ).IsIrreducible := by
  classical
  let T := inertiaSubgroup N θ
  let NT := N.subgroupOf T
  have hNT_norm : NT.Normal := Subgroup.normal_subgroupOf
  let eN : NT ≃* N := Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N θ)
  let θNT : Representation ℂ NT W := θ.comp eN.toMonoidHom
  have hθNT_irr : θNT.IsIrreducible := by
    let iso : Subrepresentation θNT ≃o Subrepresentation θ := {
      toFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun n w hw => by
          obtain ⟨m, rfl⟩ := eN.surjective n
          exact S.apply_mem_toSubmodule m hw
      }
      invFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun m w hw => S.apply_mem_toSubmodule (eN m) hw
      }
      left_inv := fun S => by ext; rfl
      right_inv := fun S => by ext; rfl
      map_rel_iff' := fun {_ _} => Iff.rfl
    }
    exact iso.isSimpleOrder_iff.mpr hθ
  have hT_fix : inertiaSubgroup NT θNT = ⊤ := by
    rw [eq_top_iff]
    intro t _
    obtain ⟨e⟩ := t.2
    refine ⟨{
      toLinearEquiv := e.toLinearEquiv
      isIntertwining' := fun m => e.isIntertwining' (eN m)
    }⟩
  obtain ⟨S₀, hS₀⟩ := hψ_over
  have hψ_iso_top : isoComp ψ NT θNT = ⊤ := by
    have hcl := clifford_one ψ hψ NT θNT hθNT_irr S₀ hS₀
    have hsup := hcl.2.1
    rw [eq_top_iff, ← hsup]
    refine iSup_le fun t => ?_
    have ht : t ∈ inertiaSubgroup NT θNT := by rw [hT_fix]; trivial
    rw [isoComp_invariant_inertia ψ NT θNT ht]
  have hψ_all_θ : ∀ S : Subrepresentation (ψ.comp NT.subtype),
      S.toRepresentation.IsIrreducible → Nonempty (θNT.Equiv S.toRepresentation) := by
    intro S hSirr
    refine equiv_of_le_isoComp ψ NT hθNT_irr S hSirr ?_
    rw [hψ_iso_top]; exact le_top
  let Ind := coindRep T ψ
  rw [isIrreducible_iff_finrank_intertwining_eq_one]
  have hfin_eq : finrank ℂ (IntertwiningMap Ind Ind) =
      finrank ℂ (IntertwiningMap (Ind.comp T.subtype) ψ) :=
    (frobeniusEquiv T Ind ψ).finrank_eq
  rw [hfin_eq]
  have hq_inv_T : ∀ (t : T) (g : G),
      (QuotientGroup.mk (t.1 * g)⁻¹ : G ⧸ T) = QuotientGroup.mk g⁻¹ := by
    intro t g
    apply QuotientGroup.eq.mpr
    have : (t.1 * g)⁻¹⁻¹ * g⁻¹ = t.1 := by group
    rw [this]; exact t.2
  have hq_right_N : ∀ (n : N) (g : G),
      (QuotientGroup.mk (g * n.1)⁻¹ : G ⧸ T) = QuotientGroup.mk g⁻¹ := by
    intro n g
    apply QuotientGroup.eq.mpr
    have : (g * n.1)⁻¹⁻¹ * g⁻¹ = g * n.1 * g⁻¹ := by group
    rw [this]
    exact le_inertiaSubgroup N θ (hN.conj_mem n.1 n.2 g)
  let Vq : (G ⧸ T) → Subrepresentation (Ind.comp N.subtype) := fun q => {
    toSubmodule := {
      carrier := { f : CoindV T ψ | ∀ g : G, (QuotientGroup.mk g⁻¹ : G ⧸ T) ≠ q → f.1 g = 0 }
      add_mem' := fun {a b} ha hb g hg => by simp [ha g hg, hb g hg]
      zero_mem' := fun g _ => rfl
      smul_mem' := fun c {a} ha g hg => by simp [ha g hg]
    }
    apply_mem_toSubmodule := fun n f hf g hg => by
      change f.1 (g * n.1) = 0
      apply hf (g * n.1)
      rwa [hq_right_N n g]
  }
  have hVq_equiv : ∀ q : G ⧸ T,
      Nonempty ((Vq q).toRepresentation.Equiv (conjRep N (ψ.comp (Subgroup.inclusion (le_inertiaSubgroup N θ))) q.out)) := by
    intro q
    have hmem : ∀ g : G, (QuotientGroup.mk g⁻¹ : G ⧸ T) = q → g * q.out ∈ T := by
      intro g hg
      have h1 : (QuotientGroup.mk g⁻¹ : G ⧸ T) = QuotientGroup.mk q.out :=
        hg.trans (Quotient.out_eq q).symm
      simpa using QuotientGroup.eq.mp h1
    let toLin : (Vq q).toSubmodule →ₗ[ℂ] U := {
      toFun := fun f => f.1.1 q.out⁻¹
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    let invLin : U → (Vq q).toSubmodule := fun u =>
      ⟨⟨fun g => if hg : (QuotientGroup.mk g⁻¹ : G ⧸ T) = q then
            ψ ⟨g * q.out, hmem g hg⟩ u else 0,
        fun t g => by
          dsimp only
          by_cases hg : (QuotientGroup.mk g⁻¹ : G ⧸ T) = q
          · have htg : (QuotientGroup.mk (t.1 * g)⁻¹ : G ⧸ T) = q := (hq_inv_T t g).trans hg
            rw [dif_pos htg, dif_pos hg]
            have hmul : (⟨t.1 * g * q.out, hmem (t.1 * g) htg⟩ : T) = t * ⟨g * q.out, hmem g hg⟩ :=
              Subtype.ext (mul_assoc _ _ _)
            rw [hmul, map_mul, Module.End.mul_apply]
          · have htg : (QuotientGroup.mk (t.1 * g)⁻¹ : G ⧸ T) ≠ q := by rwa [hq_inv_T t g]
            rw [dif_neg htg, dif_neg hg, map_zero]⟩,
       fun g hg => by simp [dif_neg hg]⟩
    have hbij : Function.Bijective toLin := by
      refine ⟨fun a b hab => ?_, fun u => ⟨invLin u, ?_⟩⟩
      · apply Subtype.ext; apply Subtype.ext; ext g
        by_cases hg : (QuotientGroup.mk g⁻¹ : G ⧸ T) = q
        · have h1 := a.1.2 ⟨g * q.out, hmem g hg⟩ q.out⁻¹
          have h2 := b.1.2 ⟨g * q.out, hmem g hg⟩ q.out⁻¹
          have hmul : g * q.out * q.out⁻¹ = g := by group
          rw [hmul] at h1 h2
          rw [h1, h2]
          exact congrArg (ψ ⟨g * q.out, hmem g hg⟩) hab
        · rw [a.2 g hg, b.2 g hg]
      · change (if hg : (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ T) = q then
            ψ ⟨q.out⁻¹ * q.out, _⟩ u else 0) = u
        have hq : (QuotientGroup.mk (q.out⁻¹)⁻¹ : G ⧸ T) = q := by
          rw [inv_inv]; exact Quotient.out_eq q
        rw [dif_pos hq]
        have h1 : (⟨q.out⁻¹ * q.out, hmem q.out⁻¹ hq⟩ : T) = 1 := Subtype.ext (inv_mul_cancel _)
        rw [h1, map_one]; rfl
    refine ⟨{
      toLinearEquiv := LinearEquiv.ofBijective toLin hbij
      isIntertwining' := fun n => by
        apply LinearMap.ext
        intro f
        change f.1.1 (q.out⁻¹ * n.1) =
          ψ ⟨(conjNormalHom N q.out n).1, le_inertiaSubgroup N θ (conjNormalHom N q.out n).2⟩
            (f.1.1 q.out⁻¹)
        have hconj := f.1.2 ⟨(conjNormalHom N q.out n).1,
          le_inertiaSubgroup N θ (conjNormalHom N q.out n).2⟩ q.out⁻¹
        have hmul : (conjNormalHom N q.out n).1 * q.out⁻¹ = q.out⁻¹ * n.1 := by
          simp [mul_assoc]
        rw [hmul] at hconj
        exact hconj
    }⟩
  have hvanish : ∀ (φ : IntertwiningMap (Ind.comp T.subtype) ψ) (q : G ⧸ T),
      q ≠ QuotientGroup.mk (1 : G) → ∀ f ∈ (Vq q).toSubmodule, φ f = 0 := by
    intro φ q hq
    obtain ⟨eVq⟩ := hVq_equiv q
    let ψN : Representation ℂ N U := ψ.comp (Subgroup.inclusion (le_inertiaSubgroup N θ))
    let φU : IntertwiningMap (conjRep N ψN q.out) ψN := {
      toLinearMap := φ.toLinearMap.comp ((Vq q).toSubmodule.subtype.comp eVq.symm.toLinearEquiv.toLinearMap)
      isIntertwining' := fun n => by
        apply LinearMap.ext
        intro u
        have h1 : eVq.symm.toLinearEquiv (conjRep N ψN q.out n u) =
            (Vq q).toRepresentation n (eVq.symm.toLinearEquiv u) :=
          IntertwiningMap.isIntertwining (conjRep N ψN q.out) (Vq q).toRepresentation
            eVq.symm.toIntertwiningMap n u
        have h2 := IntertwiningMap.isIntertwining (Ind.comp T.subtype) ψ φ
          ⟨n.1, le_inertiaSubgroup N θ n.2⟩ (eVq.symm.toLinearEquiv u).1
        change φ.toLinearMap (eVq.symm.toLinearEquiv (conjRep N ψN q.out n u)).1 =
          ψN n (φ.toLinearMap (eVq.symm.toLinearEquiv u).1)
        rw [h1]; exact h2
    }
    have hφU0 : φU = 0 := by
      refine intertwining_eq_zero_of_disjoint_irred ?_ φU
      intro S' hS'irr K hKirr ⟨eS'K⟩
      let S'' : Subrepresentation (ψ.comp NT.subtype) := {
        toSubmodule := S'.toSubmodule
        apply_mem_toSubmodule := fun m u hu => by
          obtain ⟨n, hn⟩ := conjNormalHom_surjective N q.out (eN m)
          have h1 := S'.apply_mem_toSubmodule n hu
          change ψ ((Subgroup.inclusion (le_inertiaSubgroup N θ)) (conjNormalHom N q.out n)) u ∈ S'.toSubmodule at h1
          have hEq : (Subgroup.inclusion (le_inertiaSubgroup N θ)) (conjNormalHom N q.out n) = NT.subtype m :=
            Subtype.ext (show (conjNormalHom N q.out n).1 = m.1.1 from congrArg Subtype.val hn)
          rwa [hEq] at h1
      }
      have hS''irr : S''.toRepresentation.IsIrreducible := by
        let iso : Subrepresentation S''.toRepresentation ≃o Subrepresentation S'.toRepresentation := {
          toFun := fun A => {
            toSubmodule := A.toSubmodule
            apply_mem_toSubmodule := fun n u hu =>
              A.apply_mem_toSubmodule (eN.symm (conjNormalHom N q.out n)) hu
          }
          invFun := fun A => {
            toSubmodule := A.toSubmodule
            apply_mem_toSubmodule := fun m u hu => by
              obtain ⟨n, hn⟩ := conjNormalHom_surjective N q.out (eN m)
              have h1 := A.apply_mem_toSubmodule n hu
              have hEq : (Subgroup.inclusion (le_inertiaSubgroup N θ)) (conjNormalHom N q.out n) = NT.subtype m :=
                Subtype.ext (show (conjNormalHom N q.out n).1 = m.1.1 from congrArg Subtype.val hn)
              have h2 : S'.toRepresentation n u = S''.toRepresentation m u :=
                Subtype.ext (by
                  change ψ ((Subgroup.inclusion (le_inertiaSubgroup N θ)) (conjNormalHom N q.out n)) u.1 =
                    ψ (NT.subtype m) u.1
                  rw [hEq])
              rwa [h2] at h1
          }
          left_inv := fun A => by ext; rfl
          right_inv := fun A => by ext; rfl
          map_rel_iff' := fun {_ _} => Iff.rfl
        }
        exact iso.isSimpleOrder_iff.mpr hS'irr
      obtain ⟨eS''⟩ := hψ_all_θ S'' hS''irr
      let eθ_q_S' : (conjRep N θ q.out).Equiv S'.toRepresentation := {
        toLinearEquiv := eS''.toLinearEquiv
        isIntertwining' := fun n => by
          apply LinearMap.ext; intro w
          exact IntertwiningMap.isIntertwining θNT S''.toRepresentation eS''.toIntertwiningMap
            (eN.symm (conjNormalHom N q.out n)) w
      }
      let K' : Subrepresentation (ψ.comp NT.subtype) := {
        toSubmodule := K.toSubmodule
        apply_mem_toSubmodule := fun m u hu => K.apply_mem_toSubmodule (eN m) hu
      }
      have hK'irr : K'.toRepresentation.IsIrreducible := by
        let iso : Subrepresentation K'.toRepresentation ≃o Subrepresentation K.toRepresentation := {
          toFun := fun A => {
            toSubmodule := A.toSubmodule
            apply_mem_toSubmodule := fun n u hu => A.apply_mem_toSubmodule (eN.symm n) hu
          }
          invFun := fun A => {
            toSubmodule := A.toSubmodule
            apply_mem_toSubmodule := fun m u hu => A.apply_mem_toSubmodule (eN m) hu
          }
          left_inv := fun A => by ext; rfl
          right_inv := fun A => by ext; rfl
          map_rel_iff' := fun {_ _} => Iff.rfl
        }
        exact iso.isSimpleOrder_iff.mpr hKirr
      obtain ⟨eK'⟩ := hψ_all_θ K' hK'irr
      let eθK : θ.Equiv K.toRepresentation := {
        toLinearEquiv := eK'.toLinearEquiv
        isIntertwining' := fun n => by
          apply LinearMap.ext; intro w
          exact IntertwiningMap.isIntertwining θNT K'.toRepresentation eK'.toIntertwiningMap
            (eN.symm n) w
      }
      have hθ_equiv_q : Nonempty (θ.Equiv (conjRep N θ q.out)) :=
        ⟨(eθK.trans eS'K.symm).trans eθ_q_S'.symm⟩
      have hqT : q.out ∈ T := hθ_equiv_q
      apply hq
      rw [← Quotient.out_eq q]
      apply QuotientGroup.eq.mpr
      simpa using T.inv_mem hqT
    intro f hf
    have h1 := congrArg (fun ξ : IntertwiningMap (conjRep N ψN q.out) ψN =>
      ξ (eVq.toLinearEquiv ⟨f, hf⟩)) hφU0
    simpa [φU] using h1
  let _ : Fintype (G ⧸ T) := Fintype.ofFinite (G ⧸ T)
  let V1 : Subrepresentation (Ind.comp T.subtype) := {
    toSubmodule := (Vq (QuotientGroup.mk (1 : G))).toSubmodule
    apply_mem_toSubmodule := fun t f hf g hg => by
      change f.1 (g * t.1) = 0
      apply hf (g * t.1)
      intro heq
      apply hg
      have h1 : (g * t.1)⁻¹ ∈ T := by
        have := QuotientGroup.eq.mp heq
        simpa using T.inv_mem this
      have hgT : g⁻¹ ∈ T := by
        have : g⁻¹ = t.1 * (g * t.1)⁻¹ := by group
        rw [this]
        exact T.mul_mem t.2 h1
      apply QuotientGroup.eq.mpr
      simpa using T.inv_mem hgT
  }
  let toU : V1.toSubmodule →ₗ[ℂ] U := {
    toFun := fun f => f.1.1 1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hV1_bij : Function.Bijective toU := by
    refine ⟨fun a b hab => ?_, fun u => ?_⟩
    · apply Subtype.ext; apply Subtype.ext; ext g
      by_cases hg : g ∈ T
      · have h1 := a.1.2 ⟨g, hg⟩ 1
        have h2 := b.1.2 ⟨g, hg⟩ 1
        rw [mul_one] at h1 h2
        rw [h1, h2]
        exact congrArg (ψ ⟨g, hg⟩) hab
      · have hne : (QuotientGroup.mk g⁻¹ : G ⧸ T) ≠ QuotientGroup.mk (1 : G) := by
          intro heq
          apply hg
          have := QuotientGroup.eq.mp heq
          simpa using this
        rw [a.2 g hne, b.2 g hne]
    · refine ⟨⟨⟨fun g => if hg : g ∈ T then ψ ⟨g, hg⟩ u else 0, fun t g => by
        dsimp only
        by_cases hg : g ∈ T
        · have htg : t.1 * g ∈ T := T.mul_mem t.2 hg
          rw [dif_pos htg, dif_pos hg]
          have hmul : (⟨t.1 * g, htg⟩ : T) = t * ⟨g, hg⟩ := Subtype.ext rfl
          rw [hmul, map_mul, Module.End.mul_apply]
        · have htg : t.1 * g ∉ T := fun h => hg (by
            have : g = t.1⁻¹ * (t.1 * g) := by group
            rw [this]; exact T.mul_mem (T.inv_mem t.2) h)
          rw [dif_neg htg, dif_neg hg, map_zero]⟩, fun g hne => by
        have hg : g ∉ T := fun h => hne (QuotientGroup.eq.mpr (by simpa using h))
        simp [dif_neg hg]⟩, ?_⟩
      change (if hg : (1 : G) ∈ T then ψ ⟨1, hg⟩ u else 0) = u
      rw [dif_pos T.one_mem]
      have h1 : (⟨1, T.one_mem⟩ : T) = 1 := rfl
      rw [h1, map_one]; rfl
  let eV1 : V1.toRepresentation.Equiv ψ := {
    toLinearEquiv := LinearEquiv.ofBijective toU hV1_bij
    isIntertwining' := fun t => by
      apply LinearMap.ext; intro f
      change f.1.1 (1 * t.1) = ψ t (f.1.1 1)
      rw [one_mul, ← mul_one t.1, f.1.2 t 1]
  }
  let resMap : IntertwiningMap (Ind.comp T.subtype) ψ →ₗ[ℂ] IntertwiningMap ψ ψ := {
    toFun := fun φ => {
      toLinearMap := φ.toLinearMap.comp (V1.toSubmodule.subtype.comp eV1.symm.toLinearEquiv.toLinearMap)
      isIntertwining' := fun t => by
        apply LinearMap.ext; intro u
        have h1 : (eV1.symm.toLinearEquiv (ψ t u)) = V1.toRepresentation t (eV1.symm.toLinearEquiv u) :=
          IntertwiningMap.isIntertwining ψ V1.toRepresentation eV1.symm.toIntertwiningMap t u
        have h2 := IntertwiningMap.isIntertwining (Ind.comp T.subtype) ψ φ t (eV1.symm.toLinearEquiv u).1
        change φ.toLinearMap (eV1.symm.toLinearEquiv (ψ t u)).1 =
          ψ t (φ.toLinearMap (eV1.symm.toLinearEquiv u).1)
        rw [h1]; exact h2
    }
    map_add' := fun _ _ => by apply IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl
    map_smul' := fun _ _ => by apply IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl
  }
  have hres_inj : Function.Injective resMap := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ0
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    let proj : (G ⧸ T) → CoindV T ψ := fun q =>
      ⟨fun g => if (QuotientGroup.mk g⁻¹ : G ⧸ T) = q then f.1 g else 0, fun t g => by
        dsimp only
        rw [hq_inv_T t g]
        split_ifs
        · exact f.2 t g
        · simp⟩
    have hf_sum : f = ∑ q : G ⧸ T, proj q := by
      apply Subtype.ext; ext g
      have heval : (∑ q : G ⧸ T, proj q).1 g = ∑ q : G ⧸ T, (proj q).1 g := by
        let evg : CoindV T ψ →ₗ[ℂ] U :=
          { toFun := fun h => h.1 g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact map_sum evg _ _
      rw [heval]
      simp [proj]
    rw [hf_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q = QuotientGroup.mk (1 : G)
    · subst hq
      have hmem1 : proj (QuotientGroup.mk (1 : G)) ∈ V1.toSubmodule := fun g hg => if_neg hg
      let u := eV1.toLinearEquiv ⟨proj (QuotientGroup.mk (1 : G)), hmem1⟩
      have hu := congrArg (fun ξ : IntertwiningMap ψ ψ => ξ u) hφ0
      simpa [resMap, u] using hu
    · exact hvanish φ q hq (proj q) (fun g hg => if_neg hg)
  have hle1 : finrank ℂ (IntertwiningMap (Ind.comp T.subtype) ψ) ≤ 1 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
    have : ψ.IsIrreducible := hψ
    rwa [Representation.IsIrreducible.finrank_intertwiningMap_self ψ] at hle
  have hpos : 0 < finrank ℂ (IntertwiningMap (Ind.comp T.subtype) ψ) := by
    rw [← hfin_eq]
    have hVpos : 0 < finrank ℂ (CoindV T ψ) := by
      rw [finrank_coindV]
      change 0 < Nat.card (G ⧸ T) * finrank ℂ U
      exact Nat.mul_pos Nat.card_pos (finrank_pos_of_isIrreducible hψ)
    have hnt : Nontrivial (CoindV T ψ) := (Module.finrank_pos_iff (R := ℂ)).mp hVpos
    obtain ⟨f, hf⟩ := exists_ne (0 : CoindV T ψ)
    have h1ne : (1 : IntertwiningMap Ind Ind) ≠ 0 := fun h0 =>
      hf (by simpa using congrArg (fun ξ : IntertwiningMap Ind Ind => ξ f) h0)
    let emb : ℂ →ₗ[ℂ] IntertwiningMap Ind Ind := {
      toFun := fun c => c • (1 : IntertwiningMap Ind Ind)
      map_add' := fun a b => add_smul a b 1
      map_smul' := fun a b => by simp [smul_smul]
    }
    have hinj : Function.Injective emb := fun a b hab => by
      have hex_g : ∃ g : G, f.1 g ≠ 0 := by
        by_contra hall; push Not at hall
        exact hf (Subtype.ext (funext hall))
      obtain ⟨g, hfg⟩ := hex_g
      have hfeq := congrArg (fun ξ : IntertwiningMap Ind Ind => (ξ f).1 g) hab
      change a • f.1 g = b • f.1 g at hfeq
      have hsub : (a - b) • f.1 g = 0 := by rw [sub_smul, hfeq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hfg)
    have h1le := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at h1le
    omega
  omega

end CoinductionAndCliffordTwo

section CdCorollaries

lemma exists_dvd_mem_cd_of_normal {G W : Type} [Group G] [Finite G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) (hθ : θ.IsIrreducible) :
    ∃ d ∈ cd G, (inertiaSubgroup N θ).index * finrank ℂ W ∣ d := by
  obtain ⟨V, _, _, _, ρ, hρ, S₀, hS₀⟩ := exists_irred_lying_over N θ hθ
  obtain ⟨_, _, m, _, _, _, hVdim⟩ := clifford_one ρ hρ N θ hθ S₀ hS₀
  refine ⟨finrank ℂ V, ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩, ?_⟩
  rw [hVdim]
  refine ⟨m, ?_⟩
  ring

lemma exists_dvd_mem_cd_of_normal_deg {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {d : ℕ} (hd : d ∈ cd N) :
    ∃ d' ∈ cd G, d ∣ d' := by
  obtain ⟨W, _, _, _, θ, hθ, rfl⟩ := hd
  obtain ⟨d', hd', hdvd⟩ := exists_dvd_mem_cd_of_normal N θ hθ
  exact ⟨d', hd', dvd_trans (dvd_mul_left _ _) hdvd⟩

lemma exists_dvd_mem_cd_of_linChar {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (χ : N →* ℂˣ) :
    ∃ d ∈ cd G, (inertiaSubgroup N (repOfLinChar χ)).index ∣ d := by
  obtain ⟨d, hd, hdvd⟩ := exists_dvd_mem_cd_of_normal N (repOfLinChar χ) (repOfLinChar_isIrreducible χ)
  rw [Module.finrank_self, mul_one] at hdvd
  exact ⟨d, hd, hdvd⟩

lemma gallagher_clifford_cd {G W : Type} [Group G] [Finite G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : Subgroup G) [N.Normal] (θ : Representation ℂ N W) (hθ : θ.IsIrreducible)
    (θ_ext : Representation ℂ (inertiaSubgroup N θ) W)
    (hext : ∀ n : N, θ_ext ⟨n.1, le_inertiaSubgroup N θ n.2⟩ = θ n) :
    ∀ d ∈ cd ((inertiaSubgroup N θ) ⧸ N.subgroupOf (inertiaSubgroup N θ)),
      (inertiaSubgroup N θ).index * finrank ℂ W * d ∈ cd G := by
  let T := inertiaSubgroup N θ
  let NT := N.subgroupOf T
  have hNT_norm : NT.Normal := Subgroup.normal_subgroupOf
  let eN : NT ≃* N := Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup N θ)
  intro d ⟨U, _, _, _, σ, hσ, hUdim⟩
  have hres_irr : Representation.IsIrreducible (θ_ext.comp NT.subtype : Representation ℂ NT W) := by
    have hEq : θ_ext.comp NT.subtype = θ.comp eN.toMonoidHom := by
      ext m w
      exact congrArg (fun f : W →ₗ[ℂ] W => f w) (hext (eN m))
    rw [hEq]
    let iso : Subrepresentation (θ.comp eN.toMonoidHom) ≃o Subrepresentation θ := {
      toFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun n w hw => by
          obtain ⟨m, rfl⟩ := eN.surjective n
          exact S.apply_mem_toSubmodule m hw
      }
      invFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun m w hw => S.apply_mem_toSubmodule (eN m) hw
      }
      left_inv := fun S => by ext; rfl
      right_inv := fun S => by ext; rfl
      map_rel_iff' := fun {_ _} => Iff.rfl
    }
    exact iso.isSimpleOrder_iff.mpr hθ
  let ψ : Representation ℂ T (TensorProduct ℂ W U) :=
    Representation.tprod θ_ext (σ.comp (QuotientGroup.mk' NT))
  have hψ_irr : ψ.IsIrreducible := gallagher_irred NT θ_ext σ hres_irr hσ
  have hU_nt : Nontrivial U := (Module.finrank_pos_iff (R := ℂ)).mp (finrank_pos_of_isIrreducible hσ)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  obtain ⟨α, hα⟩ : ∃ α : Module.Dual ℂ U, α u₀ = 1 := by
    let bU := Module.finBasis ℂ U
    have hex : ∃ i, bU.repr u₀ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu₀
      rw [← bU.sum_repr u₀]
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_smul]
    obtain ⟨i, hi⟩ := hex
    exact ⟨(bU.repr u₀ i)⁻¹ • bU.coord i, by
      change (bU.repr u₀ i)⁻¹ * bU.repr u₀ i = 1
      exact inv_mul_cancel₀ hi⟩
  let emb : W →ₗ[ℂ] TensorProduct ℂ W U := (TensorProduct.mk ℂ W U).flip u₀
  have hemb_inj : Function.Injective emb := fun w₁ w₂ h => by
    have h1 := congrArg (fun z => (TensorProduct.rid ℂ W) (LinearMap.lTensor W α z)) h
    simpa [emb, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hα] using h1
  let S₀ : Subrepresentation (ψ.comp NT.subtype) := {
    toSubmodule := LinearMap.range emb
    apply_mem_toSubmodule := fun m z hz => by
      obtain ⟨w, rfl⟩ := hz
      refine ⟨θ (eN m) w, ?_⟩
      change θ (eN m) w ⊗ₜ[ℂ] u₀ = TensorProduct.map (θ_ext m.1) (σ (QuotientGroup.mk' NT m.1)) (w ⊗ₜ[ℂ] u₀)
      rw [TensorProduct.map_tmul, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff m.1).mpr m.2, map_one, Module.End.one_apply]
      have hm : θ_ext m.1 = θ (eN m) := hext (eN m)
      rw [hm]
  }
  let eS₀ : Representation.Equiv (θ.comp eN.toMonoidHom : Representation ℂ NT W) S₀.toRepresentation := {
    toLinearEquiv := LinearEquiv.ofBijective (LinearMap.rangeRestrict emb)
      ⟨fun a b hab => hemb_inj (congrArg Subtype.val hab), fun ⟨_, w, rfl⟩ => ⟨w, rfl⟩⟩
    isIntertwining' := fun m => by
      apply LinearMap.ext; intro w; apply Subtype.ext
      change θ (eN m) w ⊗ₜ[ℂ] u₀ = TensorProduct.map (θ_ext m.1) (σ (QuotientGroup.mk' NT m.1)) (w ⊗ₜ[ℂ] u₀)
      rw [TensorProduct.map_tmul, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff m.1).mpr m.2, map_one, Module.End.one_apply]
      have hm : θ_ext m.1 = θ (eN m) := hext (eN m)
      rw [hm]
  }
  have hInd_irr : (coindRep T ψ).IsIrreducible := clifford_two N θ hθ ψ hψ_irr ⟨S₀, ⟨eS₀⟩⟩
  refine ⟨CoindV T ψ, inferInstance, inferInstance, inferInstance, coindRep T ψ, hInd_irr, ?_⟩
  rw [finrank_coindV, Module.finrank_tensorProduct, hUdim, mul_assoc]

end CdCorollaries

section BezoutExtension

lemma bezout_extend {G W : Type} [Group G] [Finite G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {q : ℕ} [hq : Fact q.Prime]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup q Q)
    (θ : Representation ℂ Q W) (hθ : θ.IsIrreducible) (hWdim : finrank ℂ W = q)
    {m : ℕ} (_hm : 0 < m) (hqm : ¬ q ∣ m)
    (ψ : Representation ℂ (inertiaSubgroup Q θ) (Fin m → W))
    (hψQ : ∀ (x : Q) (f : Fin m → W) (i : Fin m),
      ψ ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ f i = θ x (f i)) :
    ∃ θ_ext : Representation ℂ (inertiaSubgroup Q θ) W,
      ∀ x : Q, θ_ext ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ = θ x := by
  let T := inertiaSubgroup Q θ
  have hWnt : Nontrivial W := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hWdim]; exact hq.out.pos)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hP0 : ∀ t : T, ∃ e : W ≃ₗ[ℂ] W, ∀ x : Q,
      e.toLinearMap ∘ₗ θ x = θ (conjNormalHom Q t.1⁻¹ x) ∘ₗ e.toLinearMap := by
    intro t
    obtain ⟨et⟩ := t.2
    refine ⟨et.symm.toLinearEquiv, fun x => ?_⟩
    apply LinearMap.ext; intro w
    have hcomm := IntertwiningMap.isIntertwining (conjRep Q θ t.1) θ
      et.symm.toIntertwiningMap (conjNormalHom Q t.1⁻¹ x) w
    have hsimp : conjNormalHom Q t.1 (conjNormalHom Q t.1⁻¹ x) = x := by
      apply Subtype.ext; simp [mul_assoc]
    change et.symm.toLinearEquiv (θ (conjNormalHom Q t.1 (conjNormalHom Q t.1⁻¹ x)) w) =
      θ (conjNormalHom Q t.1⁻¹ x) (et.symm.toLinearEquiv w) at hcomm
    rwa [hsimp] at hcomm
  let P0 : T → (W ≃ₗ[ℂ] W) := fun t => Classical.choose (hP0 t)
  have hP0_conj : ∀ (t : T) (x : Q),
      (P0 t).toLinearMap ∘ₗ θ x = θ (conjNormalHom Q t.1⁻¹ x) ∘ₗ (P0 t).toLinearMap :=
    fun t => Classical.choose_spec (hP0 t)
  have hdet_ne : ∀ t : T, LinearMap.det (P0 t).toLinearMap ≠ 0 := fun t => by
    have h1 : LinearMap.det (P0 t).toLinearMap * LinearMap.det (P0 t).symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (P0 t).toLinearMap ∘ₗ (P0 t).symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro w; simp
      rw [hcomp, LinearMap.det_id]
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hα_ex : ∀ t : T, ∃ α : ℂ, α ^ q = LinearMap.det (P0 t).toLinearMap := fun t =>
    IsAlgClosed.exists_pow_nat_eq (LinearMap.det (P0 t).toLinearMap) hq.out.pos
  let α : T → ℂ := fun t => Classical.choose (hα_ex t)
  have hα_pow : ∀ t : T, α t ^ q = LinearMap.det (P0 t).toLinearMap :=
    fun t => Classical.choose_spec (hα_ex t)
  have hα_ne : ∀ t : T, α t ≠ 0 := fun t h0 => by
    have := hα_pow t
    rw [h0, zero_pow hq.out.ne_zero] at this
    exact hdet_ne t this.symm
  let P1 : T → (W →ₗ[ℂ] W) := fun t => (α t)⁻¹ • (P0 t).toLinearMap
  let P1_inv : T → (W →ₗ[ℂ] W) := fun t => α t • (P0 t).symm.toLinearMap
  have hP1_left : ∀ t : T, P1_inv t ∘ₗ P1 t = LinearMap.id := fun t => by
    apply LinearMap.ext; intro w
    simp [P1, P1_inv, smul_smul, mul_inv_cancel₀ (hα_ne t)]
  have hP1_right : ∀ t : T, P1 t ∘ₗ P1_inv t = LinearMap.id := fun t => by
    apply LinearMap.ext; intro w
    simp [P1, P1_inv, smul_smul, inv_mul_cancel₀ (hα_ne t)]
  have hP1_det : ∀ t : T, LinearMap.det (P1 t) = 1 := fun t => by
    dsimp [P1]
    rw [LinearMap.det_smul, hWdim, inv_pow, hα_pow t, inv_mul_cancel₀ (hdet_ne t)]
  have hP1_conj : ∀ (t : T) (x : Q),
      P1 t ∘ₗ θ x = θ (conjNormalHom Q t.1⁻¹ x) ∘ₗ P1 t := fun t x => by
    apply LinearMap.ext; intro w
    have h := congrArg (fun f : W →ₗ[ℂ] W => f w) (hP0_conj t x)
    simp only [P1, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    exact congrArg ((α t)⁻¹ • ·) h
  have hP1_inv_conj : ∀ (t : T) (x : Q),
      P1_inv t ∘ₗ θ (conjNormalHom Q t.1⁻¹ x) = θ x ∘ₗ P1_inv t := fun t x => by
    calc P1_inv t ∘ₗ θ (conjNormalHom Q t.1⁻¹ x)
        = (P1_inv t ∘ₗ θ (conjNormalHom Q t.1⁻¹ x)) ∘ₗ (P1 t ∘ₗ P1_inv t) := by
            rw [hP1_right, LinearMap.comp_id]
      _ = P1_inv t ∘ₗ (θ (conjNormalHom Q t.1⁻¹ x) ∘ₗ P1 t) ∘ₗ P1_inv t := by
            simp [LinearMap.comp_assoc]
      _ = P1_inv t ∘ₗ (P1 t ∘ₗ θ x) ∘ₗ P1_inv t := by rw [← hP1_conj t x]
      _ = (P1_inv t ∘ₗ P1 t) ∘ₗ θ x ∘ₗ P1_inv t := by simp [LinearMap.comp_assoc]
      _ = θ x ∘ₗ P1_inv t := by rw [hP1_left, LinearMap.id_comp]
  have hP1_ne0 : ∀ t : T, P1 t w₀ ≠ 0 := fun t h0 => by
    have h1 := congrArg (P1_inv t) h0
    have h2 := congrArg (fun f : W →ₗ[ℂ] W => f w₀) (hP1_left t)
    rw [map_zero] at h1
    exact hw₀ (h2.symm.trans h1)
  have hschur : ∀ f : W →ₗ[ℂ] W, (∀ x : Q, f ∘ₗ θ x = θ x ∘ₗ f) → ∃ c : ℂ, f = c • LinearMap.id := by
    intro f hf
    let f_int : IntertwiningMap θ θ := ⟨f, hf⟩
    have : θ.IsIrreducible := hθ
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := θ)).2 f_int
    refine ⟨c, ?_⟩
    have h1 : (1 : IntertwiningMap θ θ).toLinearMap = LinearMap.id := rfl
    have := congrArg IntertwiningMap.toLinearMap hc
    simpa [f_int, Algebra.algebraMap_eq_smul_one, h1] using this.symm
  have hc_ex : ∀ s t : T, ∃ c : ℂ, P1 s ∘ₗ P1 t = c • P1 (s * t) := fun s t => by
    have hcomm : ∀ x : Q, (P1_inv (s * t) ∘ₗ P1 s ∘ₗ P1 t) ∘ₗ θ x =
        θ x ∘ₗ (P1_inv (s * t) ∘ₗ P1 s ∘ₗ P1 t) := fun x => by
      have hmul_conj : conjNormalHom Q s.1⁻¹ (conjNormalHom Q t.1⁻¹ x) =
          conjNormalHom Q (s * t).1⁻¹ x := by
        apply Subtype.ext; simp [mul_assoc]
      calc (P1_inv (s * t) ∘ₗ P1 s ∘ₗ P1 t) ∘ₗ θ x
          = P1_inv (s * t) ∘ₗ P1 s ∘ₗ (P1 t ∘ₗ θ x) := by simp [LinearMap.comp_assoc]
        _ = P1_inv (s * t) ∘ₗ (P1 s ∘ₗ θ (conjNormalHom Q t.1⁻¹ x)) ∘ₗ P1 t := by
            rw [hP1_conj t x]; simp [LinearMap.comp_assoc]
        _ = (P1_inv (s * t) ∘ₗ θ (conjNormalHom Q (s * t).1⁻¹ x)) ∘ₗ P1 s ∘ₗ P1 t := by
            rw [hP1_conj s, hmul_conj]; simp [LinearMap.comp_assoc]
        _ = θ x ∘ₗ (P1_inv (s * t) ∘ₗ P1 s ∘ₗ P1 t) := by
            rw [hP1_inv_conj (s * t) x]; simp [LinearMap.comp_assoc]
    obtain ⟨c, hc⟩ := hschur _ hcomm
    refine ⟨c, ?_⟩
    calc P1 s ∘ₗ P1 t = (P1 (s * t) ∘ₗ P1_inv (s * t)) ∘ₗ P1 s ∘ₗ P1 t := by
            rw [hP1_right, LinearMap.id_comp]
      _ = P1 (s * t) ∘ₗ (P1_inv (s * t) ∘ₗ P1 s ∘ₗ P1 t) := by simp [LinearMap.comp_assoc]
      _ = P1 (s * t) ∘ₗ (c • LinearMap.id) := by rw [hc]
      _ = c • P1 (s * t) := by ext w; simp
  let c_val : T → T → ℂ := fun s t => Classical.choose (hc_ex s t)
  have hc_spec : ∀ s t : T, P1 s ∘ₗ P1 t = c_val s t • P1 (s * t) :=
    fun s t => Classical.choose_spec (hc_ex s t)
  have hc_pow_q : ∀ s t : T, c_val s t ^ q = 1 := fun s t => by
    have hdet := congrArg LinearMap.det (hc_spec s t)
    rw [LinearMap.det_comp, hP1_det s, hP1_det t, mul_one, LinearMap.det_smul, hWdim,
      hP1_det (s * t), mul_one] at hdet
    exact hdet.symm
  have hc_ne : ∀ s t : T, c_val s t ≠ 0 := fun s t h0 => by
    have := hc_pow_q s t
    rw [h0, zero_pow hq.out.ne_zero] at this
    exact zero_ne_one this
  let cU : T → T → ℂˣ := fun s t => Units.mk0 (c_val s t) (hc_ne s t)
  have hcU_pow_q : ∀ s t : T, cU s t ^ q = 1 := fun s t => Units.ext (by
    simpa [cU] using hc_pow_q s t)
  have hR_ex : ∀ (t : T) (i j : Fin m), ∃ r : ℂ,
      ∀ w : W, P1_inv t (ψ t (Pi.single j w) i) = r • w := fun t i j => by
    let block : W →ₗ[ℂ] W := {
      toFun := fun w => P1_inv t (ψ t (Pi.single j w) i)
      map_add' := fun a b => by rw [Pi.single_add, map_add, Pi.add_apply, map_add]
      map_smul' := fun r a => by rw [Pi.single_smul, map_smul, Pi.smul_apply, map_smul]; rfl
    }
    have hcomm : ∀ x : Q, block ∘ₗ θ x = θ x ∘ₗ block := fun x => by
      apply LinearMap.ext; intro w
      change P1_inv t (ψ t (Pi.single j (θ x w)) i) = θ x (P1_inv t (ψ t (Pi.single j w) i))
      have hsingle : Pi.single j (θ x w) =
          ψ ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ (Pi.single j w) := by
        ext k
        rw [hψQ x (Pi.single j w) k]
        by_cases hk : k = j
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [hsingle, ← Module.End.mul_apply, ← map_mul]
      have hconj_eq : t * (⟨x.1, le_inertiaSubgroup Q θ x.2⟩ : T) =
          ⟨(conjNormalHom Q t.1⁻¹ x).1, le_inertiaSubgroup Q θ (conjNormalHom Q t.1⁻¹ x).2⟩ * t := by
        apply Subtype.ext; simp [mul_assoc]
      rw [hconj_eq, map_mul, Module.End.mul_apply, hψQ (conjNormalHom Q t.1⁻¹ x)]
      exact congrArg (fun f : W →ₗ[ℂ] W => f (ψ t (Pi.single j w) i)) (hP1_inv_conj t x)
    obtain ⟨r, hr⟩ := hschur block hcomm
    refine ⟨r, fun w => congrArg (fun f : W →ₗ[ℂ] W => f w) hr⟩
  let R : T → Matrix (Fin m) (Fin m) ℂ := fun t i j => Classical.choose (hR_ex t i j)
  have hR_spec : ∀ (t : T) (i j : Fin m) (w : W),
      ψ t (Pi.single j w) i = R t i j • P1 t w := fun t i j w => by
    have h := Classical.choose_spec (hR_ex t i j) w
    have h1 := congrArg (P1 t) h
    have h2 := congrArg (fun f : W →ₗ[ℂ] W => f (ψ t (Pi.single j w) i)) (hP1_right t)
    simpa [R, map_smul] using h2.symm.trans h1
  have hψ_R : ∀ (t : T) (f : Fin m → W) (i : Fin m),
      ψ t f i = ∑ j : Fin m, R t i j • P1 t (f j) := fun t f i => by
    have hf : f = ∑ j : Fin m, Pi.single j (f j) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hR_spec t i j (f j)
  have hR_mul : ∀ s t : T, R (s * t) = c_val s t • (R s * R t) := fun s t => by
    ext i k
    have h1 : ψ (s * t) (Pi.single k w₀) i = R (s * t) i k • P1 (s * t) w₀ :=
      hR_spec (s * t) i k w₀
    have h2 : ψ (s * t) (Pi.single k w₀) i =
        (c_val s t * (R s * R t) i k) • P1 (s * t) w₀ := by
      rw [map_mul, Module.End.mul_apply, hψ_R s]
      have hterm : ∀ j : Fin m, R s i j • P1 s (ψ t (Pi.single k w₀) j) =
          (c_val s t * (R s i j * R t j k)) • P1 (s * t) w₀ := fun j => by
        rw [hR_spec t j k w₀, map_smul, smul_smul]
        have hPst : P1 s (P1 t w₀) = c_val s t • P1 (s * t) w₀ :=
          congrArg (fun f : W →ₗ[ℂ] W => f w₀) (hc_spec s t)
        rw [hPst, smul_smul]
        congr 1; ring
      simp_rw [hterm, ← Finset.sum_smul]
      congr 1
      rw [Matrix.mul_apply, Finset.mul_sum]
    have hsub : (R (s * t) i k - c_val s t * (R s * R t) i k) • P1 (s * t) w₀ = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hP1_ne0 (s * t)))
  have hR1_eq : ∃ l1 : ℂ, l1 ≠ 0 ∧ R 1 = l1 • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have hcomm : ∀ x : Q, P1 1 ∘ₗ θ x = θ x ∘ₗ P1 1 := fun x => by
      have := hP1_conj 1 x
      simpa [conjNormalHom_one] using this
    obtain ⟨μ1, hμ1⟩ := hschur (P1 1) hcomm
    have hμ1_ne : μ1 ≠ 0 := fun h0 => hP1_ne0 1 (by simp [hμ1, h0])
    refine ⟨μ1⁻¹, inv_ne_zero hμ1_ne, ?_⟩
    ext i j
    have h1 := hR_spec 1 i j w₀
    rw [map_one, Module.End.one_apply, hμ1, LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h1
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1 ⊢
      have hsub : (1 - R 1 i i * μ1) • w₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      have hmul1 : R 1 i i * μ1 = 1 := (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀)).symm
      exact (mul_right_cancel₀ hμ1_ne (hmul1.trans (inv_mul_cancel₀ hμ1_ne).symm))
    · simp only [Pi.single_eq_of_ne hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] at h1 ⊢
      have h0 : R 1 i j * μ1 = 0 := (smul_eq_zero.mp h1.symm).resolve_right hw₀
      exact (mul_eq_zero.mp h0).resolve_right hμ1_ne
  have hdetR_ne : ∀ t : T, (R t).det ≠ 0 := fun t => by
    obtain ⟨l1, hl1_ne, hR1⟩ := hR1_eq
    have hmul := hR_mul t t⁻¹
    rw [mul_inv_cancel, hR1] at hmul
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_one, Matrix.det_mul, Fintype.card_fin,
      mul_one] at hdet
    intro h0
    rw [h0, zero_mul, mul_zero] at hdet
    exact pow_ne_zero m hl1_ne hdet
  let δU : T → ℂˣ := fun t => Units.mk0 (R t).det (hdetR_ne t)
  have hδU_mul : ∀ s t : T, δU (s * t) = cU s t ^ m * δU s * δU t := fun s t => by
    apply Units.ext
    change (R (s * t)).det = c_val s t ^ m * (R s).det * (R t).det
    rw [hR_mul s t, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin, mul_assoc]
  have hμQ_ex : ∀ x : Q, ∃ μ : ℂ, P1 ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ = μ • θ x := fun x => by
    let xT : T := ⟨x.1, le_inertiaSubgroup Q θ x.2⟩
    have hcomm : ∀ y : Q, (θ x⁻¹ ∘ₗ P1 xT) ∘ₗ θ y = θ y ∘ₗ (θ x⁻¹ ∘ₗ P1 xT) := fun y => by
      have hconj : x⁻¹ * conjNormalHom Q xT.1⁻¹ y = y * x⁻¹ := by
        apply Subtype.ext; simp [xT, mul_assoc]
      calc (θ x⁻¹ ∘ₗ P1 xT) ∘ₗ θ y = θ x⁻¹ ∘ₗ (P1 xT ∘ₗ θ y) := by simp [LinearMap.comp_assoc]
        _ = (θ x⁻¹ ∘ₗ θ (conjNormalHom Q xT.1⁻¹ y)) ∘ₗ P1 xT := by
            rw [hP1_conj xT y]; simp [LinearMap.comp_assoc]
        _ = θ (x⁻¹ * conjNormalHom Q xT.1⁻¹ y) ∘ₗ P1 xT := by
            change (θ x⁻¹ * θ (conjNormalHom Q xT.1⁻¹ y)) ∘ₗ P1 xT = _
            rw [← map_mul]
        _ = θ (y * x⁻¹) ∘ₗ P1 xT := by rw [hconj]
        _ = θ y ∘ₗ (θ x⁻¹ ∘ₗ P1 xT) := by rw [map_mul]; rfl
    obtain ⟨μ, hμ⟩ := hschur _ hcomm
    refine ⟨μ, ?_⟩
    calc P1 xT = (θ x ∘ₗ θ x⁻¹) ∘ₗ P1 xT := by
            have h1 : θ x ∘ₗ θ x⁻¹ = LinearMap.id := by
              change θ x * θ x⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one]
            rw [h1, LinearMap.id_comp]
      _ = θ x ∘ₗ (θ x⁻¹ ∘ₗ P1 xT) := by simp [LinearMap.comp_assoc]
      _ = θ x ∘ₗ (μ • LinearMap.id) := by rw [hμ]
      _ = μ • θ x := by ext w; simp
  let μ_val : Q → ℂ := fun x => Classical.choose (hμQ_ex x)
  have hμ_spec : ∀ x : Q, P1 ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ = μ_val x • θ x :=
    fun x => Classical.choose_spec (hμQ_ex x)
  have hμ_ne : ∀ x : Q, μ_val x ≠ 0 := fun x h0 => by
    have := hμ_spec x
    rw [h0, zero_smul] at this
    exact hP1_ne0 ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ (by simp [this])
  let μU : Q → ℂˣ := fun x => Units.mk0 (μ_val x) (hμ_ne x)
  have hμU_pow : ∀ x : Q, μU x ^ (q * Nat.card Q) = 1 := fun x => by
    apply Units.ext
    change μ_val x ^ (q * Nat.card Q) = 1
    have hdet := congrArg LinearMap.det (hμ_spec x)
    rw [hP1_det, LinearMap.det_smul, hWdim] at hdet
    have hθ_pow : (LinearMap.det (θ x)) ^ Nat.card Q = 1 := by
      let _ : Fintype Q := Fintype.ofFinite Q
      have hdet_pow : (LinearMap.det (θ x)) ^ Nat.card Q = LinearMap.det (θ (x ^ Nat.card Q)) := by
        rw [map_pow]
        induction Nat.card Q with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ]
          change (LinearMap.det (θ x)) ^ k * LinearMap.det (θ x) =
            LinearMap.det ((θ x ^ k) ∘ₗ θ x)
          rw [LinearMap.det_comp, ih]
      rw [hdet_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
      exact LinearMap.det_id
    rw [pow_mul]
    have h1 := congrArg (· ^ Nat.card Q) hdet.symm
    rw [mul_pow, hθ_pow, mul_one, one_pow] at h1
    exact h1
  have hδU_Q : ∀ x : Q, δU ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ = (μU x)⁻¹ ^ m := fun x => by
    let xT : T := ⟨x.1, le_inertiaSubgroup Q θ x.2⟩
    have hRx : R xT = (μ_val x)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      have h1 := hR_spec xT i j w₀
      rw [hψQ x (Pi.single j w₀) i, hμ_spec x, LinearMap.smul_apply, smul_smul] at h1
      have hθw₀ : θ x w₀ ≠ 0 := fun h0 => by
        have := congrArg (θ x⁻¹) h0
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
        exact hw₀ this
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1 ⊢
        have hsub : (1 - R xT i i * μ_val x) • θ x w₀ = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        have hmul1 : R xT i i * μ_val x = 1 :=
          (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hθw₀)).symm
        exact mul_right_cancel₀ (hμ_ne x) (hmul1.trans (inv_mul_cancel₀ (hμ_ne x)).symm)
      · simp only [Pi.single_eq_of_ne hij, map_zero, Matrix.smul_apply, Matrix.one_apply_ne hij,
          smul_eq_mul, mul_zero] at h1 ⊢
        have h0 : R xT i j * μ_val x = 0 := (smul_eq_zero.mp h1.symm).resolve_right hθw₀
        exact (mul_eq_zero.mp h0).resolve_right (hμ_ne x)
    apply Units.ext
    change (R xT).det = (μ_val x)⁻¹ ^ m
    rw [hRx, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hcop : Nat.Coprime m (q * Nat.card Q) := by
    obtain ⟨e, he⟩ := hQ.exists_card_eq
    rw [he, ← pow_succ']
    exact ((hq.out.coprime_iff_not_dvd.mpr hqm).symm).pow_right (e + 1)
  let a : ℤ := Nat.gcdA m (q * Nat.card Q)
  let b : ℤ := Nat.gcdB m (q * Nat.card Q)
  have hbez : (m : ℤ) * a + (q * Nat.card Q : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab m (q * Nat.card Q)
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hθ_mul : ∀ s t : T,
      (((δU s ^ a : ℂˣ) : ℂ) • P1 s) ∘ₗ (((δU t ^ a : ℂˣ) : ℂ) • P1 t) =
      ((δU (s * t) ^ a : ℂˣ) : ℂ) • P1 (s * t) := fun s t => by
    have hcoeff : δU (s * t) ^ a = δU s ^ a * δU t ^ a * cU s t := by
      rw [hδU_mul s t, mul_zpow, mul_zpow, ← zpow_natCast, ← zpow_mul]
      have hc_ma : cU s t ^ ((m : ℤ) * a) = cU s t := by
        have hma : (m : ℤ) * a = 1 - (q * Nat.card Q : ℤ) * b := by linarith
        rw [hma, zpow_sub, zpow_one, zpow_mul, ← Nat.cast_mul, zpow_natCast, pow_mul,
          hcU_pow_q s t, one_pow, one_zpow, inv_one, mul_one]
      rw [hc_ma, mul_assoc, mul_comm (cU s t)]
    rw [hcoeff]
    apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    have hP := congrArg (fun f : W →ₗ[ℂ] W => f w) (hc_spec s t)
    change P1 s (P1 t w) = c_val s t • P1 (s * t) w at hP
    rw [hP, smul_smul]
    congr 1
    push_cast
    change ((δU t : ℂ) ^ a) * ((δU s : ℂ) ^ a) * (cU s t : ℂ) =
      ((δU s : ℂ) ^ a) * ((δU t : ℂ) ^ a) * (cU s t : ℂ)
    ring
  have hθ_Q : ∀ x : Q,
      (((δU ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ ^ a : ℂˣ) : ℂ) •
        P1 ⟨x.1, le_inertiaSubgroup Q θ x.2⟩) = θ x := fun x => by
    rw [hμ_spec x, smul_smul]
    have hcoeff : δU ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ ^ a * μU x = 1 := by
      rw [hδU_Q x, inv_pow, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_mul]
      calc μU x ^ ((m : ℤ) * -a) * μU x
          = μU x ^ ((m : ℤ) * -a) * μU x ^ (1 : ℤ) := by rw [zpow_one]
        _ = μU x ^ ((m : ℤ) * -a + 1) := (zpow_add (μU x) _ _).symm
        _ = μU x ^ ((q * Nat.card Q : ℤ) * b) := by congr 1; linarith
        _ = (μU x ^ (q * Nat.card Q : ℕ)) ^ b := by rw [zpow_mul, ← Nat.cast_mul, zpow_natCast]
        _ = 1 := by rw [hμU_pow x, one_zpow]
    have hval : ((δU ⟨x.1, le_inertiaSubgroup Q θ x.2⟩ ^ a : ℂˣ) : ℂ) * μ_val x = 1 := by
      have := congrArg Units.val hcoeff
      simpa [μU] using this
    rw [hval, one_smul]
  refine ⟨{
    toFun := fun t => ((δU t ^ a : ℂˣ) : ℂ) • P1 t
    map_one' := by
      have h1 := hθ_Q 1
      simpa using h1
    map_mul' := fun s t => (hθ_mul s t).symm
  }, hθ_Q⟩

end BezoutExtension

end Part1B

end ModPart1B

section ModPart3

open Module Representation Part1A Part1B Part2 Part2B Part2C
open scoped commutatorElement

namespace Part3

section Step1

lemma card_lt_of_lt {G : Type} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have hle : Nat.card H ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.le)
  refine lt_of_le_of_ne hle fun heq => h.ne ?_
  exact Subgroup.eq_of_le_of_card_ge h.le heq.ge

lemma card_sup_mul_card_inf_of_normal {G : Type} [Group G] [Finite G]
    (N H : Subgroup G) [N.Normal] :
    Nat.card (N ⊔ H : Subgroup G) * Nat.card (N ⊓ H : Subgroup G) = Nat.card N * Nat.card H := by
  let e := QuotientGroup.quotientInfEquivProdNormalQuotient H N
  have h1 : Nat.card (H ⧸ N.subgroupOf H) = Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) :=
    Nat.card_congr e.toEquiv
  have hNH_sub : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N := by
    let eqv : N ≃ N.subgroupOf (H ⊔ N) := {
      toFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_right x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    exact (Nat.card_congr eqv).symm
  have hHN_sub : Nat.card (N.subgroupOf H) = Nat.card (N ⊓ H : Subgroup G) := by
    let eqv : (N ⊓ H : Subgroup G) ≃ N.subgroupOf H := {
      toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    exact (Nat.card_congr eqv).symm
  have hL1 := Subgroup.card_mul_index (N.subgroupOf H)
  change Nat.card (N.subgroupOf H) * Nat.card (H ⧸ N.subgroupOf H) = Nat.card H at hL1
  have hL2 := Subgroup.card_mul_index (N.subgroupOf (H ⊔ N))
  change Nat.card (N.subgroupOf (H ⊔ N)) * Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) =
    Nat.card (H ⊔ N : Subgroup G) at hL2
  rw [hNH_sub] at hL2
  rw [hHN_sub] at hL1
  rw [sup_comm N H]
  calc Nat.card (H ⊔ N : Subgroup G) * Nat.card (N ⊓ H : Subgroup G)
      = (Nat.card N * Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N))) *
        Nat.card (N ⊓ H : Subgroup G) := by rw [← hL2]
    _ = Nat.card N * (Nat.card (N ⊓ H : Subgroup G) * Nat.card (H ⧸ N.subgroupOf H)) := by
        rw [← h1]; ring
    _ = Nat.card N * Nat.card H := by rw [hL1]

lemma index_subgroupOf_dvd_of_normal {G : Type} [Group G] [Finite G]
    (H K : Subgroup G) [K.Normal] : (H.subgroupOf K).index ∣ H.index := by
  have hcard_inf : Nat.card (H.subgroupOf K) = Nat.card (K ⊓ H : Subgroup G) := by
    let e : (H.subgroupOf K) ≃ (K ⊓ H : Subgroup G) := {
      toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    exact Nat.card_congr e
  have hmul1 := Subgroup.card_mul_index (H.subgroupOf K)
  rw [hcard_inf] at hmul1
  have hmul2 := card_sup_mul_card_inf_of_normal K H
  have hsup_eq : Nat.card H * (H.subgroupOf K).index = Nat.card (K ⊔ H : Subgroup G) := by
    have hpos : 0 < Nat.card (K ⊓ H : Subgroup G) := Nat.card_pos
    have hEq : Nat.card (K ⊓ H : Subgroup G) * (Nat.card H * (H.subgroupOf K).index) =
        Nat.card (K ⊓ H : Subgroup G) * Nat.card (K ⊔ H : Subgroup G) := by
      calc Nat.card (K ⊓ H : Subgroup G) * (Nat.card H * (H.subgroupOf K).index)
          = (Nat.card (K ⊓ H : Subgroup G) * (H.subgroupOf K).index) * Nat.card H := by ring
        _ = Nat.card K * Nat.card H := by rw [hmul1]
        _ = Nat.card (K ⊔ H : Subgroup G) * Nat.card (K ⊓ H : Subgroup G) := hmul2.symm
        _ = Nat.card (K ⊓ H : Subgroup G) * Nat.card (K ⊔ H : Subgroup G) := by ring
    exact Nat.eq_of_mul_eq_mul_left hpos hEq
  refine ⟨(K ⊔ H).index, ?_⟩
  have hG1 := Subgroup.card_mul_index (K ⊔ H)
  have hG2 := Subgroup.card_mul_index H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hEq : Nat.card H * H.index = Nat.card H * ((H.subgroupOf K).index * (K ⊔ H).index) := by
    rw [hG2, ← hG1, ← hsup_eq, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hpos hEq

lemma index_subgroupOf_dvd_of_normal_sup {G : Type} [Group G] [Finite G]
    (N S H : Subgroup G) [N.Normal] [(N ⊔ S).Normal] (hNH : N ≤ H) :
    (H.subgroupOf S).index ∣ H.index := by
  have hmod : N ⊔ (H ⊓ S) = H ⊓ (N ⊔ S) := by
    apply le_antisymm
    · exact sup_le (le_inf hNH le_sup_left) (le_inf inf_le_left (inf_le_right.trans le_sup_right))
    · intro x ⟨hxH, hxNS⟩
      change x ∈ N ⊔ S at hxNS
      rw [mem_sup_of_normal_left N S] at hxNS
      obtain ⟨n, hn, s, hs, rfl⟩ := hxNS
      have hsH : s ∈ H := by
        have : s = n⁻¹ * (n * s) := by group
        rw [this]; exact H.mul_mem (H.inv_mem (hNH hn)) hxH
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right ⟨hsH, hs⟩)
  have hinf_eq : N ⊓ (H ⊓ S) = N ⊓ S := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact le_inf inf_le_left (le_inf (inf_le_left.trans hNH) inf_le_right)
  have h1 := card_sup_mul_card_inf_of_normal N S
  have h2 := card_sup_mul_card_inf_of_normal N (H ⊓ S)
  rw [hmod, hinf_eq] at h2
  have hS : Nat.card (H ⊓ S : Subgroup G) * (H.subgroupOf S).index = Nat.card S := by
    let eqv : H.subgroupOf S ≃ (H ⊓ S : Subgroup G) := {
      toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    have he : Nat.card (H.subgroupOf S) = Nat.card (H ⊓ S : Subgroup G) := Nat.card_congr eqv
    rw [← he]; exact Subgroup.card_mul_index (H.subgroupOf S)
  have hNS : Nat.card (H ⊓ (N ⊔ S) : Subgroup G) * (H.subgroupOf (N ⊔ S)).index =
      Nat.card (N ⊔ S : Subgroup G) := by
    let eqv : H.subgroupOf (N ⊔ S) ≃ (H ⊓ (N ⊔ S) : Subgroup G) := {
      toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    have he : Nat.card (H.subgroupOf (N ⊔ S)) = Nat.card (H ⊓ (N ⊔ S) : Subgroup G) :=
      Nat.card_congr eqv
    rw [← he]; exact Subgroup.card_mul_index (H.subgroupOf (N ⊔ S))
  have hidx_eq : (H.subgroupOf S).index = (H.subgroupOf (N ⊔ S)).index := by
    have hA : Nat.card (N ⊓ S : Subgroup G) * (Nat.card (H ⊓ (N ⊔ S) : Subgroup G) * (H.subgroupOf S).index) =
        Nat.card (N ⊓ S : Subgroup G) * (Nat.card (H ⊓ (N ⊔ S) : Subgroup G) * (H.subgroupOf (N ⊔ S)).index) := by
      calc Nat.card (N ⊓ S : Subgroup G) * (Nat.card (H ⊓ (N ⊔ S) : Subgroup G) * (H.subgroupOf S).index)
          = (Nat.card (H ⊓ (N ⊔ S) : Subgroup G) * Nat.card (N ⊓ S : Subgroup G)) * (H.subgroupOf S).index := by ring
        _ = (Nat.card N * Nat.card (H ⊓ S : Subgroup G)) * (H.subgroupOf S).index := by rw [h2]
        _ = Nat.card N * (Nat.card (H ⊓ S : Subgroup G) * (H.subgroupOf S).index) := by ring
        _ = Nat.card N * Nat.card S := by rw [hS]
        _ = Nat.card (N ⊔ S : Subgroup G) * Nat.card (N ⊓ S : Subgroup G) := h1.symm
        _ = (Nat.card (H ⊓ (N ⊔ S) : Subgroup G) * (H.subgroupOf (N ⊔ S)).index) *
            Nat.card (N ⊓ S : Subgroup G) := by rw [← hNS]
        _ = Nat.card (N ⊓ S : Subgroup G) * (Nat.card (H ⊓ (N ⊔ S) : Subgroup G) *
            (H.subgroupOf (N ⊔ S)).index) := by ring
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (Nat.eq_of_mul_eq_mul_left Nat.card_pos hA)
  rw [hidx_eq]
  exact index_subgroupOf_dvd_of_normal H (N ⊔ S)

lemma card_bot {G : Type} [Group G] : Nat.card (⊥ : Subgroup G) = 1 :=
  Nat.card_unique

lemma map_derivedSeries_le {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    (derivedSeries G n).map f ≤ derivedSeries H n := by
  induction n with
  | zero => simp [derivedSeries_zero]
  | succ k ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

lemma derivedSeries_one_le_ker_of_finrank_eq_one {H V : Type} [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (hdim : finrank ℂ V = 1) :
    derivedSeries H 1 ≤ ρ.ker := by
  have hVnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hspan : ∀ v : V, ∃ c : ℂ, c • v₀ = v := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hdim
  have hcomm_im : ∀ g₁ g₂ : H, ρ g₁ * ρ g₂ = ρ g₂ * ρ g₁ := fun g₁ g₂ => by
    obtain ⟨c₁, hc₁⟩ := hspan (ρ g₁ v₀)
    obtain ⟨c₂, hc₂⟩ := hspan (ρ g₂ v₀)
    have hg₁ : ρ g₁ = c₁ • 1 := LinearMap.ext fun v => by
      obtain ⟨t, rfl⟩ := hspan v
      simp only [map_smul, hc₁, LinearMap.smul_apply, Module.End.one_apply]
    have hg₂ : ρ g₂ = c₂ • 1 := LinearMap.ext fun v => by
      obtain ⟨t, rfl⟩ := hspan v
      simp only [map_smul, hc₂, LinearMap.smul_apply, Module.End.one_apply]
    rw [hg₁, hg₂]
    apply LinearMap.ext; intro v
    simp [smul_smul, mul_comm]
  have hcommQ : IsMulCommutative (H ⧸ ρ.ker) := by
    refine ⟨⟨fun q₁ q₂ => ?_⟩⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q₂
    rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    change ρ ((g₁ * g₂)⁻¹ * (g₂ * g₁)) = 1
    rw [map_mul, map_mul, ← hcomm_im g₁ g₂, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
  have h1 := derivedSeries_le_of_map_eq_bot (QuotientGroup.mk' ρ.ker)
    (derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hcommQ)
  rwa [QuotientGroup.ker_mk'] at h1

lemma normal_and_derived_le_of_index_prime_isPGroup {P : Type} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    (T : Subgroup P) (hidx : T.index = p) :
    T.Normal ∧ derivedSeries P 1 ≤ T := by
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent
  have hTne : T ≠ ⊤ := fun htop => hp.out.ne_one (by rw [← hidx, htop, Subgroup.index_top])
  have hlt : T < Subgroup.normalizer (T : Set P) := hnc T (lt_top_iff_ne_top.mpr hTne)
  have hnorm_top : Subgroup.normalizer (T : Set P) = ⊤ := by
    have hcard_lt : Nat.card T < Nat.card (Subgroup.normalizer (T : Set P)) := card_lt_of_lt hlt
    have hmul_T : Nat.card T * p = Nat.card P := by rw [← hidx, Subgroup.card_mul_index]
    have hT_dvd : Nat.card T ∣ Nat.card (Subgroup.normalizer (T : Set P)) :=
      Subgroup.card_dvd_of_le hlt.le
    have hN_dvd : Nat.card (Subgroup.normalizer (T : Set P)) ∣ Nat.card P := Subgroup.card_subgroup_dvd_card _
    obtain ⟨k, hk⟩ := hT_dvd
    have hk_gt1 : 1 < k := by
      have hpos : 0 < Nat.card T := Nat.card_pos
      nlinarith
    have hk_dvd_p : k ∣ p := by
      rw [hk, ← hmul_T] at hN_dvd
      exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hN_dvd
    have hkp : k = p := (hp.out.eq_one_or_self_of_dvd k hk_dvd_p).resolve_left (by omega)
    have hcard_eq : Nat.card (Subgroup.normalizer (T : Set P)) = Nat.card P := by rw [hk, hkp, hmul_T]
    exact Subgroup.eq_top_of_card_eq (Subgroup.normalizer (T : Set P)) hcard_eq
  have hTnorm : T.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm_top
  have hder : derivedSeries P 1 ≤ T := by
    have hcardQ : Nat.card (P ⧸ T) = p := by
      change T.index = p; exact hidx
    have hcyc : IsCyclic (P ⧸ T) := isCyclic_of_prime_card hcardQ
    have hcomm : IsMulCommutative (P ⧸ T) := inferInstance
    have hderQ : derivedSeries (P ⧸ T) 1 = ⊥ :=
      derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hcomm
    have hle := derivedSeries_le_of_map_eq_bot (QuotientGroup.mk' T) hderQ
    rwa [QuotientGroup.ker_mk'] at hle
  exact ⟨hTnorm, hder⟩

lemma exists_abelian_normal_not_le_center_isPGroup {P : Type} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P) :
    ∃ A : Subgroup P, A.Normal ∧ IsMulCommutative A ∧ ¬ A ≤ Subgroup.center P := by
  let Z := Subgroup.center P
  have hZne : Z ≠ ⊤ := by
    intro htop
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Z := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm
  have hQnt : Nontrivial (P ⧸ Z) := by
    have hex : ∃ g : P, g ∉ Z := by
      by_contra hall
      push Not at hall
      apply hZne; ext g; simp [hall g]
    obtain ⟨g, hg⟩ := hex
    refine ⟨⟨QuotientGroup.mk' Z g, 1, fun h1 => hg ?_⟩⟩
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have hQp : IsPGroup p (P ⧸ Z) := hP.to_quotient Z
  have hZnt : Nontrivial (Subgroup.center (P ⧸ Z)) := hQp.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center (P ⧸ Z))
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective Z z.1
  let A : Subgroup P := (Subgroup.zpowers z.1).comap (QuotientGroup.mk' Z)
  have hA_norm : A.Normal := by
    have hz_norm : (Subgroup.zpowers z.1).Normal := by
      refine ⟨fun x hx y => ?_⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hcomm : y * z.1 ^ k * y⁻¹ = z.1 ^ k := by
        have hzk : z.1 ^ k ∈ Subgroup.center (P ⧸ Z) := Subgroup.zpow_mem _ z.2 k
        have := Subgroup.mem_center_iff.mp hzk y
        calc y * z.1 ^ k * y⁻¹ = z.1 ^ k * y * y⁻¹ := by rw [this]
          _ = z.1 ^ k := by group
      rw [hcomm]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z.1) k
    exact Subgroup.Normal.comap hz_norm (QuotientGroup.mk' Z)
  have hA_comm : IsMulCommutative A := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have ha : QuotientGroup.mk' Z a.1 ∈ Subgroup.zpowers z.1 := a.2
    have hb : QuotientGroup.mk' Z b.1 ∈ Subgroup.zpowers z.1 := b.2
    obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp hb
    have hga : g ^ (-ka) * a.1 ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' Z (g ^ (-ka) * a.1) = 1
      rw [map_mul, map_zpow, hg, ← hka, zpow_neg, inv_mul_cancel]
    have hgb : g ^ (-kb) * b.1 ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' Z (g ^ (-kb) * b.1) = 1
      rw [map_mul, map_zpow, hg, ← hkb, zpow_neg, inv_mul_cancel]
    set za := g ^ (-ka) * a.1
    set zb := g ^ (-kb) * b.1
    have ha_eq : a.1 = g ^ ka * za := by
      dsimp only [za]; rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    have hb_eq : b.1 = g ^ kb * zb := by
      dsimp only [zb]; rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    have hza : ∀ x : P, za * x = x * za := fun x => (Subgroup.mem_center_iff.mp hga x).symm
    have hzb : ∀ x : P, zb * x = x * zb := fun x => (Subgroup.mem_center_iff.mp hgb x).symm
    change a.1 * b.1 = b.1 * a.1
    rw [ha_eq, hb_eq]
    calc g ^ ka * za * (g ^ kb * zb)
        = g ^ ka * (za * g ^ kb) * zb := by group
      _ = g ^ ka * (g ^ kb * za) * zb := by rw [hza (g ^ kb)]
      _ = (g ^ ka * g ^ kb) * (za * zb) := by group
      _ = (g ^ kb * g ^ ka) * (zb * za) := by
          rw [← zpow_add, add_comm ka kb, zpow_add, hza zb]
      _ = g ^ kb * (g ^ ka * zb) * za := by group
      _ = g ^ kb * (zb * g ^ ka) * za := by rw [hzb (g ^ ka)]
      _ = g ^ kb * zb * (g ^ ka * za) := by group
  have hA_not : ¬ A ≤ Z := by
    intro hle
    have hgA : g ∈ A := by
      change QuotientGroup.mk' Z g ∈ Subgroup.zpowers z.1
      rw [hg]; exact Subgroup.mem_zpowers z.1
    have hgZ : g ∈ Z := hle hgA
    apply hz1
    apply Subtype.ext
    change z.1 = 1
    rw [← hg, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff g).mpr hgZ
  exact ⟨A, hA_norm, hA_comm, hA_not⟩

lemma exists_pow_of_mem_cd_isPGroup {p : ℕ} [hp : Fact p.Prime] :
    ∀ n : ℕ, ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → Nat.card P = n →
      ∀ d ∈ cd P, ∃ k : ℕ, d = p ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P _ _ hP hcard d ⟨V, _, _, _, ρ, hρ, hdim⟩
    by_cases hcomm : IsMulCommutative P
    · have : ρ.IsIrreducible := hρ
      have h1 : finrank ℂ V = 1 := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
      exact ⟨0, by rw [← hdim, h1, pow_zero]⟩
    · by_cases hker : ρ.ker ≠ ⊥
      · let Q := P ⧸ ρ.ker
        have hQp : IsPGroup p Q := hP.to_quotient ρ.ker
        have hQcard_lt : Nat.card Q < n := by
          rw [← hcard]
          have hmul := Subgroup.card_mul_index ρ.ker
          change Nat.card ρ.ker * Nat.card Q = Nat.card P at hmul
          have hker_gt1 : 1 < Nat.card ρ.ker := by
            have hnt : Nontrivial ρ.ker := by
              have hex : ∃ x ∈ ρ.ker, x ≠ 1 := by
                by_contra hall
                push Not at hall
                apply hker; ext x; exact ⟨fun hx => hall x hx, fun hx => hx.symm ▸ ρ.ker.one_mem⟩
              obtain ⟨x, hx, hx1⟩ := hex
              exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
            exact Finite.one_lt_card_iff_nontrivial.mpr hnt
          have hQpos : 0 < Nat.card Q := Nat.card_pos
          nlinarith
        let ρQ : Representation ℂ Q V := QuotientGroup.lift ρ.ker ρ (fun x hx => hx)
        have hρQ_irr : ρQ.IsIrreducible := by
          let iso : Subrepresentation ρQ ≃o Subrepresentation ρ := {
            toFun := fun S => {
              toSubmodule := S.toSubmodule
              apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (QuotientGroup.mk' ρ.ker g) hv
            }
            invFun := fun S => {
              toSubmodule := S.toSubmodule
              apply_mem_toSubmodule := fun q v hv => by
                obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q
                exact S.apply_mem_toSubmodule g hv
            }
            left_inv := fun S => by ext; rfl
            right_inv := fun S => by ext; rfl
            map_rel_iff' := fun {_ _} => Iff.rfl
          }
          exact iso.isSimpleOrder_iff.mpr hρ
        exact ih (Nat.card Q) hQcard_lt Q hQp rfl d ⟨V, inferInstance, inferInstance, inferInstance, ρQ, hρQ_irr, hdim⟩
      · push Not at hker
        obtain ⟨A, hA_norm, hA_comm, hA_not⟩ := exists_abelian_normal_not_le_center_isPGroup hP hcomm
        have hVnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (finrank_pos_of_isIrreducible hρ)
        obtain ⟨S₀, hS₀irr⟩ := exists_irred_subrep (ρ.comp A.subtype) hVnt
        obtain ⟨χ, ⟨eχ⟩⟩ := exists_linChar_of_irred_isMulCommutative hS₀irr
        let T := inertiaSubgroup A (repOfLinChar χ)
        have hTne : T ≠ ⊤ := by
          intro hTtop
          have hcl := clifford_one ρ hρ A (repOfLinChar χ) (repOfLinChar_isIrreducible χ) S₀ ⟨eχ⟩
          have hI_top : isoComp ρ A (repOfLinChar χ) = ⊤ := by
            rw [eq_top_iff, ← hcl.2.1]
            refine iSup_le fun g => ?_
            have hgT : g ∈ T := by rw [hTtop]; trivial
            rw [isoComp_invariant_inertia ρ A (repOfLinChar χ) hgT]
          obtain ⟨m, _, ⟨eIm⟩, _, _⟩ := hcl.2.2
          have hscalar : ∀ (a : A) (v : V), ρ a.1 v = (χ a : ℂ) • v := by
            intro a v
            have hvI : v ∈ isoComp ρ A (repOfLinChar χ) := by rw [hI_top]; trivial
            let x : (isoCompSubrep ρ A (repOfLinChar χ)).toSubmodule := ⟨v, hvI⟩
            let aT : A.subgroupOf T := ⟨⟨a.1, le_inertiaSubgroup A _ a.2⟩, a.2⟩
            have hcomm_e := IntertwiningMap.isIntertwining _ _ eIm.toIntertwiningMap aT x
            change eIm.toLinearEquiv (((isoCompSubrep ρ A (repOfLinChar χ)).toRepresentation.comp
              (A.subgroupOf T).subtype) aT x) = diagRep ((repOfLinChar χ).comp
              (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (repOfLinChar χ))).toMonoidHom)
              m aT (eIm.toLinearEquiv x) at hcomm_e
            have hsc : diagRep ((repOfLinChar χ).comp
                (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (repOfLinChar χ))).toMonoidHom)
                m aT (eIm.toLinearEquiv x) = (χ a : ℂ) • eIm.toLinearEquiv x := by
              ext i; rfl
            rw [hsc, ← map_smul] at hcomm_e
            exact congrArg Subtype.val (eIm.toLinearEquiv.injective hcomm_e)
          apply hA_not
          intro a ha
          rw [Subgroup.mem_center_iff]
          intro g
          have hcomm_ρ : ρ (g * a * g⁻¹ * a⁻¹) = 1 := by
            apply LinearMap.ext; intro v
            simp only [map_mul, Module.End.mul_apply, Module.End.one_apply]
            have ha_inv : ρ a⁻¹ v = (((χ ⟨a, ha⟩)⁻¹ : ℂˣ) : ℂ) • v := by
              have := hscalar ⟨a⁻¹, A.inv_mem ha⟩ v
              have hinv : χ ⟨a⁻¹, A.inv_mem ha⟩ = (χ ⟨a, ha⟩)⁻¹ := map_inv χ ⟨a, ha⟩
              rw [hinv] at this
              exact this
            rw [ha_inv, map_smul, map_smul, hscalar ⟨a, ha⟩, smul_smul]
            have h1 : (((χ ⟨a, ha⟩)⁻¹ : ℂˣ) : ℂ) * (χ ⟨a, ha⟩ : ℂ) = 1 := by
              exact_mod_cast Units.inv_mul (χ ⟨a, ha⟩)
            rw [h1, one_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
          have hmem_ker : g * a * g⁻¹ * a⁻¹ ∈ ρ.ker := hcomm_ρ
          rw [hker, Subgroup.mem_bot] at hmem_ker
          calc g * a = (g * a * g⁻¹ * a⁻¹) * (a * g) := by group
            _ = a * g := by rw [hmem_ker, one_mul]
        have hcl := clifford_one ρ hρ A (repOfLinChar χ) (repOfLinChar_isIrreducible χ) S₀ ⟨eχ⟩
        have hT_p : IsPGroup p T := hP.to_subgroup T
        have hTcard_lt : Nat.card T < n := by
          rw [← hcard]
          simpa [Subgroup.card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr hTne)
        have hm_cd : finrank ℂ (isoComp ρ A (repOfLinChar χ)) ∈ cd T :=
          ⟨(isoCompSubrep ρ A (repOfLinChar χ)).toSubmodule, inferInstance, inferInstance,
           inferInstance, (isoCompSubrep ρ A (repOfLinChar χ)).toRepresentation, hcl.1, rfl⟩
        obtain ⟨a, ha⟩ := ih (Nat.card T) hTcard_lt T hT_p rfl _ hm_cd
        have hidx_pow : ∃ b : ℕ, T.index = p ^ b := by
          obtain ⟨e, he⟩ := hP.exists_card_eq
          have hdvd : T.index ∣ p ^ e := by
            rw [← he]; exact Subgroup.index_dvd_card T
          obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
          exact ⟨b, hb⟩
        obtain ⟨b, hb⟩ := hidx_pow
        obtain ⟨m, _, _, hIdim, hVdim⟩ := hcl.2.2
        refine ⟨b + a, ?_⟩
        rw [← hdim, hVdim, ← hIdim, hb, ha, pow_add]

lemma derivedSeries_two_eq_bot_of_isPGroup_cd_subset {P : Type} [Group P] [Finite P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hcd : ∀ d ∈ cd P, d = 1 ∨ d = p) :
    derivedSeries P 2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  refine ker_eq_bot_of_forall_irred_trivial x ?_
  intro V _ _ _ ρ hρ
  have hd : finrank ℂ V ∈ cd P := ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩
  rcases hcd _ hd with hdim1 | hdimp
  · have hder1 : derivedSeries P 1 ≤ ρ.ker := derivedSeries_one_le_ker_of_finrank_eq_one ρ hdim1
    have hder2 : derivedSeries P 2 ≤ derivedSeries P 1 := Subgroup.commutator_le_left _ _
    exact hder1 (hder2 hx)
  · let Q := P ⧸ ρ.ker
    let ρQ : Representation ℂ Q V := QuotientGroup.lift ρ.ker ρ (fun y hy => hy)
    have hρQ_irr : ρQ.IsIrreducible := by
      let iso : Subrepresentation ρQ ≃o Subrepresentation ρ := {
        toFun := fun S => {
          toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (QuotientGroup.mk' ρ.ker g) hv
        }
        invFun := fun S => {
          toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun q v hv => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q
            exact S.apply_mem_toSubmodule g hv
        }
        left_inv := fun S => by ext; rfl
        right_inv := fun S => by ext; rfl
        map_rel_iff' := fun {_ _} => Iff.rfl
      }
      exact iso.isSimpleOrder_iff.mpr hρ
    have hρQ_ker : ρQ.ker = ⊥ := by
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q
      simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
      change ρ g = 1 ↔ QuotientGroup.mk' ρ.ker g = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rfl
    have hQp : IsPGroup p Q := hP.to_quotient ρ.ker
    have hQnc : ¬ IsMulCommutative Q := by
      intro hcomm
      have : ρQ.IsIrreducible := hρQ_irr
      have h1 := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρQ
      have hne := hp.out.ne_one
      omega
    obtain ⟨A, hA_norm, hA_comm, hA_not⟩ := exists_abelian_normal_not_le_center_isPGroup hQp hQnc
    have hVnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hdimp]; exact hp.out.pos)
    obtain ⟨S₀, hS₀irr⟩ := exists_irred_subrep (ρQ.comp A.subtype) hVnt
    obtain ⟨χ, ⟨eχ⟩⟩ := exists_linChar_of_irred_isMulCommutative hS₀irr
    let T := inertiaSubgroup A (repOfLinChar χ)
    have hcl := clifford_one ρQ hρQ_irr A (repOfLinChar χ) (repOfLinChar_isIrreducible χ) S₀ ⟨eχ⟩
    have hTne : T ≠ ⊤ := by
      intro hTtop
      have hI_top : isoComp ρQ A (repOfLinChar χ) = ⊤ := by
        rw [eq_top_iff, ← hcl.2.1]
        refine iSup_le fun g => ?_
        have hgT : g ∈ T := by rw [hTtop]; trivial
        rw [isoComp_invariant_inertia ρQ A (repOfLinChar χ) hgT]
      obtain ⟨m, _, ⟨eIm⟩, _, _⟩ := hcl.2.2
      have hscalar : ∀ (a : A) (v : V), ρQ a.1 v = (χ a : ℂ) • v := by
        intro a v
        have hvI : v ∈ isoComp ρQ A (repOfLinChar χ) := by rw [hI_top]; trivial
        let z : (isoCompSubrep ρQ A (repOfLinChar χ)).toSubmodule := ⟨v, hvI⟩
        let aT : A.subgroupOf T := ⟨⟨a.1, le_inertiaSubgroup A _ a.2⟩, a.2⟩
        have hcomm_e := IntertwiningMap.isIntertwining _ _ eIm.toIntertwiningMap aT z
        change eIm.toLinearEquiv (((isoCompSubrep ρQ A (repOfLinChar χ)).toRepresentation.comp
          (A.subgroupOf T).subtype) aT z) = diagRep ((repOfLinChar χ).comp
          (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (repOfLinChar χ))).toMonoidHom)
          m aT (eIm.toLinearEquiv z) at hcomm_e
        have hsc : diagRep ((repOfLinChar χ).comp
            (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup A (repOfLinChar χ))).toMonoidHom)
            m aT (eIm.toLinearEquiv z) = (χ a : ℂ) • eIm.toLinearEquiv z := by ext i; rfl
        rw [hsc, ← map_smul] at hcomm_e
        exact congrArg Subtype.val (eIm.toLinearEquiv.injective hcomm_e)
      apply hA_not
      intro a ha
      rw [Subgroup.mem_center_iff]
      intro g
      have hcomm_ρ : ρQ (g * a * g⁻¹ * a⁻¹) = 1 := by
        apply LinearMap.ext; intro v
        simp only [map_mul, Module.End.mul_apply, Module.End.one_apply]
        have ha_inv : ρQ a⁻¹ v = (((χ ⟨a, ha⟩)⁻¹ : ℂˣ) : ℂ) • v := by
          have := hscalar ⟨a⁻¹, A.inv_mem ha⟩ v
          have hinv : χ ⟨a⁻¹, A.inv_mem ha⟩ = (χ ⟨a, ha⟩)⁻¹ := map_inv χ ⟨a, ha⟩
          rw [hinv] at this
          exact this
        rw [ha_inv, map_smul, map_smul, hscalar ⟨a, ha⟩, smul_smul]
        have h1 : (((χ ⟨a, ha⟩)⁻¹ : ℂˣ) : ℂ) * (χ ⟨a, ha⟩ : ℂ) = 1 := by
          exact_mod_cast Units.inv_mul (χ ⟨a, ha⟩)
        rw [h1, one_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      have hmem_ker : g * a * g⁻¹ * a⁻¹ ∈ ρQ.ker := hcomm_ρ
      rw [hρQ_ker, Subgroup.mem_bot] at hmem_ker
      calc g * a = (g * a * g⁻¹ * a⁻¹) * (a * g) := by group
        _ = a * g := by rw [hmem_ker, one_mul]
    obtain ⟨m, hm_pos, _, hIdim, hVdim⟩ := hcl.2.2
    have hVdim' : p = T.index * m := by
      have hfin1 : finrank ℂ ℂ = 1 := Module.finrank_self ℂ
      rw [hdimp, hfin1, mul_one] at hVdim
      exact hVdim
    have hTidx_gt1 : 1 < T.index := by
      by_contra hle1
      have hpos : 0 < T.index := Nat.card_pos
      have h1 : T.index = 1 := by omega
      exact hTne (Subgroup.index_eq_one.mp h1)
    have hTidx_p : T.index = p := by
      have hdvd : T.index ∣ p := ⟨m, hVdim'⟩
      exact (hp.out.eq_one_or_self_of_dvd T.index hdvd).resolve_left (by omega)
    have hm1 : m = 1 := by nlinarith [hp.out.pos]
    have hIdim1 : finrank ℂ (isoCompSubrep ρQ A (repOfLinChar χ)).toSubmodule = 1 := by
      change finrank ℂ (isoComp ρQ A (repOfLinChar χ)) = 1
      rw [hIdim, hm1, Module.finrank_self, mul_one]
    have ⟨_, hder1_le_T⟩ := normal_and_derived_le_of_index_prime_isPGroup hQp T hTidx_p
    have hder2_le_T1 : derivedSeries Q 2 ≤ ⁅T, T⁆ := by
      change ⁅derivedSeries Q 1, derivedSeries Q 1⁆ ≤ ⁅T, T⁆
      exact Subgroup.commutator_mono hder1_le_T hder1_le_T
    have hI_triv : ∀ t ∈ ⁅T, T⁆, ∀ v ∈ isoComp ρQ A (repOfLinChar χ), ρQ t v = v := by
      let σ : Representation ℂ T (isoCompSubrep ρQ A (repOfLinChar χ)).toSubmodule :=
        (isoCompSubrep ρQ A (repOfLinChar χ)).toRepresentation
      have hT1_ker : derivedSeries T 1 ≤ σ.ker :=
        derivedSeries_one_le_ker_of_finrank_eq_one σ hIdim1
      have hTT_le : ⁅T, T⁆ ≤ (derivedSeries T 1).map T.subtype := by
        change ⁅T, T⁆ ≤ Subgroup.map T.subtype ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆
        rw [Subgroup.map_commutator]
        have htop : (⊤ : Subgroup T).map T.subtype = T := by ext z; simp
        rw [htop]
      intro t ht v hv
      obtain ⟨t', ht', rfl⟩ := hTT_le ht
      have hσt' : σ t' = 1 := hT1_ker ht'
      exact congrArg (fun f : (isoCompSubrep ρQ A (repOfLinChar χ)).toSubmodule →ₗ[ℂ] _ =>
        (f ⟨v, hv⟩).1) hσt'
    have hxq : QuotientGroup.mk' ρ.ker x ∈ derivedSeries Q 2 := by
      have hmap := map_derivedSeries_le (QuotientGroup.mk' ρ.ker) 2
      exact hmap ⟨x, hx, rfl⟩
    have hder2_norm : (derivedSeries Q 2).Normal := inferInstance
    have hker_top : LinearMap.ker (ρQ (QuotientGroup.mk' ρ.ker x) - 1) = ⊤ := by
      rw [eq_top_iff, ← hcl.2.1]
      refine iSup_le fun g => ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      have hconj_mem : g⁻¹ * QuotientGroup.mk' ρ.ker x * g ∈ derivedSeries Q 2 := by
        have h1 := hder2_norm.conj_mem _ hxq g⁻¹
        rwa [inv_inv] at h1
      have hfix := hI_triv _ (hder2_le_T1 hconj_mem) v hv
      calc ρQ (QuotientGroup.mk' ρ.ker x) (ρQ g v)
          = ρQ (g * (g⁻¹ * QuotientGroup.mk' ρ.ker x * g)) v := by
            rw [← Module.End.mul_apply, ← map_mul]; congr 1; group
        _ = ρQ g (ρQ (g⁻¹ * QuotientGroup.mk' ρ.ker x * g) v) := by
            rw [map_mul, Module.End.mul_apply]
        _ = ρQ g v := by rw [hfix]
    change ρQ (QuotientGroup.mk' ρ.ker x) = 1
    apply LinearMap.ext; intro v
    have hv : v ∈ LinearMap.ker (ρQ (QuotientGroup.mk' ρ.ker x) - 1) := by rw [hker_top]; trivial
    exact sub_eq_zero.mp hv

lemma sylow_cd_subset_of_squarefree {G : Type} [Group G] [Finite G]
    (hsq : ∀ d ∈ cd G, Squarefree d) (s : ℕ) [hs : Fact s.Prime] :
    ∀ d ∈ cd (nilpotentSylowSub (fittingSubgroup G) s), d = 1 ∨ d = s := by
  let F := fittingSubgroup G
  let P := nilpotentSylowSub F s
  have hP_char : P.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    ext x
    change φ x ∈ nilpotentSylowSub F s ↔ x ∈ nilpotentSylowSub F s
    rw [mem_nilpotentSylowSub_iff, mem_nilpotentSylowSub_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, φ.injective ?_⟩
      rw [map_pow, map_one]; exact hk
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hP_norm : (P.map F.subtype).Normal := normal_map_subtype_of_characteristic F P
  intro d hd
  have hP_p : IsPGroup s P := nilpotentSylowSub_isPGroup F s
  obtain ⟨k, rfl⟩ := exists_pow_of_mem_cd_isPGroup (Nat.card P) P hP_p rfl d hd
  have hd_map : s ^ k ∈ cd (P.map F.subtype) := by
    let e : P ≃* P.map F.subtype := P.equivMapOfInjective F.subtype Subtype.coe_injective
    rwa [← cd_eq_of_mulEquiv e]
  obtain ⟨d', hd', hdvd⟩ := exists_dvd_mem_cd_of_normal_deg (P.map F.subtype) hd_map
  have hsq_k : Squarefree (s ^ k) := (hsq d' hd').squarefree_of_dvd hdvd
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (pow_one s)
  | m + 2 =>
    exfalso
    have hss : s * s ∣ s ^ (m + 2) := ⟨s ^ m, by ring⟩
    have hu : IsUnit s := hsq_k s hss
    exact hs.out.ne_one (Nat.isUnit_iff.mp hu)

lemma derivedSeries_two_fitting_eq_bot {G : Type} [Group G] [Finite G]
    (hsq : ∀ d ∈ cd G, Squarefree d) :
    derivedSeries (fittingSubgroup G) 2 = ⊥ := by
  let F := fittingSubgroup G
  let e := nilpotentSylowEquiv F
  have hpi : derivedSeries ((p : (Nat.card F).primeFactors) → (P : Sylow (p : ℕ) F) → P) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    funext p P
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hS_eq : (P : Subgroup F) = nilpotentSylowSub F (p : ℕ) :=
      congrArg (fun Q : Sylow (p : ℕ) F => (Q : Subgroup F)) (nilpotent_sylow_unique (p : ℕ) P _)
    have hcdS : ∀ d ∈ cd P, d = 1 ∨ d = (p : ℕ) := by
      let eS : (P : Subgroup F) ≃* nilpotentSylowSub F (p : ℕ) := MulEquiv.subgroupCongr hS_eq
      intro d hd
      rw [cd_eq_of_mulEquiv eS] at hd
      exact sylow_cd_subset_of_squarefree hsq (p : ℕ) d hd
    have hderS : derivedSeries (P : Subgroup F) 2 = ⊥ :=
      derivedSeries_two_eq_bot_of_isPGroup_cd_subset P.2 hcdS
    let proj : ((q : (Nat.card F).primeFactors) → (Q : Sylow (q : ℕ) F) → Q) →* P := {
      toFun := fun f => f p P
      map_one' := rfl
      map_mul' := fun _ _ => rfl
    }
    have hproj := map_derivedSeries_le proj 2
    have hxp : x p P ∈ derivedSeries (P : Subgroup F) 2 := hproj ⟨x, hx, rfl⟩
    rw [hderS, Subgroup.mem_bot] at hxp
    exact hxp
  have hle := derivedSeries_le_of_map_eq_bot e.symm.toMonoidHom hpi
  have hker : e.symm.toMonoidHom.ker = ⊥ := by
    ext x; simp [MonoidHom.mem_ker]
  rw [hker, le_bot_iff] at hle
  exact hle

end Step1

section Step2

lemma squarefree_of_cd_subset {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {d : ℕ} (hd : d ∈ ({1, p * q, p * r, q * r} : Set ℕ)) : Squarefree d := by
  have hmul : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → Squarefree (a * b) := fun {a b} ha hb hab => by
    intro k hk
    by_contra hnu
    have hk1 : k ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
    obtain ⟨t, ht, htk⟩ := Nat.exists_prime_and_dvd hk1
    have htt : t * t ∣ a * b := dvd_trans (mul_dvd_mul htk htk) hk
    have ht_ab : t ∣ a * b := dvd_trans (dvd_mul_left t t) htt
    rcases ht.dvd_mul.mp ht_ab with hta | htb
    · have hta_eq : t = a := (ha.eq_one_or_self_of_dvd t hta).resolve_left ht.ne_one
      subst hta_eq
      have htb' : t ∣ b := (Nat.mul_dvd_mul_iff_left ha.pos).mp htt
      exact hab ((hb.eq_one_or_self_of_dvd t htb').resolve_left ha.ne_one)
    · have htb_eq : t = b := (hb.eq_one_or_self_of_dvd t htb).resolve_left ht.ne_one
      subst htb_eq
      have hta' : t ∣ a := (Nat.mul_dvd_mul_iff_right hb.pos).mp htt
      exact hab.symm ((ha.eq_one_or_self_of_dvd t hta').resolve_left hb.ne_one)
  rcases hd with rfl | rfl | rfl | rfl
  · exact squarefree_one
  · exact hmul hp hq hpq
  · exact hmul hp hr hpr
  · exact hmul hq hr hqr

lemma eq_of_mul_primes_dvd_cd {p q r s₁ s₂ d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs₁ : s₁.Prime) (hs₂ : s₂.Prime) (hs12 : s₁ ≠ s₂)
    (hd : d ∈ ({1, p * q, p * r, q * r} : Set ℕ)) (hdvd : s₁ * s₂ ∣ d) :
    d = s₁ * s₂ := by
  have hpair : ∀ {a b : ℕ}, a.Prime → b.Prime → s₁ * s₂ ∣ a * b → a * b = s₁ * s₂ := fun {a b} ha hb h => by
    have h1 : s₁ ∣ a * b := dvd_trans (dvd_mul_right s₁ s₂) h
    have h2 : s₂ ∣ a * b := dvd_trans (dvd_mul_left s₂ s₁) h
    rcases (hs₁.dvd_mul).mp h1 with h1a | h1b
    · have ha1 : s₁ = a := (ha.eq_one_or_self_of_dvd s₁ h1a).resolve_left hs₁.ne_one
      subst ha1
      rcases (hs₂.dvd_mul).mp h2 with h2a | h2b
      · exfalso
        exact hs12 ((hs₁.eq_one_or_self_of_dvd s₂ h2a).resolve_left hs₂.ne_one).symm
      · have hb2 : s₂ = b := (hb.eq_one_or_self_of_dvd s₂ h2b).resolve_left hs₂.ne_one
        subst hb2; rfl
    · have hb1 : s₁ = b := (hb.eq_one_or_self_of_dvd s₁ h1b).resolve_left hs₁.ne_one
      subst hb1
      rcases (hs₂.dvd_mul).mp h2 with h2a | h2b
      · have ha2 : s₂ = a := (ha.eq_one_or_self_of_dvd s₂ h2a).resolve_left hs₂.ne_one
        subst ha2; ring
      · exfalso
        exact hs12 ((hs₁.eq_one_or_self_of_dvd s₂ h2b).resolve_left hs₂.ne_one).symm
  rcases hd with rfl | rfl | rfl | rfl
  · exfalso
    have h1 : s₁ ∣ 1 := dvd_trans (dvd_mul_right s₁ s₂) hdvd
    exact hs₁.not_dvd_one h1
  · exact hpair hp hq hdvd
  · exact hpair hp hr hdvd
  · exact hpair hq hr hdvd

lemma one_mem_cd (G : Type) [Group G] : 1 ∈ cd G :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, repOfLinChar 1,
   repOfLinChar_isIrreducible 1, Module.finrank_self ℂ⟩

lemma derivedSeries_three_eq_bot_of_two_nonabelian_sylow {G : Type} [Group G] [Finite G]
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r})
    {s₁ s₂ : ℕ} [hs₁ : Fact s₁.Prime] [hs₂ : Fact s₂.Prime] (hs12 : s₁ ≠ s₂)
    (hna₁ : ¬ IsMulCommutative (nilpotentSylowSub (fittingSubgroup G) s₁))
    (hna₂ : ¬ IsMulCommutative (nilpotentSylowSub (fittingSubgroup G) s₂)) :
    derivedSeries G 3 = ⊥ := by
  let F := fittingSubgroup G
  have hsq : ∀ d ∈ cd G, Squarefree d := fun d hd =>
    squarefree_of_cd_subset hp hq hr hpq hpr hqr (hcd hd)
  have hs₁_mem : s₁ ∈ cd (nilpotentSylowSub F s₁) := by
    have hex : ∃ d ∈ cd (nilpotentSylowSub F s₁), d ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hna₁ (isMulCommutative_of_cd_subset_one hall)
    obtain ⟨d, hd, hd1⟩ := hex
    have := sylow_cd_subset_of_squarefree hsq s₁ d hd
    rwa [this.resolve_left hd1] at hd
  have hs₂_mem : s₂ ∈ cd (nilpotentSylowSub F s₂) := by
    have hex : ∃ d ∈ cd (nilpotentSylowSub F s₂), d ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hna₂ (isMulCommutative_of_cd_subset_one hall)
    obtain ⟨d, hd, hd1⟩ := hex
    have := sylow_cd_subset_of_squarefree hsq s₂ d hd
    rwa [this.resolve_left hd1] at hd
  let H₁ := nilpotentHallCompl F s₁
  have hS₂_le_H₁ : nilpotentSylowSub F s₂ ≤ H₁ := by
    intro x hx
    rw [mem_nilpotentSylowSub_iff] at hx
    obtain ⟨k, hk⟩ := hx
    change (orderOf x).Coprime s₁
    have hd : orderOf x ∣ s₂ ^ k := orderOf_dvd_of_pow_eq_one hk
    exact (((Nat.coprime_primes hs₂.out hs₁.out).mpr hs12.symm).pow_left k).coprime_dvd_left hd
  let eS₂ : nilpotentSylowSub F s₂ ≃* nilpotentSylowSub H₁ s₂ := by
    let f : nilpotentSylowSub F s₂ →* nilpotentSylowSub H₁ s₂ := {
      toFun := fun x => ⟨⟨x.1, hS₂_le_H₁ x.2⟩, by
        rw [mem_nilpotentSylowSub_iff]
        obtain ⟨k, hk⟩ := mem_nilpotentSylowSub_iff.mp x.2
        exact ⟨k, Subtype.ext hk⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
    }
    refine MulEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab),
      fun y => ?_⟩
    have hyF : y.1.1 ∈ nilpotentSylowSub F s₂ := by
      rw [mem_nilpotentSylowSub_iff]
      obtain ⟨k, hk⟩ := mem_nilpotentSylowSub_iff.mp y.2
      exact ⟨k, congrArg Subtype.val hk⟩
    exact ⟨⟨y.1.1, hyF⟩, rfl⟩
  have hs₂_H₁ : s₂ ∈ cd (nilpotentSylowSub H₁ s₂) := by rwa [← cd_eq_of_mulEquiv eS₂]
  have hs₂_mem_H₁ : s₂ ∈ cd H₁ := by
    have hprod := mul_mem_cd_prod hs₂_H₁ (one_mem_cd (nilpotentHallCompl H₁ s₂))
    rw [mul_one, cd_eq_of_mulEquiv (nilpotentMulEquivSylowProdHallCompl H₁ s₂)] at hprod
    exact hprod
  have hs12_F : s₁ * s₂ ∈ cd F := by
    have hprod := mul_mem_cd_prod hs₁_mem hs₂_mem_H₁
    rwa [cd_eq_of_mulEquiv (nilpotentMulEquivSylowProdHallCompl F s₁)] at hprod
  obtain ⟨W, _, _, _, θ, hθ, hWdim⟩ := hs12_F
  obtain ⟨V, _, _, _, ρ, hρ, S₀, ⟨eS₀⟩⟩ := exists_irred_lying_over F θ hθ
  have hcl := clifford_one ρ hρ F θ hθ S₀ ⟨eS₀⟩
  obtain ⟨m, hm_pos, _, _, hVdim⟩ := hcl.2.2
  have hVcd : finrank ℂ V ∈ cd G := ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩
  have hVeq : finrank ℂ V = s₁ * s₂ := by
    refine eq_of_mul_primes_dvd_cd hp hq hr hs₁.out hs₂.out hs12 (hcd hVcd) ?_
    rw [hVdim, hWdim]
    exact ⟨(inertiaSubgroup F θ).index * m, by ring⟩
  have hS₀_top : S₀.toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← eS₀.toLinearEquiv.finrank_eq, hWdim, hVeq]
  have hρF_irr : Representation.IsIrreducible (ρ.comp F.subtype : Representation ℂ F V) := by
    let eV : S₀.toRepresentation.Equiv (ρ.comp F.subtype) := {
      toLinearEquiv := LinearEquiv.ofBijective S₀.toSubmodule.subtype
        ⟨Subtype.coe_injective, fun v => ⟨⟨v, by rw [hS₀_top]; trivial⟩, rfl⟩⟩
      isIntertwining' := fun _ => by apply LinearMap.ext; intro _; rfl
    }
    exact isIrreducible_of_equiv (eS₀.trans eV) hθ
  have hGF_comm : IsMulCommutative (G ⧸ F) := by
    refine isMulCommutative_of_cd_subset_one fun d hd => ?_
    obtain ⟨U, _, _, _, σ, hσ, hUdim⟩ := hd
    have hprod_irr := gallagher_irred F ρ σ hρF_irr hσ
    have hprod_cd : s₁ * s₂ * d ∈ cd G :=
      ⟨TensorProduct ℂ V U, inferInstance, inferInstance, inferInstance,
       Representation.tprod ρ (σ.comp (QuotientGroup.mk' F)), hprod_irr,
       by rw [Module.finrank_tensorProduct, hVeq, hUdim]⟩
    have heq := eq_of_mul_primes_dvd_cd hp hq hr hs₁.out hs₂.out hs12 (hcd hprod_cd) (dvd_mul_right _ d)
    have hpos : 0 < s₁ * s₂ := Nat.mul_pos hs₁.out.pos hs₂.out.pos
    nlinarith
  have hderQ : derivedSeries (G ⧸ F) 1 = ⊥ :=
    derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hGF_comm
  have hderF : derivedSeries F 2 = ⊥ := derivedSeries_two_fitting_eq_bot hsq
  exact derivedSeries_add_eq_bot_of_quotient F hderQ hderF

end Step2

section Step3

lemma card_sylow_fitting_quotient_le {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hsq : ∀ d ∈ cd G, Squarefree d) (t : ℕ) [ht : Fact t.Prime] :
    Nat.card (nilpotentSylowSub (fittingSubgroup (G ⧸ fittingSubgroup G)) t) ≤ t := by
  let F := fittingSubgroup G
  let K := G ⧸ F
  let C := fittingSubgroup K
  let Qt := nilpotentSylowSub C t
  have hQt_char : Qt.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    ext x
    change φ x ∈ nilpotentSylowSub C t ↔ x ∈ nilpotentSylowSub C t
    rw [mem_nilpotentSylowSub_iff, mem_nilpotentSylowSub_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, φ.injective (by rw [map_pow, map_one]; exact hk)⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  let QtK : Subgroup K := Qt.map C.subtype
  have hQtK_norm : QtK.Normal := normal_map_subtype_of_characteristic C Qt
  have eQt : Qt ≃* QtK := Qt.equivMapOfInjective C.subtype Subtype.coe_injective
  have hQtK_p : IsPGroup t QtK := (nilpotentSylowSub_isPGroup C t).map C.subtype
  let QtG : Subgroup G := QtK.comap (QuotientGroup.mk' F)
  have hQtG_norm : QtG.Normal := Subgroup.Normal.comap hQtK_norm (QuotientGroup.mk' F)
  have hF_le_QtG : F ≤ QtG := by
    intro x hx
    change QuotientGroup.mk' F x ∈ QtK
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact QtK.one_mem
  let NF : Subgroup F := nilpotentHallCompl F t
  have hNF_char : NF.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    ext x
    change (orderOf (φ x)).Coprime t ↔ (orderOf x).Coprime t
    rw [φ.orderOf_eq x]
  let N : Subgroup G := NF.map F.subtype
  have hN_norm : N.Normal := normal_map_subtype_of_characteristic F NF
  have eN : NF ≃* N := NF.equivMapOfInjective F.subtype Subtype.coe_injective
  have hN_cop : (Nat.card N).Coprime t := by
    rw [← Nat.card_congr eN.toEquiv]
    exact nilpotentHallCompl_card_coprime F t
  have hN_nil : Group.IsNilpotent N := by
    have : Group.IsNilpotent NF := inferInstance
    exact Group.nilpotent_of_surjective eN.toMonoidHom eN.surjective
  have hN_le_F : N ≤ F := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hN_le_QtG : N ≤ QtG := hN_le_F.trans hF_le_QtG
  have hQtG_card_quot : ∃ e : ℕ, Nat.card QtG = Nat.card N * t ^ e := by
    have hcard_QtG : Nat.card QtG = Nat.card F * Nat.card QtK := by
      have h1 := Subgroup.card_mul_index (F.subgroupOf QtG)
      have hFsub : Nat.card (F.subgroupOf QtG) = Nat.card F := by
        let e1 : F ≃ F.subgroupOf QtG := {
          toFun := fun x => ⟨⟨x.1, hF_le_QtG x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        exact (Nat.card_congr e1).symm
      have hidx_eq : (F.subgroupOf QtG).index = Nat.card QtK := by
        let φ : QtG →* QtK := {
          toFun := fun x => ⟨QuotientGroup.mk' F x.1, x.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        }
        have hsurj : Function.Surjective φ := by
          rintro ⟨y, hy⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F y
          exact ⟨⟨g, hy⟩, rfl⟩
        have hker : φ.ker = F.subgroupOf QtG := by
          ext ⟨g, hg⟩
          simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ]
          change (⟨QuotientGroup.mk' F g, hg⟩ : QtK) = 1 ↔ g ∈ F
          rw [Subtype.ext_iff]
          change QuotientGroup.mk' F g = 1 ↔ g ∈ F
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have eq1 := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
        have eq2 := QuotientGroup.quotientMulEquivOfEq hker
        change Nat.card (QtG ⧸ F.subgroupOf QtG) = Nat.card QtK
        rw [Nat.card_congr eq2.symm.toEquiv, Nat.card_congr eq1.toEquiv]
      rw [← hFsub, ← hidx_eq, h1]
    have hcard_F : Nat.card F = Nat.card N * Nat.card (nilpotentSylowSub F t) := by
      have h1 := Nat.card_congr (nilpotentMulEquivSylowProdHallCompl F t).toEquiv
      rw [Nat.card_prod, Nat.card_congr eN.toEquiv] at h1
      rw [← h1, mul_comm]
    obtain ⟨e1, he1⟩ := (nilpotentSylowSub_isPGroup F t).exists_card_eq
    obtain ⟨e2, he2⟩ := hQtK_p.exists_card_eq
    refine ⟨e1 + e2, ?_⟩
    rw [hcard_QtG, hcard_F, he1, he2, pow_add, mul_assoc]
  obtain ⟨e_pow, hQtG_card⟩ := hQtG_card_quot
  let S_syl : Sylow t QtG := default
  let S : Subgroup G := (S_syl : Subgroup QtG).map QtG.subtype
  have eS : (S_syl : Subgroup QtG) ≃* S :=
    (S_syl : Subgroup QtG).equivMapOfInjective QtG.subtype Subtype.coe_injective
  have hS_p : IsPGroup t S := S_syl.2.map QtG.subtype
  have hS_le_QtG : S ≤ QtG := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hS_card : Nat.card S = t ^ e_pow := by
    rw [← Nat.card_congr eS.toEquiv]
    have h1 := S_syl.card_eq_multiplicity
    rw [hQtG_card, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero e_pow ht.out.ne_zero)] at h1
    have hN0 : (Nat.card N).factorization t = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => ht.out.not_dvd_one (hN_cop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
    have htpow : (t ^ e_pow).factorization t = e_pow := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ht.out.factorization_self, mul_one]
    simp only [Finsupp.coe_add, Pi.add_apply, hN0, zero_add, htpow] at h1
    exact h1
  have hNS_inf : N ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxN, hxS⟩
    rw [Subgroup.mem_bot]
    have hd1 : orderOf x ∣ Nat.card N := by
      rw [Subgroup.orderOf_coe (⟨x, hxN⟩ : N)]; exact orderOf_dvd_natCard (⟨x, hxN⟩ : N)
    obtain ⟨k, hk⟩ := hS_p.exists_orderOf_eq_pow ⟨x, hxS⟩
    have hd2 : orderOf x ∣ t ^ k := by
      rw [Subgroup.orderOf_coe (⟨x, hxS⟩ : S), hk]
    have hcop_x : (orderOf x).Coprime (t ^ k) := (hN_cop.coprime_dvd_left hd1).pow_right k
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_x.dvd_of_dvd_mul_left (by simpa using hd2)))
  have hNS_eq : N ⊔ S = QtG := by
    refine Subgroup.eq_of_le_of_card_ge (sup_le hN_le_QtG hS_le_QtG) ?_
    have hmul : Nat.card (N ⊔ S : Subgroup G) * Nat.card (N ⊓ S : Subgroup G) = Nat.card N * Nat.card S := by
      let f : N × S → (N ⊔ S : Subgroup G) := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun a b hab => ?_, fun ⟨x, hx⟩ => ?_⟩
        · have heq : a.1.1 * a.2.1 = b.1.1 * b.2.1 := congrArg Subtype.val hab
          have h1 : b.1.1⁻¹ * a.1.1 = b.2.1 * a.2.1⁻¹ := by
            calc b.1.1⁻¹ * a.1.1 = b.1.1⁻¹ * (a.1.1 * a.2.1) * a.2.1⁻¹ := by group
              _ = b.1.1⁻¹ * (b.1.1 * b.2.1) * a.2.1⁻¹ := by rw [heq]
              _ = b.2.1 * a.2.1⁻¹ := by group
          have hmem : b.1.1⁻¹ * a.1.1 ∈ N ⊓ S :=
            ⟨N.mul_mem (N.inv_mem b.1.2) a.1.2, h1 ▸ S.mul_mem b.2.2 (S.inv_mem a.2.2)⟩
          rw [hNS_inf, Subgroup.mem_bot] at hmem
          have ha1 : a.1 = b.1 := Subtype.ext (inv_mul_eq_one.mp hmem).symm
          rw [hmem] at h1
          have ha2 : a.2 = b.2 := Subtype.ext (mul_inv_eq_one.mp h1.symm).symm
          exact Prod.ext ha1 ha2
        · rw [mem_sup_of_normal_left N S] at hx
          obtain ⟨a, ha, b, hb, rfl⟩ := hx
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      rw [hNS_inf, card_bot, mul_one, ← Nat.card_prod, Nat.card_congr (Equiv.ofBijective f hbij)]
    rw [hNS_inf, card_bot, mul_one, hS_card] at hmul
    rw [hmul, hQtG_card]
  let N' : Subgroup G := ⁅N, N⁆
  have hN'_norm : N'.Normal := Subgroup.commutator_normal N N
  let G1 := G ⧸ N'
  let q1 : G →* G1 := QuotientGroup.mk' N'
  let A0 : Subgroup G1 := N.map q1
  have hA0_norm : A0.Normal := Subgroup.Normal.map hN_norm q1 (QuotientGroup.mk'_surjective N')
  have hA0_comm : IsMulCommutative A0 := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    obtain ⟨x, hx, hxa⟩ := a.2
    obtain ⟨y, hy, hyb⟩ := b.2
    change a.1 * b.1 = b.1 * a.1
    rw [← hxa, ← hyb, ← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq]
    change (x * y)⁻¹ * (y * x) ∈ ⁅N, N⁆
    have hcomm_eq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator (N.inv_mem hy) (N.inv_mem hx)
  let _ : CommGroup A0 := CommGroup.mk (mul_comm := hA0_comm.is_comm.comm)
  let S1 : Subgroup G1 := S.map q1
  have hS1_p : IsPGroup t S1 := hS_p.map q1
  have hI_S1_dvd : ∀ χ : A0 →* ℂˣ,
      ((inertiaSubgroup A0 (repOfLinChar χ)).subgroupOf S1).index ∣ t := by
    intro χ
    obtain ⟨d1, hd1, hdvd⟩ := exists_dvd_mem_cd_of_linChar A0 χ
    have hdG : d1 ∈ cd G := cd_mono_of_surjective q1 (QuotientGroup.mk'_surjective N') hd1
    have hsq1 : Squarefree d1 := hsq d1 hdG
    have hA0S1_norm : (A0 ⊔ S1).Normal := by
      have hEq : A0 ⊔ S1 = QtG.map q1 := by rw [← hNS_eq, Subgroup.map_sup]
      rw [hEq]
      exact Subgroup.Normal.map hQtG_norm q1 (QuotientGroup.mk'_surjective N')
    have hidx_dvd_d1 : ((inertiaSubgroup A0 (repOfLinChar χ)).subgroupOf S1).index ∣ d1 :=
      dvd_trans (index_subgroupOf_dvd_of_normal_sup A0 S1 (inertiaSubgroup A0 (repOfLinChar χ))
        (le_inertiaSubgroup A0 (repOfLinChar χ))) hdvd
    have hidx_sq : Squarefree ((inertiaSubgroup A0 (repOfLinChar χ)).subgroupOf S1).index :=
      hsq1.squarefree_of_dvd hidx_dvd_d1
    obtain ⟨e, he⟩ := hS1_p.exists_card_eq
    have hidx_pow : ((inertiaSubgroup A0 (repOfLinChar χ)).subgroupOf S1).index ∣ t ^ e := by
      rw [← he]; exact Subgroup.index_dvd_card _
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow ht.out).mp hidx_pow
    rw [hk] at hidx_sq ⊢
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      exfalso
      exact ht.out.ne_one (Nat.isUnit_iff.mp (hidx_sq t ⟨t ^ m, by ring⟩))
  have hS'_triv : ⁅N, ⁅S, S⁆⁆ ≤ ⁅N, N⁆ := by
    have hS1_der_in : ∀ χ : A0 →* ℂˣ,
        ⁅S1, S1⁆ ≤ (inertiaSubgroup A0 (repOfLinChar χ)) := by
      intro χ
      have hdvd := hI_S1_dvd χ
      have hder_le : derivedSeries S1 1 ≤ (inertiaSubgroup A0 (repOfLinChar χ)).subgroupOf S1 := by
        rcases ht.out.eq_one_or_self_of_dvd _ hdvd with h1 | ht_eq
        · rw [Subgroup.index_eq_one.mp h1]; exact le_top
        · exact (normal_and_derived_le_of_index_prime_isPGroup hS1_p _ ht_eq).2
      have hmap := Subgroup.map_mono (f := S1.subtype) hder_le
      change Subgroup.map S1.subtype ⁅(⊤ : Subgroup S1), (⊤ : Subgroup S1)⁆ ≤ _ at hmap
      rw [Subgroup.map_commutator] at hmap
      have htop : (⊤ : Subgroup S1).map S1.subtype = S1 := by ext z; simp
      rw [htop] at hmap
      exact hmap.trans (by rintro _ ⟨u, hu, rfl⟩; exact hu)
    rw [Subgroup.commutator_le]
    intro x hx y hy
    change ⁅x, y⁆ ∈ N'
    rw [← QuotientGroup.eq_one_iff]
    change q1 ⁅x, y⁆ = 1
    have hxA : q1 x ∈ A0 := ⟨x, hx, rfl⟩
    have hyS1 : q1 y ∈ ⁅S1, S1⁆ := by
      rw [← Subgroup.map_commutator]
      exact ⟨y, hy, rfl⟩
    have hconj_eq : (⟨q1 (y⁻¹ * x * y), ⟨y⁻¹ * x * y, by simpa using hN_norm.conj_mem x hx y⁻¹, rfl⟩⟩ : A0) =
        ⟨q1 x, hxA⟩ := by
      by_contra hne
      have hdiff : (⟨q1 (y⁻¹ * x * y), _⟩ : A0) * (⟨q1 x, hxA⟩ : A0)⁻¹ ≠ 1 :=
        fun h => hne (mul_inv_eq_one.mp h)
      obtain ⟨χ, hχ⟩ := exists_linChar_ne_one hdiff
      have hy_in : q1 y ∈ inertiaSubgroup A0 (repOfLinChar χ) := hS1_der_in χ hyS1
      have hfix := (mem_inertiaSubgroup_repOfLinChar A0 χ (q1 y)).mp hy_in ⟨q1 x, hxA⟩
      have harg : conjNormalHom A0 (q1 y) ⟨q1 x, hxA⟩ =
          ⟨q1 (y⁻¹ * x * y), ⟨y⁻¹ * x * y, by simpa using hN_norm.conj_mem x hx y⁻¹, rfl⟩⟩ := by
        apply Subtype.ext; simp [map_mul, map_inv]
      rw [harg] at hfix
      apply hχ
      rw [map_mul, map_inv, hfix, mul_inv_cancel]
    have h1 : q1 (y⁻¹ * x * y) = q1 x := congrArg Subtype.val hconj_eq
    have h2 : q1 (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have h3 : (q1 y)⁻¹ * q1 x * q1 y = q1 x := by simpa [map_mul, map_inv] using h1
      calc q1 x * q1 y * (q1 x)⁻¹ * (q1 y)⁻¹
          = (q1 y * ((q1 y)⁻¹ * q1 x * q1 y) * (q1 x)⁻¹) * (q1 y)⁻¹ := by group
        _ = q1 y * q1 x * (q1 x)⁻¹ * (q1 y)⁻¹ := by rw [h3]
        _ = 1 := by group
    exact h2
  have hS'_le_S : ⁅S, S⁆ ≤ S := Subgroup.commutator_le.mpr fun a ha b hb =>
    S.mul_mem (S.mul_mem (S.mul_mem ha hb) (S.inv_mem ha)) (S.inv_mem hb)
  have hS'_pG : IsPGroup t (⁅S, S⁆ : Subgroup G) := hS_p.to_le hS'_le_S
  have hNS'_bot : ⁅N, ⁅S, S⁆⁆ = ⊥ :=
    coprime_stability N ⁅S, S⁆ hS'_pG hN_cop (Subgroup.commutator_le_left N ⁅S, S⁆) hS'_triv
  have hS'_le_F : ⁅S, S⁆ ≤ F := by
    let M : Subgroup G := N ⊔ ⁅S, S⁆
    have hS'_cent : ⁅S, S⁆ ≤ Subgroup.centralizer (N : Set G) := fun y hy x hx =>
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hNS'_bot hx y hy).symm
    have hS'_nil : Group.IsNilpotent (⁅S, S⁆ : Subgroup G) := hS'_pG.isNilpotent
    have hM_nil : Group.IsNilpotent M := isNilpotent_sup_of_central N ⁅S, S⁆ hS'_cent
    have hM_norm : M.Normal := by
      let qN := QuotientGroup.mk' N
      have hQtG_map : QtG.map qN = S.map qN := by
        rw [← hNS_eq, Subgroup.map_sup]
        have hNbot : N.map qN = ⊥ := by
          rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
        rw [hNbot, bot_sup_eq]
      have hcomm_norm : ⁅QtG.map qN, QtG.map qN⁆.Normal := Subgroup.commutator_normal _ _
      have hM_eq : M = ⁅QtG.map qN, QtG.map qN⁆.comap qN := by
        rw [hQtG_map, ← Subgroup.map_commutator, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
      rw [hM_eq]
      exact Subgroup.Normal.comap hcomm_norm qN
    have hM_le_F : M ≤ F := le_fittingSubgroup
    exact le_sup_right.trans hM_le_F
  have hQtK_eq_mapS : QtK = S.map (QuotientGroup.mk' F) := by
    have hQtG_mapF : QtG.map (QuotientGroup.mk' F) = QtK := by
      rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective F), top_inf_eq]
    rw [← hQtG_mapF, ← hNS_eq, Subgroup.map_sup]
    have hNbot : N.map (QuotientGroup.mk' F) = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']; exact hN_le_F
    rw [hNbot, bot_sup_eq]
  have hQtK_comm : IsMulCommutative QtK := by
    have hbot : ⁅QtK, QtK⁆ = ⊥ := by
      rw [hQtK_eq_mapS, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact hS'_le_F
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have hmem : ⁅a.1, b.1⁆ ∈ ⁅QtK, QtK⁆ := Subgroup.commutator_mem_commutator a.2 b.2
    rw [hbot, Subgroup.mem_bot] at hmem
    change a.1 * b.1 = b.1 * a.1
    calc a.1 * b.1 = ⁅a.1, b.1⁆ * (b.1 * a.1) := by simp [commutatorElement_def]
      _ = b.1 * a.1 := by rw [hmem, one_mul]
  let _ : CommGroup QtK := CommGroup.mk (mul_comm := hQtK_comm.is_comm.comm)
  have hcent_S_eq : Subgroup.centralizer (N : Set G) ⊓ S = S ⊓ F := by
    apply le_antisymm
    · let R : Subgroup G := Subgroup.centralizer (N : Set G) ⊓ QtG
      have hR_norm : R.Normal := by
        have hC_norm : (Subgroup.centralizer (N : Set G)).Normal := centralizer_normal_of_normal N
        exact Subgroup.normal_inf_normal _ _
      have hNR_norm : (N ⊔ R).Normal := normal_sup_of_normal N R
      have hNR_eq : N ⊔ R = N ⊔ (Subgroup.centralizer (N : Set G) ⊓ S) := by
        have := centralizer_sup_eq_of_coprime N S hS_p hN_cop
        rwa [hNS_eq] at this
      have hCS_p : IsPGroup t (Subgroup.centralizer (N : Set G) ⊓ S : Subgroup G) :=
        hS_p.to_le inf_le_right
      have hCS_nil : Group.IsNilpotent (Subgroup.centralizer (N : Set G) ⊓ S : Subgroup G) :=
        hCS_p.isNilpotent
      have hNR_nil : Group.IsNilpotent (N ⊔ R : Subgroup G) := by
        rw [hNR_eq]
        exact isNilpotent_sup_of_central N _ inf_le_left
      have hNR_le_F : N ⊔ R ≤ F := le_fittingSubgroup
      rw [hNR_eq] at hNR_le_F
      exact le_inf inf_le_right (le_sup_right.trans hNR_le_F)
    · intro x ⟨hxS, hxF⟩
      refine ⟨?_, hxS⟩
      obtain ⟨k, hk⟩ := hS_p ⟨x, hxS⟩
      have hx_syl : (⟨x, hxF⟩ : F) ∈ nilpotentSylowSub F t := by
        rw [mem_nilpotentSylowSub_iff]
        have hxk : x ^ t ^ k = 1 := by simpa using congrArg Subtype.val hk
        exact ⟨k, Subtype.ext hxk⟩
      have hcomm_FN := nilpotent_sylow_comm_hallCompl F t
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hcomm_FN
      rintro y ⟨u, huNF, rfl⟩
      exact congrArg Subtype.val (hcomm_FN hx_syl u huNF)
  let ψS : S →* MulAut A0 := (MulAut.conjNormal (H := A0) : G1 →* MulAut A0).comp (q1.comp S.subtype)
  let fQtK : S →* QtK := {
    toFun := fun s => ⟨QuotientGroup.mk' F s.1, by rw [hQtK_eq_mapS]; exact ⟨s.1, s.2, rfl⟩⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
  }
  have hfQtK_surj : Function.Surjective fQtK := by
    rintro ⟨y, hy⟩
    rw [hQtK_eq_mapS] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    exact ⟨⟨s, hs⟩, rfl⟩
  have hfQtK_ker : fQtK.ker = F.subgroupOf S := by
    ext s
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, fQtK]
    change (⟨QuotientGroup.mk' F s.1, _⟩ : QtK) = 1 ↔ s.1 ∈ F
    rw [Subtype.ext_iff]
    change QuotientGroup.mk' F s.1 = 1 ↔ s.1 ∈ F
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hker_le : fQtK.ker ≤ ψS.ker := by
    intro s hs
    rw [hfQtK_ker] at hs
    have hsC : s.1 ∈ Subgroup.centralizer (N : Set G) := by
      have hmem : s.1 ∈ S ⊓ F := ⟨s.2, hs⟩
      rw [← hcent_S_eq] at hmem
      exact hmem.1
    rw [MonoidHom.mem_ker]
    ext ⟨a, ha⟩
    obtain ⟨n, hn, rfl⟩ := ha
    change q1 s.1 * q1 n * (q1 s.1)⁻¹ = q1 n
    have hcomm_sn : n * s.1 = s.1 * n := hsC n hn
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 1
    calc s.1 * n * s.1⁻¹ = n * s.1 * s.1⁻¹ := by rw [← hcomm_sn]
      _ = n := by group
  let eQtK_quot : S ⧸ fQtK.ker ≃* QtK := QuotientGroup.quotientKerEquivOfSurjective fQtK hfQtK_surj
  let α : QtK →* MulAut A0 := (QuotientGroup.lift fQtK.ker ψS hker_le).comp eQtK_quot.symm.toMonoidHom
  have hα_fQtK : ∀ s : S, α (fQtK s) = ψS s := by
    intro s
    change QuotientGroup.lift fQtK.ker ψS hker_le (eQtK_quot.symm (fQtK s)) = ψS s
    have hinv : eQtK_quot.symm (fQtK s) = QuotientGroup.mk' fQtK.ker s := by
      apply eQtK_quot.injective
      rw [eQtK_quot.apply_symm_apply]; rfl
    rw [hinv]; rfl
  have hα_inj : Function.Injective α := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨s, rfl⟩ := hfQtK_surj y
    rw [hα_fQtK s] at hy
    let KS : Subgroup G := ψS.ker.map S.subtype
    have hKS_le_S : KS ≤ S := by rintro _ ⟨u, _, rfl⟩; exact u.2
    have hKS_p : IsPGroup t KS := hS_p.to_le hKS_le_S
    have hNKS_le : ⁅N, KS⁆ ≤ ⁅N, N⁆ := by
      rw [Subgroup.commutator_le]
      rintro n hn _ ⟨u, hu, rfl⟩
      change ⁅n, u.1⁆ ∈ N'
      rw [← QuotientGroup.eq_one_iff]
      change q1 ⁅n, u.1⁆ = 1
      have hfix : q1 u.1 * q1 n * (q1 u.1)⁻¹ = q1 n :=
        congrArg (fun φ : MulAut A0 => (φ ⟨q1 n, ⟨n, hn, rfl⟩⟩).1) hu
      simp only [commutatorElement_def, map_mul, map_inv]
      calc q1 n * q1 u.1 * (q1 n)⁻¹ * (q1 u.1)⁻¹
          = q1 n * (q1 u.1 * (q1 n)⁻¹ * (q1 u.1)⁻¹) := by group
        _ = q1 n * (q1 u.1 * q1 n * (q1 u.1)⁻¹)⁻¹ := by group
        _ = q1 n * (q1 n)⁻¹ := by rw [hfix]
        _ = 1 := mul_inv_cancel _
    have hNKS_bot : ⁅N, KS⁆ = ⊥ :=
      coprime_stability N KS hKS_p hN_cop (Subgroup.commutator_le_left N KS) hNKS_le
    have hKS_cent : KS ≤ Subgroup.centralizer (N : Set G) := fun y hy x hx =>
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hNKS_bot hx y hy).symm
    have hsF : s.1 ∈ F := by
      have hmem : s.1 ∈ Subgroup.centralizer (N : Set G) ⊓ S := ⟨hKS_cent ⟨s, hy, rfl⟩, s.2⟩
      rw [hcent_S_eq] at hmem
      exact hmem.2
    apply Subtype.ext
    change QuotientGroup.mk' F s.1 = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hsF
  let W := A0 →* ℂˣ
  have hW_fin : Finite W := by
    let _ : Fintype A0 := Fintype.ofFinite A0
    let nA := Nat.card A0
    have : NeZero nA := ⟨Nat.card_pos.ne'⟩
    let toRoots : W → (A0 → rootsOfUnity nA ℂ) := fun χ a =>
      ⟨χ a, by
        rw [mem_rootsOfUnity, ← map_pow]
        change χ (a ^ Nat.card A0) = 1
        rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]⟩
    have hinj : Function.Injective toRoots := by
      intro χ₁ χ₂ h
      ext a
      exact congrArg (fun f => (f a).1.1) h
    exact Finite.of_injective toRoots hinj
  have hW_cop : (Nat.card W).Coprime t := by
    let _ : Fintype A0 := Fintype.ofFinite A0
    rw [Nat.coprime_comm, ht.out.coprime_iff_not_dvd]
    intro hdvd
    obtain ⟨χ, hχ⟩ := exists_prime_orderOf_dvd_card' (G := W) t hdvd
    have hpow : χ ^ Nat.card A0 = 1 := by
      ext a
      change (χ a : ℂ) ^ Nat.card A0 = 1
      have h1 : (χ a) ^ Nat.card A0 = 1 := by
        rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
      exact congrArg Units.val h1
    have ht_dvd_A0 : t ∣ Nat.card A0 := by
      rw [← hχ]; exact orderOf_dvd_of_pow_eq_one hpow
    have hA0_dvd_N : Nat.card A0 ∣ Nat.card N := by
      let φ : N →* A0 := {
        toFun := fun n => ⟨q1 n.1, ⟨n.1, n.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      }
      have hsurj : Function.Surjective φ := by
        rintro ⟨_, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
      have e := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
      rw [← Nat.card_congr e.toEquiv]
      exact Subgroup.index_dvd_card φ.ker
    have ht_dvd_N : t ∣ Nat.card N := dvd_trans ht_dvd_A0 hA0_dvd_N
    exact ht.out.not_dvd_one (hN_cop.gcd_eq_one ▸ Nat.dvd_gcd ht_dvd_N dvd_rfl)
  let _ : MulDistribMulAction QtK W := {
    smul := fun y χ => χ.comp (α y⁻¹).toMonoidHom
    one_smul := fun χ => MonoidHom.ext fun a => by
      change χ (α (1 : QtK)⁻¹ a) = χ a; simp
    mul_smul := fun y₁ y₂ χ => MonoidHom.ext fun a => by
      change χ (α (y₁ * y₂)⁻¹ a) = χ (α y₂⁻¹ (α y₁⁻¹ a))
      rw [mul_inv_rev, map_mul, MulAut.mul_apply]
    smul_one := fun y => MonoidHom.ext fun a => rfl
    smul_mul := fun y χ₁ χ₂ => MonoidHom.ext fun a => rfl
  }
  have hfaith : ∀ y : QtK, (∀ χ : W, y • χ = χ) → y = 1 := by
    intro y hy
    have hα_inv : α y⁻¹ = 1 := by
      apply MulEquiv.ext; intro a
      by_contra hne
      have hdiff : (α y⁻¹ a) * a⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
      obtain ⟨χ, hχ⟩ := exists_linChar_ne_one hdiff
      have hfix : χ (α y⁻¹ a) = χ a := congrArg (fun ξ : W => ξ a) (hy χ)
      apply hχ
      rw [map_mul, map_inv χ, hfix, mul_inv_cancel]
    have hyinv : y⁻¹ = 1 := hα_inj (hα_inv.trans (map_one α).symm)
    exact inv_eq_one.mp hyinv
  have hstab : ∀ χ : W, (MulAction.stabilizer QtK χ).index ∣ t := by
    intro χ
    let fS1 : S →* S1 := {
      toFun := fun s => ⟨q1 s.1, ⟨s.1, s.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    }
    have hfS1_surj : Function.Surjective fS1 := by
      rintro ⟨_, s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
    have hcomap_eq : (MulAction.stabilizer QtK χ).comap fQtK =
        ((inertiaSubgroup A0 (repOfLinChar χ)).subgroupOf S1).comap fS1 := by
      ext s
      simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf,
        mem_inertiaSubgroup_repOfLinChar]
      constructor
      · intro h a
        have h1 := congrArg (fun ξ : W => ξ a) h
        change χ (α (fQtK s)⁻¹ a) = χ a at h1
        rw [← map_inv fQtK, hα_fQtK s⁻¹] at h1
        have harg : (ψS s⁻¹) a = conjNormalHom A0 (fS1 s).1 a := by
          apply Subtype.ext
          change q1 s.1⁻¹ * a.1 * (q1 s.1⁻¹)⁻¹ = (q1 s.1)⁻¹ * a.1 * q1 s.1
          rw [map_inv, inv_inv]
        rwa [harg] at h1
      · intro h
        apply MonoidHom.ext; intro a
        change χ (α (fQtK s)⁻¹ a) = χ a
        rw [← map_inv fQtK, hα_fQtK s⁻¹]
        have harg : (ψS s⁻¹) a = conjNormalHom A0 (fS1 s).1 a := by
          apply Subtype.ext
          change q1 s.1⁻¹ * a.1 * (q1 s.1⁻¹)⁻¹ = (q1 s.1)⁻¹ * a.1 * q1 s.1
          rw [map_inv, inv_inv]
        rw [harg]
        exact h a
    rw [← Subgroup.index_comap_of_surjective _ hfQtK_surj, hcomap_eq,
      Subgroup.index_comap_of_surjective _ hfS1_surj]
    exact hI_S1_dvd χ
  have hcard_QtK : Nat.card QtK ≤ t :=
    card_le_prime_of_index_stabilizer_dvd hQtK_p hW_cop hfaith hstab
  rwa [Nat.card_congr eQt.toEquiv]

lemma isCyclic_fitting_quotient {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hsq : ∀ d ∈ cd G, Squarefree d) :
    IsCyclic (fittingSubgroup (G ⧸ fittingSubgroup G)) ∧
    Squarefree (Nat.card (fittingSubgroup (G ⧸ fittingSubgroup G))) :=
  isCyclic_of_nilpotent_sylow_card_le _ (fun p _ => card_sylow_fitting_quotient_le hsq p)

lemma derivedSeries_two_quotient_fitting_eq_bot {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hsq : ∀ d ∈ cd G, Squarefree d) :
    derivedSeries (G ⧸ fittingSubgroup G) 2 = ⊥ := by
  let K := G ⧸ fittingSubgroup G
  let C := fittingSubgroup K
  have hC_cyc : IsCyclic C := (isCyclic_fitting_quotient hsq).1
  have hC_comm : IsMulCommutative C := inferInstance
  let φ : K →* MulAut C := MulAut.conjNormal (H := C)
  have hAut_comm : IsMulCommutative (MulAut C) := by
    let e := hC_cyc.mulAutMulEquiv C
    let _ := e.toMonoidHom.commGroupOfInjective e.injective
    infer_instance
  have hker_le_C : φ.ker ≤ C := by
    have hcent : φ.ker = Subgroup.centralizer (C : Set K) := by
      ext k
      simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro hk c hc
        have h1 : k * c * k⁻¹ = c := congrArg (fun ψ : MulAut C => (ψ ⟨c, hc⟩).1) hk
        calc c * k = (k * c * k⁻¹) * k := by rw [h1]
          _ = k * c := by group
      · intro hk
        ext ⟨c, hc⟩
        change k * c * k⁻¹ = c
        calc k * c * k⁻¹ = c * k * k⁻¹ := by rw [hk c hc]
          _ = c := by group
    rw [hcent]
    exact centralizer_fittingSubgroup_le K
  have hder1_le_C : derivedSeries K 1 ≤ C := by
    have h1 := derivedSeries_le_of_map_eq_bot φ
      (derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hAut_comm)
    exact h1.trans hker_le_C
  have hderC : derivedSeries C 1 = ⊥ := derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hC_comm
  have h2 : derivedSeries K (1 + 1) = ⊥ := derivedSeries_add_eq_bot hder1_le_C hderC
  exact h2

lemma derivedSeries_three_eq_bot_of_fitting_comm {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hsq : ∀ d ∈ cd G, Squarefree d)
    (hcomm : IsMulCommutative (fittingSubgroup G)) :
    derivedSeries G 3 = ⊥ := by
  have hQ : derivedSeries (G ⧸ fittingSubgroup G) 2 = ⊥ :=
    derivedSeries_two_quotient_fitting_eq_bot hsq
  have hF : derivedSeries (fittingSubgroup G) 1 = ⊥ :=
    derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hcomm
  exact derivedSeries_add_eq_bot_of_quotient (fittingSubgroup G) hQ hF

end Step3

end Part3

end ModPart3

section ModPart4

open Module Representation Part1A Part1B Part2 Part2B Part2C Part3
open scoped commutatorElement

namespace Part4

section Helpers4

abbrev zmodModuleOfPowEqOne {q : ℕ} [hq : Fact q.Prime] {U : Type} [CommGroup U]
    (hpow : ∀ u : U, u ^ q = 1) : Module (ZMod q) (Additive U) where
  smul a x := Additive.ofMul ((Additive.toMul x) ^ a.val)
  one_smul x := by
    change Additive.ofMul ((Additive.toMul x) ^ (1 : ZMod q).val) = x
    rw [ZMod.val_one q, pow_one]; rfl
  mul_smul a b x := by
    change Additive.ofMul ((Additive.toMul x) ^ (a * b).val) =
      Additive.ofMul (((Additive.toMul x) ^ b.val) ^ a.val)
    apply congrArg Additive.ofMul
    rw [← pow_mul, mul_comm b.val a.val, ZMod.val_mul]
    have hdiv : q * ((a.val * b.val) / q) + (a.val * b.val) % q = a.val * b.val :=
      Nat.div_add_mod _ _
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]
  smul_zero a := by
    change Additive.ofMul ((1 : U) ^ a.val) = Additive.ofMul 1
    rw [one_pow]
  smul_add a x y := by
    change Additive.ofMul ((Additive.toMul x * Additive.toMul y) ^ a.val) =
      Additive.ofMul ((Additive.toMul x) ^ a.val * (Additive.toMul y) ^ a.val)
    rw [mul_pow]
  add_smul a b x := by
    change Additive.ofMul ((Additive.toMul x) ^ (a + b).val) =
      Additive.ofMul ((Additive.toMul x) ^ a.val * (Additive.toMul x) ^ b.val)
    apply congrArg Additive.ofMul
    rw [← pow_add, ZMod.val_add]
    have hdiv : q * ((a.val + b.val) / q) + (a.val + b.val) % q = a.val + b.val :=
      Nat.div_add_mod _ _
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]
  zero_smul x := by
    change Additive.ofMul ((Additive.toMul x) ^ (0 : ZMod q).val) = Additive.ofMul 1
    rw [ZMod.val_zero, pow_zero]

lemma card_eq_pow_finrank_zmod {q : ℕ} [hq : Fact q.Prime] {U : Type} [CommGroup U] [Finite U]
    [Module (ZMod q) (Additive U)] :
    Nat.card U = q ^ Module.finrank (ZMod q) (Additive U) := by
  have : Finite (Additive U) := Finite.of_equiv U Additive.ofMul
  have hfd : FiniteDimensional (ZMod q) (Additive U) := FiniteDimensional.of_finite_basis
    (Module.Basis.ofVectorSpace (ZMod q) (Additive U)) (Set.toFinite _)
  let n := Module.finrank (ZMod q) (Additive U)
  let b := Module.finBasis (ZMod q) (Additive U)
  have hcard1 : Nat.card U = Nat.card (Additive U) := Nat.card_congr Additive.ofMul
  rw [hcard1, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

lemma extend_linChar_of_isMulCommutative {L : Type} [Group L] [Finite L] [IsMulCommutative L]
    (Z : Subgroup L) (χ : Z →* ℂˣ) :
    ∃ χ_ext : L →* ℂˣ, ∀ z : Z, χ_ext z.1 = χ z := by
  obtain ⟨V, _, _, _, ρ, hρ, S, ⟨eS⟩⟩ :=
    exists_irred_lying_over Z (repOfLinChar χ) (repOfLinChar_isIrreducible χ)
  obtain ⟨χ_ext, ⟨eL⟩⟩ := exists_linChar_of_irred_isMulCommutative hρ
  refine ⟨χ_ext, fun z => ?_⟩
  let v : V := (eS.toLinearEquiv (1 : ℂ)).1
  have hv_ne : v ≠ 0 := fun h0 =>
    one_ne_zero (eS.toLinearEquiv.injective (by rw [map_zero]; exact Subtype.ext h0))
  have h1 : ρ z.1 v = (χ z : ℂ) • v := by
    have hcomm := congrArg Subtype.val
      (IntertwiningMap.isIntertwining (repOfLinChar χ) S.toRepresentation eS.toIntertwiningMap z (1 : ℂ))
    change (eS.toLinearEquiv ((χ z : ℂ) • (1 : ℂ))).1 = ρ z.1 v at hcomm
    rw [map_smul] at hcomm
    exact hcomm.symm
  have h2 : ρ z.1 v = (χ_ext z.1 : ℂ) • v := by
    let c : ℂ := eL.toLinearEquiv.symm v
    have hc : eL.toLinearEquiv c = v := eL.toLinearEquiv.apply_symm_apply v
    have hcomm := IntertwiningMap.isIntertwining (repOfLinChar χ_ext) ρ eL.toIntertwiningMap z.1 c
    change eL.toLinearEquiv ((χ_ext z.1 : ℂ) • c) = ρ z.1 (eL.toLinearEquiv c) at hcomm
    rw [map_smul, hc] at hcomm
    exact hcomm.symm
  have hsub : ((χ_ext z.1 : ℂ) - (χ z : ℂ)) • v = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne))

lemma isNilpotent_of_quotient_center_comm {L : Type} [Group L]
    (Z : Subgroup L) [Z.Normal] (hZ : Z ≤ Subgroup.center L)
    (hQ : IsMulCommutative (L ⧸ Z)) : Group.IsNilpotent L := by
  have h1 : (⊤ : Subgroup L).lowerCentralSeries 1 ≤ Z := by
    have hder : derivedSeries (L ⧸ Z) 1 = ⊥ :=
      derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hQ
    have hle := derivedSeries_le_of_map_eq_bot (QuotientGroup.mk' Z) hder
    rw [QuotientGroup.ker_mk', derivedSeries_one] at hle
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact hle
  have h2 : (⊤ : Subgroup L).lowerCentralSeries 2 = ⊥ := by
    rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro a ha b _
    rw [Subgroup.mem_bot]
    have hcomm : b * a = a * b := Subgroup.mem_center_iff.mp (hZ (h1 ha)) b
    calc ⁅a, b⁆ = a * b * a⁻¹ * b⁻¹ := rfl
      _ = b * a * a⁻¹ * b⁻¹ := by rw [← hcomm]
      _ = 1 := by group
  have _ : Group.IsNilpotent (⊤ : Subgroup L) :=
    Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot h2
  exact Group.nilpotent_of_mulEquiv (Subgroup.topEquiv (G := L))

lemma finite_linChar {A : Type} [Group A] [Finite A] : Finite (A →* ℂˣ) := by
  let _ : Fintype A := Fintype.ofFinite A
  let nA := Nat.card A
  have : NeZero nA := ⟨Nat.card_pos.ne'⟩
  let toRoots : (A →* ℂˣ) → (A → rootsOfUnity nA ℂ) := fun χ a =>
    ⟨χ a, by
      rw [mem_rootsOfUnity, ← map_pow]
      change χ (a ^ Nat.card A) = 1
      rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]⟩
  exact Finite.of_injective toRoots fun χ₁ χ₂ h => by
    ext a; exact congrArg (fun f => (f a).1.1) h

lemma isPGroup_linChar {q : ℕ} [hq : Fact q.Prime] {A : Type} [CommGroup A] [Finite A]
    (hA : IsPGroup q A) : IsPGroup q (A →* ℂˣ) := by
  let _ : Fintype A := Fintype.ofFinite A
  intro χ
  obtain ⟨e, he⟩ := hA.exists_card_eq
  refine ⟨e, ?_⟩
  ext a
  change (χ a : ℂ) ^ (q ^ e) = 1
  have h1 : (χ a) ^ (q ^ e) = 1 := by
    rw [← map_pow, ← he, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  exact congrArg Units.val h1

end Helpers4

section Step4_1

lemma sylow_q_fitting_quotient_eq_bot {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r})
    (hQ_na : ¬ IsMulCommutative (nilpotentSylowSub (fittingSubgroup G) q))
    (hH_ab : IsMulCommutative (nilpotentHallCompl (fittingSubgroup G) q)) :
    nilpotentSylowSub (fittingSubgroup (G ⧸ fittingSubgroup G)) q = ⊥ := by
  let F := fittingSubgroup G
  let K := G ⧸ F
  let C := fittingSubgroup K
  let QF := nilpotentSylowSub F q
  let HF := nilpotentHallCompl F q
  let QC := nilpotentSylowSub C q
  have hsq : ∀ d ∈ cd G, Squarefree d := fun d hd =>
    squarefree_of_cd_subset hp.out hq.out hr.out hpq hpr hqr (hcd hd)
  by_contra hQC_ne
  have hQC_card : Nat.card QC = q := by
    have hle : Nat.card QC ≤ q := card_sylow_fitting_quotient_le hsq q
    have hgt1 : 1 < Nat.card QC := by
      have hnt : Nontrivial QC := by
        have hex : ∃ x ∈ QC, x ≠ 1 := by
          by_contra hall; push Not at hall
          apply hQC_ne; ext x; exact ⟨fun hx => hall x hx, fun hx => hx.symm ▸ QC.one_mem⟩
        obtain ⟨x, hx, hx1⟩ := hex
        exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr hnt
    obtain ⟨k, hk⟩ := (nilpotentSylowSub_isPGroup C q).exists_card_eq
    rw [hk] at hle hgt1 ⊢
    match k with
    | 0 => simp at hgt1
    | 1 => simp
    | m + 2 =>
      exfalso
      have hq2 : q * q ≤ q ^ (m + 2) := by
        have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq.out.pos
        have : q * q * 1 ≤ q * q * q ^ m := Nat.mul_le_mul_left _ h1
        simpa [pow_add, pow_two, mul_comm] using this
      nlinarith [hq.out.two_le]
  let QK : Subgroup K := QC.map C.subtype
  have hQK_norm : QK.Normal := normal_map_subtype_of_characteristic C QC
  have eQK : QC ≃* QK := QC.equivMapOfInjective C.subtype Subtype.coe_injective
  have hQK_card : Nat.card QK = q := by rw [← Nat.card_congr eQK.toEquiv, hQC_card]
  have hQK_p : IsPGroup q QK := (nilpotentSylowSub_isPGroup C q).map C.subtype
  let QG : Subgroup G := QK.comap (QuotientGroup.mk' F)
  have hQG_norm : QG.Normal := Subgroup.Normal.comap hQK_norm (QuotientGroup.mk' F)
  have hF_le_QG : F ≤ QG := by
    intro x hx
    change QuotientGroup.mk' F x ∈ QK
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact QK.one_mem
  have hHF_char : HF.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    ext x
    change (orderOf (φ x)).Coprime q ↔ (orderOf x).Coprime q
    rw [φ.orderOf_eq x]
  let HG : Subgroup G := HF.map F.subtype
  have hHG_norm : HG.Normal := normal_map_subtype_of_characteristic F HF
  let eHG : HF ≃* HG := HF.equivMapOfInjective F.subtype Subtype.coe_injective
  have hHG_cop : (Nat.card HG).Coprime q := by
    rw [← Nat.card_congr eHG.toEquiv]; exact nilpotentHallCompl_card_coprime F q
  have hHG_ab : IsMulCommutative HG := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨a', rfl⟩ := eHG.surjective a
    obtain ⟨b', rfl⟩ := eHG.surjective b
    rw [← map_mul, ← map_mul, hH_ab.is_comm.comm]
  let _ : CommGroup HG := CommGroup.mk (mul_comm := hHG_ab.is_comm.comm)
  have hHG_le_F : HG ≤ F := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hHG_le_QG : HG ≤ QG := hHG_le_F.trans hF_le_QG
  have hQG_card_eq : ∃ e : ℕ, Nat.card QG = Nat.card HG * q ^ e := by
    have hcard_QG : Nat.card QG = Nat.card F * Nat.card QK := by
      have h1 := Subgroup.card_mul_index (F.subgroupOf QG)
      have hFsub : Nat.card (F.subgroupOf QG) = Nat.card F := by
        let e1 : F ≃ F.subgroupOf QG := {
          toFun := fun x => ⟨⟨x.1, hF_le_QG x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        exact (Nat.card_congr e1).symm
      have hidx_eq : (F.subgroupOf QG).index = Nat.card QK := by
        let φ : QG →* QK := {
          toFun := fun x => ⟨QuotientGroup.mk' F x.1, x.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        }
        have hsurj : Function.Surjective φ := by
          rintro ⟨y, hy⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F y
          exact ⟨⟨g, hy⟩, rfl⟩
        have hker : φ.ker = F.subgroupOf QG := by
          ext ⟨g, hg⟩
          simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ]
          change (⟨QuotientGroup.mk' F g, hg⟩ : QK) = 1 ↔ g ∈ F
          rw [Subtype.ext_iff]
          change QuotientGroup.mk' F g = 1 ↔ g ∈ F
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        have eq1 := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
        have eq2 := QuotientGroup.quotientMulEquivOfEq hker
        change Nat.card (QG ⧸ F.subgroupOf QG) = Nat.card QK
        rw [Nat.card_congr eq2.symm.toEquiv, Nat.card_congr eq1.toEquiv]
      rw [← hFsub, ← hidx_eq, h1]
    have hcard_F : Nat.card F = Nat.card HG * Nat.card QF := by
      have h1 := Nat.card_congr (nilpotentMulEquivSylowProdHallCompl F q).toEquiv
      rw [Nat.card_prod, Nat.card_congr eHG.toEquiv] at h1
      rw [← h1, mul_comm]
    obtain ⟨e1, he1⟩ := (nilpotentSylowSub_isPGroup F q).exists_card_eq
    refine ⟨e1 + 1, ?_⟩
    rw [hcard_QG, hcard_F, he1, hQK_card, pow_succ, mul_assoc]
  obtain ⟨e_pow, hQG_card⟩ := hQG_card_eq
  let Sq_syl : Sylow q QG := default
  let Sq : Subgroup G := (Sq_syl : Subgroup QG).map QG.subtype
  have eSq : (Sq_syl : Subgroup QG) ≃* Sq :=
    (Sq_syl : Subgroup QG).equivMapOfInjective QG.subtype Subtype.coe_injective
  have hSq_p : IsPGroup q Sq := Sq_syl.2.map QG.subtype
  have hSq_le_QG : Sq ≤ QG := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hSq_card : Nat.card Sq = q ^ e_pow := by
    rw [← Nat.card_congr eSq.toEquiv]
    have h1 := Sq_syl.card_eq_multiplicity
    rw [hQG_card, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero e_pow hq.out.ne_zero)] at h1
    have hH0 : (Nat.card HG).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hq.out.not_dvd_one (hHG_cop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
    have hqpow : (q ^ e_pow).factorization q = e_pow := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.out.factorization_self, mul_one]
    simp only [Finsupp.coe_add, Pi.add_apply, hH0, zero_add, hqpow] at h1
    exact h1
  have hHGSq_inf : HG ⊓ Sq = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxH, hxS⟩
    rw [Subgroup.mem_bot]
    have hd1 : orderOf x ∣ Nat.card HG := by
      rw [Subgroup.orderOf_coe (⟨x, hxH⟩ : HG)]; exact orderOf_dvd_natCard (⟨x, hxH⟩ : HG)
    obtain ⟨k, hk⟩ := hSq_p.exists_orderOf_eq_pow ⟨x, hxS⟩
    have hd2 : orderOf x ∣ q ^ k := by rw [Subgroup.orderOf_coe (⟨x, hxS⟩ : Sq), hk]
    have hcop_x : (orderOf x).Coprime (q ^ k) := (hHG_cop.coprime_dvd_left hd1).pow_right k
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_x.dvd_of_dvd_mul_left (by simpa using hd2)))
  have hHGSq_eq : HG ⊔ Sq = QG := by
    refine Subgroup.eq_of_le_of_card_ge (sup_le hHG_le_QG hSq_le_QG) ?_
    have hmul := card_sup_mul_card_inf_of_normal HG Sq
    rw [hHGSq_inf, card_bot, mul_one, hSq_card] at hmul
    rw [hmul, hQG_card]
  have hnot_cent : ¬ Sq ≤ Subgroup.centralizer (HG : Set G) := by
    intro hcent
    have hHG_nil : Group.IsNilpotent HG := inferInstance
    have hSq_nil : Group.IsNilpotent Sq := hSq_p.isNilpotent
    have hQG_nil : Group.IsNilpotent QG := by
      rw [← hHGSq_eq]; exact isNilpotent_sup_of_central HG Sq hcent
    have hQG_le_F : QG ≤ F := le_fittingSubgroup
    have hQK_bot : QK = ⊥ := by
      have hmap : QG.map (QuotientGroup.mk' F) = QK := by
        rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective F), top_inf_eq]
      rw [← hmap, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact hQG_le_F
    rw [hQK_bot, card_bot] at hQK_card
    exact hq.out.ne_one hQK_card.symm
  have hex_nc : ∃ s ∈ Sq, ∃ h ∈ HG, s⁻¹ * h * s ≠ h := by
    by_contra hall
    push Not at hall
    apply hnot_cent
    intro s hs h hh
    have h1 := hall s hs h hh
    calc h * s = s * (s⁻¹ * h * s) := by group
      _ = s * h := by rw [h1]
  obtain ⟨s, hsSq, h, hhHG, hsh_ne⟩ := hex_nc
  let h1 : HG := ⟨s⁻¹ * h * s, by simpa using hHG_norm.conj_mem h hhHG s⁻¹⟩
  let h2 : HG := ⟨h, hhHG⟩
  have hdiff : h1 * h2⁻¹ ≠ 1 := fun h0 => hsh_ne (congrArg Subtype.val (mul_inv_eq_one.mp h0))
  obtain ⟨μ, hμ⟩ := exists_linChar_ne_one hdiff
  let Iμ := inertiaSubgroup HG (repOfLinChar μ)
  have hs_not_Iμ : s ∉ Iμ := by
    intro hsI
    have hfix := (mem_inertiaSubgroup_repOfLinChar HG μ s).mp hsI h2
    have harg : conjNormalHom HG s h2 = h1 := Subtype.ext rfl
    rw [harg] at hfix
    apply hμ
    rw [map_mul, map_inv, hfix, mul_inv_cancel]
  have hq_dvd_Iμ : q ∣ Iμ.index := by
    have hne_top : Iμ.subgroupOf Sq ≠ ⊤ := by
      intro htop
      have : (⟨s, hsSq⟩ : Sq) ∈ Iμ.subgroupOf Sq := by rw [htop]; trivial
      exact hs_not_Iμ this
    have hgt1 : 1 < (Iμ.subgroupOf Sq).index := by
      by_contra hle1
      have hpos : 0 < (Iμ.subgroupOf Sq).index := Nat.card_pos
      exact hne_top (Subgroup.index_eq_one.mp (by omega))
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq.out).mp
      (hSq_card ▸ Subgroup.index_dvd_card (Iμ.subgroupOf Sq))
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk; omega
    have hq_dvd_sub : q ∣ (Iμ.subgroupOf Sq).index := by
      rw [hk]; exact dvd_pow_self q hk_ne0
    have hHGSq_norm : (HG ⊔ Sq).Normal := hHGSq_eq.symm ▸ hQG_norm
    exact dvd_trans hq_dvd_sub
      (index_subgroupOf_dvd_of_normal_sup HG Sq Iμ (le_inertiaSubgroup HG (repOfLinChar μ)))
  have hq_cd_QF : q ∈ cd QF := by
    have hex : ∃ d ∈ cd QF, d ≠ 1 := by
      by_contra hall; push Not at hall
      exact hQ_na (isMulCommutative_of_cd_subset_one hall)
    obtain ⟨d, hd, hd1⟩ := hex
    have := sylow_cd_subset_of_squarefree hsq q d hd
    rwa [this.resolve_left hd1] at hd
  obtain ⟨W, _, _, _, θQ, hθQ, hWdim⟩ := hq_cd_QF
  let eF : QF × HF ≃* F := nilpotentMulEquivSylowProdHallCompl F q
  let μHF : HF →* ℂˣ := μ.comp eHG.toMonoidHom
  let φ : Representation ℂ F W := {
    toFun := fun x => (μHF (eF.symm x).2 : ℂ) • θQ (eF.symm x).1
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul]
      apply LinearMap.ext; intro w
      simp [Module.End.mul_apply, smul_smul, mul_comm]
  }
  have hφ_irr : φ.IsIrreducible := by
    let iso : Subrepresentation φ ≃o Subrepresentation θQ := {
      toFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun x w hw => by
          have h1 := S.apply_mem_toSubmodule (eF (x, 1)) hw
          have heq : φ (eF (x, 1)) w = θQ x w := by
            change (μHF (eF.symm (eF (x, 1))).2 : ℂ) • θQ (eF.symm (eF (x, 1))).1 w = θQ x w
            rw [eF.symm_apply_apply]; simp
          rwa [heq] at h1
      }
      invFun := fun S => {
        toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun x w hw => by
          change (μHF (eF.symm x).2 : ℂ) • θQ (eF.symm x).1 w ∈ S.toSubmodule
          exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule (eF.symm x).1 hw)
      }
      left_inv := fun S => by ext; rfl
      right_inv := fun S => by ext; rfl
      map_rel_iff' := fun {_ _} => Iff.rfl
    }
    exact iso.isSimpleOrder_iff.mpr hθQ
  have hIφ_le_Iμ : inertiaSubgroup F φ ≤ Iμ := by
    intro g ⟨eg⟩
    rw [mem_inertiaSubgroup_repOfLinChar]
    intro y
    have hWnt : Nontrivial W := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hWdim]; exact hq.out.pos)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨yF, rfl⟩ := eHG.surjective y
    have heF_snd : ∀ zF : HF, (eF (1, zF)).1 = (eHG zF).1 := fun zF => by
      change (1 : G) * zF.1.1 = zF.1.1; exact one_mul _
    have hφ_y : ∀ (zF : HF) (w : W), φ (eF (1, zF)) w = (μ (eHG zF) : ℂ) • w := fun zF w => by
      change (μHF (eF.symm (eF (1, zF))).2 : ℂ) • θQ (eF.symm (eF (1, zF))).1 w = _
      rw [eF.symm_apply_apply]; simp [μHF]
    obtain ⟨zF, hzF⟩ := eHG.surjective (conjNormalHom HG g (eHG yF))
    have hconj_F : conjNormalHom F g (eF (1, yF)) = eF (1, zF) := by
      apply Subtype.ext
      have h1 : (eF (1, zF)).1 = (eHG zF).1 := heF_snd zF
      have h2 : (eF (1, yF)).1 = (eHG yF).1 := heF_snd yF
      rw [h1, hzF]
      change g⁻¹ * (eF (1, yF)).1 * g = g⁻¹ * (eHG yF).1 * g
      rw [h2]
    have hcomm := IntertwiningMap.isIntertwining φ (conjRep F φ g) eg.toIntertwiningMap (eF (1, yF)) w₀
    change eg.toLinearEquiv (φ (eF (1, yF)) w₀) =
      φ (conjNormalHom F g (eF (1, yF))) (eg.toLinearEquiv w₀) at hcomm
    rw [hφ_y yF w₀, map_smul, hconj_F, hφ_y zF (eg.toLinearEquiv w₀), hzF] at hcomm
    have hew₀ : eg.toLinearEquiv w₀ ≠ 0 := fun h0 =>
      hw₀ (eg.toLinearEquiv.injective (h0.trans (map_zero _).symm))
    have hsub : ((μ (conjNormalHom HG g (eHG yF)) : ℂ) - (μ (eHG yF) : ℂ)) • eg.toLinearEquiv w₀ = 0 := by
      rw [sub_smul, ← hcomm, sub_self]
    exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hew₀))
  obtain ⟨d, hd, hdvd⟩ := exists_dvd_mem_cd_of_normal F φ hφ_irr
  rw [hWdim] at hdvd
  have hIμ_dvd : Iμ.index ∣ (inertiaSubgroup F φ).index := Subgroup.index_dvd_of_le hIφ_le_Iμ
  have hq2_dvd : q * q ∣ d := dvd_trans (mul_dvd_mul (dvd_trans hq_dvd_Iμ hIμ_dvd) dvd_rfl) hdvd
  exact hq.out.ne_one (Nat.isUnit_iff.mp (hsq d hd q hq2_dvd))

end Step4_1

section Step4_2

lemma exists_abelian_inertia_prime_index {G : Type} [Group G] [Finite G]
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r})
    (hQ_na : ¬ IsMulCommutative (nilpotentSylowSub (fittingSubgroup G) q)) :
    let F := fittingSubgroup G
    let HG : Subgroup G := (nilpotentHallCompl F q).map F.subtype
    have : HG.Normal := by
      have hHF_char : (nilpotentHallCompl F q).Characteristic := by
        refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
        ext x; change (orderOf (φ x)).Coprime q ↔ (orderOf x).Coprime q
        rw [φ.orderOf_eq x]
      exact normal_map_subtype_of_characteristic F (nilpotentHallCompl F q)
    let Gbar := G ⧸ HG
    let Qbar : Subgroup Gbar := F.map (QuotientGroup.mk' HG)
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (θ : Representation ℂ Qbar W),
      θ.IsIrreducible ∧ finrank ℂ W = q ∧
      ((inertiaSubgroup Qbar θ).index = p ∨ (inertiaSubgroup Qbar θ).index = r) ∧
      IsMulCommutative ((inertiaSubgroup Qbar θ) ⧸ Qbar.subgroupOf (inertiaSubgroup Qbar θ)) := by
  let F := fittingSubgroup G
  let HF := nilpotentHallCompl F q
  have hHF_char : HF.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    ext x; change (orderOf (φ x)).Coprime q ↔ (orderOf x).Coprime q
    rw [φ.orderOf_eq x]
  let HG : Subgroup G := HF.map F.subtype
  have hHG_norm : HG.Normal := normal_map_subtype_of_characteristic F HF
  let Gbar := G ⧸ HG
  let qH : G →* Gbar := QuotientGroup.mk' HG
  let Qbar : Subgroup Gbar := F.map qH
  have hQbar_norm : Qbar.Normal := Subgroup.Normal.map inferInstance qH (QuotientGroup.mk'_surjective HG)
  have hsq : ∀ d ∈ cd G, Squarefree d := fun d hd =>
    squarefree_of_cd_subset hp.out hq.out hr.out hpq hpr hqr (hcd hd)
  let QF := nilpotentSylowSub F q
  have eQbar : QF ≃* Qbar := by
    let f : QF →* Qbar := {
      toFun := fun x => ⟨qH x.1.1, ⟨x.1.1, x.1.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    }
    refine MulEquiv.ofBijective f ⟨?_, ?_⟩
    · intro a b hab
      have h1 : qH a.1.1 = qH b.1.1 := congrArg Subtype.val hab
      have hmem : a.1.1⁻¹ * b.1.1 ∈ HG := QuotientGroup.eq.mp h1
      obtain ⟨y, hyHF, hy_eq⟩ := hmem
      have hmemF : a.1⁻¹ * b.1 ∈ QF ⊓ HF :=
        ⟨QF.mul_mem (QF.inv_mem a.2) b.2, by
          have : a.1⁻¹ * b.1 = y := Subtype.ext hy_eq.symm
          rwa [this]⟩
      rw [nilpotent_sylow_inf_hallCompl F q, Subgroup.mem_bot] at hmemF
      exact Subtype.ext (inv_mul_eq_one.mp hmemF)
    · rintro ⟨_, x, hxF, rfl⟩
      have hx : (⟨x, hxF⟩ : F) ∈ QF ⊔ HF := by rw [nilpotent_sylow_sup_hallCompl]; trivial
      rw [mem_sup_of_normal_left QF HF] at hx
      obtain ⟨a, haQF, b, hbHF, hab⟩ := hx
      refine ⟨⟨a, haQF⟩, Subtype.ext ?_⟩
      change qH a.1 = qH x
      apply QuotientGroup.eq.mpr
      have heq : a.1⁻¹ * x = b.1 := by
        have hval : a.1 * b.1 = x := congrArg Subtype.val hab
        calc a.1⁻¹ * x = a.1⁻¹ * (a.1 * b.1) := by rw [hval]
          _ = b.1 := by group
      rw [heq]
      exact ⟨b, hbHF, rfl⟩
  have hQbar_p : IsPGroup q Qbar := fun x => by
    obtain ⟨y, rfl⟩ := eQbar.surjective x
    obtain ⟨k, hk⟩ := nilpotentSylowSub_isPGroup F q y
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hq_cd_QF : q ∈ cd QF := by
    have hex : ∃ d ∈ cd QF, d ≠ 1 := by
      by_contra hall; push Not at hall
      exact hQ_na (isMulCommutative_of_cd_subset_one hall)
    obtain ⟨d, hd, hd1⟩ := hex
    have := sylow_cd_subset_of_squarefree hsq q d hd
    rwa [this.resolve_left hd1] at hd
  have hq_cd_Qbar : q ∈ cd Qbar := by rwa [← cd_eq_of_mulEquiv eQbar]
  obtain ⟨W, _, _, _, θ, hθ, hWdim⟩ := hq_cd_Qbar
  obtain ⟨V, _, _, _, ρ, hρ, S₀, hS₀⟩ := exists_irred_lying_over Qbar θ hθ
  have hcl := clifford_one ρ hρ Qbar θ hθ S₀ hS₀
  obtain ⟨m, hm_pos, ⟨eNT⟩, _, hVdim⟩ := hcl.2.2
  have hVcd : finrank ℂ V ∈ cd G :=
    cd_mono_of_surjective qH (QuotientGroup.mk'_surjective HG)
      ⟨V, inferInstance, inferInstance, inferInstance, ρ, hρ, rfl⟩
  have hqm : ¬ q ∣ m := by
    intro hdvd
    have hq2 : q * q ∣ finrank ℂ V := by
      rw [hVdim, hWdim]
      obtain ⟨k, rfl⟩ := hdvd
      exact ⟨(inertiaSubgroup Qbar θ).index * k, by ring⟩
    exact hq.out.ne_one (Nat.isUnit_iff.mp (hsq _ hVcd q hq2))
  let Tbar := inertiaSubgroup Qbar θ
  let ψ : Representation ℂ Tbar (Fin m → W) := {
    toFun := fun t => eNT.toLinearEquiv.toLinearMap ∘ₗ
      (isoCompSubrep ρ Qbar θ).toRepresentation t ∘ₗ eNT.toLinearEquiv.symm.toLinearMap
    map_one' := by
      apply LinearMap.ext; intro f
      change eNT.toLinearEquiv ((isoCompSubrep ρ Qbar θ).toRepresentation 1 (eNT.toLinearEquiv.symm f)) = f
      rw [map_one, Module.End.one_apply, LinearEquiv.apply_symm_apply]
    map_mul' := fun s t => by
      apply LinearMap.ext; intro f
      change eNT.toLinearEquiv ((isoCompSubrep ρ Qbar θ).toRepresentation (s * t) (eNT.toLinearEquiv.symm f)) =
        eNT.toLinearEquiv ((isoCompSubrep ρ Qbar θ).toRepresentation s
          (eNT.toLinearEquiv.symm (eNT.toLinearEquiv ((isoCompSubrep ρ Qbar θ).toRepresentation t
            (eNT.toLinearEquiv.symm f)))))
      rw [map_mul, Module.End.mul_apply, LinearEquiv.symm_apply_apply]
  }
  have hψQ : ∀ (x : Qbar) (f : Fin m → W) (i : Fin m),
      ψ ⟨x.1, le_inertiaSubgroup Qbar θ x.2⟩ f i = θ x (f i) := by
    intro x f i
    let xNT : Qbar.subgroupOf Tbar := ⟨⟨x.1, le_inertiaSubgroup Qbar θ x.2⟩, x.2⟩
    have hcomm := IntertwiningMap.isIntertwining
      ((isoCompSubrep ρ Qbar θ).toRepresentation.comp (Qbar.subgroupOf Tbar).subtype :
        Representation ℂ (Qbar.subgroupOf Tbar) _)
      (diagRep (θ.comp (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup Qbar θ)).toMonoidHom) m)
      eNT.toIntertwiningMap xNT (eNT.toLinearEquiv.symm f)
    have h1 := congrFun hcomm i
    change (eNT.toLinearEquiv ((isoCompSubrep ρ Qbar θ).toRepresentation ⟨x.1, le_inertiaSubgroup Qbar θ x.2⟩
      (eNT.toLinearEquiv.symm f))) i = θ x ((eNT.toLinearEquiv (eNT.toLinearEquiv.symm f)) i) at h1
    rwa [eNT.toLinearEquiv.apply_symm_apply] at h1
  obtain ⟨θ_ext, hext⟩ := bezout_extend Qbar hQbar_p θ hθ hWdim hm_pos hqm ψ hψQ
  have hgall : ∀ d ∈ cd (Tbar ⧸ Qbar.subgroupOf Tbar), Tbar.index * q * d ∈ cd G := by
    intro d hd
    have h1 := gallagher_clifford_cd Qbar θ hθ θ_ext hext d hd
    rw [hWdim] at h1
    exact cd_mono_of_surjective qH (QuotientGroup.mk'_surjective HG) h1
  have hidx_mul_q : Tbar.index * q ∈ ({1, p * q, p * r, q * r} : Set ℕ) := by
    have := hgall 1 (one_mem_cd _)
    rw [mul_one] at this
    exact hcd this
  have hidx_pr : Tbar.index = p ∨ Tbar.index = r := by
    rcases hidx_mul_q with h1 | hpq_eq | hpr_eq | hqr_eq
    · exfalso
      have hq1 : q ∣ 1 := ⟨Tbar.index, by linarith⟩
      exact hq.out.not_dvd_one hq1
    · left; exact Nat.eq_of_mul_eq_mul_right hq.out.pos hpq_eq
    · exfalso
      have hq_dvd : q ∣ p * r := ⟨Tbar.index, by linarith⟩
      rcases hq.out.dvd_mul.mp hq_dvd with hqp | hqr'
      · exact hpq ((hp.out.eq_one_or_self_of_dvd q hqp).resolve_left hq.out.ne_one).symm
      · exact hqr ((hr.out.eq_one_or_self_of_dvd q hqr').resolve_left hq.out.ne_one)
    · right
      rw [Set.mem_singleton_iff] at hqr_eq
      have : Tbar.index * q = r * q := by linarith
      exact Nat.eq_of_mul_eq_mul_right hq.out.pos this
  have hTQ_ab : IsMulCommutative (Tbar ⧸ Qbar.subgroupOf Tbar) := by
    refine isMulCommutative_of_cd_subset_one fun d hd => ?_
    have hmem := hcd (hgall d hd)
    rcases hidx_pr with hp_eq | hr_eq
    · rw [hp_eq] at hmem
      have heq := eq_of_mul_primes_dvd_cd hp.out hq.out hr.out hp.out hq.out hpq hmem (dvd_mul_right _ d)
      have hpos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
      nlinarith
    · rw [hr_eq] at hmem
      have heq := eq_of_mul_primes_dvd_cd hp.out hq.out hr.out hr.out hq.out hqr.symm hmem (dvd_mul_right _ d)
      have hpos : 0 < r * q := Nat.mul_pos hr.out.pos hq.out.pos
      nlinarith
  exact ⟨W, inferInstance, inferInstance, inferInstance, θ, hθ, hWdim, hidx_pr, hTQ_ab⟩

end Step4_2

section Step4_3

lemma quotient_fitting_structure {K : Type} [Group K] [Finite K] [Group.IsSolvable K]
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (_hpr : p ≠ r) (_hqr : q ≠ r)
    (hcd : cd K ⊆ {1, p * q, p * r, q * r})
    (hK_na : ¬ IsMulCommutative K)
    (hC_cyc : IsCyclic (fittingSubgroup K))
    (hC_sq : Squarefree (Nat.card (fittingSubgroup K)))
    (hC_qbot : nilpotentSylowSub (fittingSubgroup K) q = ⊥)
    (A1 : Subgroup K) (hA1_idx : A1.index = p) (hA1_ab : IsMulCommutative A1) :
    let C := fittingSubgroup K
    let Cp : Subgroup K := (nilpotentSylowSub C p).map C.subtype
    let Cp' : Subgroup K := (nilpotentHallCompl C p).map C.subtype
    Cp.Normal ∧ Nat.card Cp = p ∧ Cp ⊔ A1 = ⊤ ∧ Cp ⊓ A1 = ⊥ ∧
    Cp' = C ⊓ A1 ∧ Cp' = Subgroup.centralizer (Cp : Set K) ⊓ A1 ∧
    ¬ q ∣ Nat.card Cp' ∧
    Nat.card (MonoidHom.range (MulAut.conjNormal (H := Cp) : K →* MulAut Cp)) = q * r ∧
    (Cp'.subgroupOf A1).index = q * r := by
  let C := fittingSubgroup K
  have hC_ab : IsMulCommutative C := inferInstance
  have hnot_C_le_A1 : ¬ C ≤ A1 := by
    intro hle
    have hA1_le_C : A1 ≤ C := by
      refine le_trans ?_ (centralizer_fittingSubgroup_le K)
      intro a ha c hc
      have h1 := hA1_ab.is_comm.comm ⟨c, hle hc⟩ ⟨a, ha⟩
      exact congrArg Subtype.val h1
    have hA1_eq_C : A1 = C := le_antisymm hA1_le_C hle
    have hC_idx : C.index = p := by rwa [← hA1_eq_C]
    have hex_nl : ∃ d ∈ cd K, d ≠ 1 := by
      by_contra hall; push Not at hall
      exact hK_na (isMulCommutative_of_cd_subset_one hall)
    obtain ⟨d, ⟨V, _, _, _, ρ, hρ, rfl⟩, hdim_ne1⟩ := hex_nl
    have hVnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (finrank_pos_of_isIrreducible hρ)
    obtain ⟨S₀, hS₀irr⟩ := exists_irred_subrep (ρ.comp C.subtype) hVnt
    obtain ⟨χ, ⟨eχ⟩⟩ := exists_linChar_of_irred_isMulCommutative hS₀irr
    let I := inertiaSubgroup C (repOfLinChar χ)
    have hC_le_I : C ≤ I := le_inertiaSubgroup C (repOfLinChar χ)
    have hI_dvd : I.index ∣ p := by rw [← hC_idx]; exact Subgroup.index_dvd_of_le hC_le_I
    rcases hp.out.eq_one_or_self_of_dvd I.index hI_dvd with hI1 | hIp
    · have hItop : I = ⊤ := Subgroup.index_eq_one.mp hI1
      have hcl := clifford_one ρ hρ C (repOfLinChar χ) (repOfLinChar_isIrreducible χ) S₀ ⟨eχ⟩
      have hIso_top : isoComp ρ C (repOfLinChar χ) = ⊤ := by
        rw [eq_top_iff, ← hcl.2.1]
        refine iSup_le fun g => ?_
        have hg : g ∈ I := by rw [hItop]; trivial
        rw [isoComp_invariant_inertia ρ C (repOfLinChar χ) hg]
      obtain ⟨m, _, ⟨eIm⟩, _, _⟩ := hcl.2.2
      have hscalar : ∀ (c : C) (v : V), ρ c.1 v = (χ c : ℂ) • v := by
        intro c v
        have hvI : v ∈ isoComp ρ C (repOfLinChar χ) := by rw [hIso_top]; trivial
        let z : (isoCompSubrep ρ C (repOfLinChar χ)).toSubmodule := ⟨v, hvI⟩
        let cI : C.subgroupOf I := ⟨⟨c.1, hC_le_I c.2⟩, c.2⟩
        have hcomm_e := IntertwiningMap.isIntertwining _ _ eIm.toIntertwiningMap cI z
        change eIm.toLinearEquiv (((isoCompSubrep ρ C (repOfLinChar χ)).toRepresentation.comp
          (C.subgroupOf I).subtype) cI z) = diagRep ((repOfLinChar χ).comp
          (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup C (repOfLinChar χ))).toMonoidHom)
          m cI (eIm.toLinearEquiv z) at hcomm_e
        have hsc : diagRep ((repOfLinChar χ).comp
            (Subgroup.subgroupOfEquivOfLe (le_inertiaSubgroup C (repOfLinChar χ))).toMonoidHom)
            m cI (eIm.toLinearEquiv z) = (χ c : ℂ) • eIm.toLinearEquiv z := by ext i; rfl
        rw [hsc, ← map_smul] at hcomm_e
        exact congrArg Subtype.val (eIm.toLinearEquiv.injective hcomm_e)
      let Nχ : Subgroup K := χ.ker.map C.subtype
      have hNχ_norm : Nχ.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨c, hc, rfl⟩ := hx
        have hgI : g⁻¹ ∈ I := by rw [hItop]; trivial
        have hfix := (mem_inertiaSubgroup_repOfLinChar C χ g⁻¹).mp hgI c
        have hmem : conjNormalHom C g⁻¹ c ∈ χ.ker := by
          rw [MonoidHom.mem_ker, hfix]; exact hc
        refine ⟨conjNormalHom C g⁻¹ c, hmem, ?_⟩
        simp
      have hNχ_le_ker : Nχ ≤ ρ.ker := by
        rintro _ ⟨c, hc, rfl⟩
        apply LinearMap.ext; intro v
        change ρ c.1 v = v
        rw [hscalar c v, MonoidHom.mem_ker.mp hc]; simp
      let K' := K ⧸ Nχ
      let C' : Subgroup K' := C.map (QuotientGroup.mk' Nχ)
      have hC'_le_cent : C' ≤ Subgroup.center K' := by
        rintro _ ⟨c, hc, rfl⟩
        rw [Subgroup.mem_center_iff]
        intro q'
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Nχ q'
        rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        have hgI : g ∈ I := by rw [hItop]; trivial
        have hfix := (mem_inertiaSubgroup_repOfLinChar C χ g).mp hgI ⟨c, hc⟩
        have hmem : (⟨c, hc⟩ : C)⁻¹ * conjNormalHom C g ⟨c, hc⟩ ∈ χ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hfix, inv_mul_cancel]
        refine ⟨(⟨c, hc⟩ : C)⁻¹ * conjNormalHom C g ⟨c, hc⟩, hmem, ?_⟩
        change c⁻¹ * (g⁻¹ * c * g) = (g * c)⁻¹ * (c * g)
        group
      have hK'C'_cyc : IsCyclic (K' ⧸ C') := by
        have hcardQ : Nat.card (K' ⧸ C') = p := by
          have hcomap : C'.comap (QuotientGroup.mk' Nχ) = C := by
            rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
            have hle : Nχ ≤ C := by rintro _ ⟨c, _, rfl⟩; exact c.2
            exact sup_eq_left.mpr hle
          change C'.index = p
          rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective Nχ), hcomap, hC_idx]
        exact isCyclic_of_prime_card hcardQ
      have hK'_ab : IsMulCommutative K' :=
        (QuotientGroup.mk' C').isMulCommutative_of_isCyclic_of_ker_le_center
          (by rw [QuotientGroup.ker_mk']; exact hC'_le_cent)
      let ρ' : Representation ℂ K' V := QuotientGroup.lift Nχ ρ (fun x hx => hNχ_le_ker hx)
      have hρ'_irr : ρ'.IsIrreducible := by
        let iso : Subrepresentation ρ' ≃o Subrepresentation ρ := {
          toFun := fun S => {
            toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (QuotientGroup.mk' Nχ g) hv
          }
          invFun := fun S => {
            toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun q' v hv => by
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Nχ q'
              exact S.apply_mem_toSubmodule g hv
          }
          left_inv := fun S => by ext; rfl
          right_inv := fun S => by ext; rfl
          map_rel_iff' := fun {_ _} => Iff.rfl
        }
        exact iso.isSimpleOrder_iff.mpr hρ
      have : ρ'.IsIrreducible := hρ'_irr
      exact hdim_ne1 (Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ')
    · have hI_eq_C : I = C := by
        have hmul1 := Subgroup.card_mul_index I
        have hmul2 := Subgroup.card_mul_index C
        rw [hIp] at hmul1; rw [hC_idx] at hmul2
        have hcard_eq : Nat.card I = Nat.card C := Nat.eq_of_mul_eq_mul_right hp.out.pos (hmul1.trans hmul2.symm)
        exact (Subgroup.eq_of_le_of_card_ge hC_le_I hcard_eq.le).symm
      let eCI : I ≃* C := MulEquiv.subgroupCongr hI_eq_C
      let θ_ext : Representation ℂ I ℂ := (repOfLinChar χ).comp eCI.toMonoidHom
      have hp_cd : p ∈ cd K := by
        have h1 := gallagher_clifford_cd C (repOfLinChar χ) (repOfLinChar_isIrreducible χ) θ_ext
          (fun c => rfl) 1 (one_mem_cd _)
        rwa [hIp, Module.finrank_self, mul_one, mul_one] at h1
      rcases hcd hp_cd with h1 | hpq_eq | hpr_eq | hqr_eq
      · exact hp.out.ne_one h1
      · have : 1 = q := Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
        exact hq.out.ne_one this.symm
      · have : 1 = r := Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
        exact hr.out.ne_one this.symm
      · rw [Set.mem_singleton_iff] at hqr_eq
        have hq_dvd : q ∣ p := ⟨r, by linarith⟩
        exact hpq ((hp.out.eq_one_or_self_of_dvd q hq_dvd).resolve_left hq.out.ne_one).symm
  have hCA1_top : C ⊔ A1 = ⊤ := by
    have hgt : A1 < C ⊔ A1 := lt_of_le_of_ne le_sup_right (fun h => hnot_C_le_A1 (h ▸ le_sup_left))
    have hidx_dvd : (C ⊔ A1).index ∣ p := by rw [← hA1_idx]; exact Subgroup.index_dvd_of_le le_sup_right
    have hne : (C ⊔ A1).index ≠ p := by
      intro heq
      have h1 := Subgroup.card_mul_index (C ⊔ A1)
      have h2 := Subgroup.card_mul_index A1
      rw [heq] at h1; rw [hA1_idx] at h2
      have hcard := Nat.eq_of_mul_eq_mul_right hp.out.pos (h1.trans h2.symm)
      have hlt := card_lt_of_lt hgt
      omega
    exact Subgroup.index_eq_one.mp ((hp.out.eq_one_or_self_of_dvd _ hidx_dvd).resolve_right hne)
  have hC_card_inf : Nat.card C = p * Nat.card (C ⊓ A1 : Subgroup K) := by
    have hmul := card_sup_mul_card_inf_of_normal C A1
    rw [hCA1_top, Subgroup.card_top] at hmul
    have hK_card : Nat.card K = Nat.card A1 * p := by rw [← hA1_idx, Subgroup.card_mul_index]
    rw [hK_card] at hmul
    have hpos : 0 < Nat.card A1 := Nat.card_pos
    nlinarith
  let Cp_C := nilpotentSylowSub C p
  let Cp'_C := nilpotentHallCompl C p
  let Cp : Subgroup K := Cp_C.map C.subtype
  let Cp' : Subgroup K := Cp'_C.map C.subtype
  have hCp_norm : Cp.Normal := normal_map_subtype_of_characteristic C Cp_C
  have eCp : Cp_C ≃* Cp := Cp_C.equivMapOfInjective C.subtype Subtype.coe_injective
  have eCp' : Cp'_C ≃* Cp' := Cp'_C.equivMapOfInjective C.subtype Subtype.coe_injective
  have hC_split : Nat.card C = Nat.card Cp * Nat.card Cp' := by
    have h1 := Nat.card_congr (nilpotentMulEquivSylowProdHallCompl C p).toEquiv
    rw [Nat.card_prod, Nat.card_congr eCp.toEquiv, Nat.card_congr eCp'.toEquiv] at h1
    exact h1.symm
  have hCp'_cop : (Nat.card Cp').Coprime p := by
    rw [← Nat.card_congr eCp'.toEquiv]; exact nilpotentHallCompl_card_coprime C p
  have hCp_card : Nat.card Cp = p := by
    obtain ⟨k, hk⟩ := ((nilpotentSylowSub_isPGroup C p).map C.subtype).exists_card_eq
    have hp_dvd_C : p ∣ Nat.card C := ⟨Nat.card (C ⊓ A1 : Subgroup K), hC_card_inf⟩
    have hp_dvd_Cp : p ∣ Nat.card Cp := by
      rw [hC_split] at hp_dvd_C
      exact hCp'_cop.symm.dvd_of_dvd_mul_right hp_dvd_C
    rw [hk] at hp_dvd_Cp ⊢
    match k with
    | 0 => exact absurd hp_dvd_Cp hp.out.not_dvd_one
    | 1 => exact pow_one p
    | m + 2 =>
      exfalso
      have hp2 : p * p ∣ Nat.card C := by
        rw [hC_split, hk]; exact ⟨p ^ m * Nat.card Cp', by ring⟩
      exact hp.out.ne_one (Nat.isUnit_iff.mp (hC_sq p hp2))
  have hCp'_eq : Cp' = C ⊓ A1 := by
    have hle : Cp' ≤ C ⊓ A1 := by
      rintro _ ⟨x, hxCp', rfl⟩
      refine ⟨x.2, ?_⟩
      have hidx_C : (A1.subgroupOf C).index = p := by
        have h1 := Subgroup.card_mul_index (A1.subgroupOf C)
        have hsub : Nat.card (A1.subgroupOf C) = Nat.card (C ⊓ A1 : Subgroup K) := by
          let eqv : (C ⊓ A1 : Subgroup K) ≃ A1.subgroupOf C := {
            toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
          }
          exact (Nat.card_congr eqv).symm
        rw [hsub, hC_card_inf] at h1
        have hpos : 0 < Nat.card (C ⊓ A1 : Subgroup K) := Nat.card_pos
        nlinarith
      have hnorm_sub : (A1.subgroupOf C).Normal := Subgroup.normal_of_isMulCommutative _
      let qA := QuotientGroup.mk' (A1.subgroupOf C)
      have hpow1 : qA x ^ p = 1 := by
        let _ : Fintype (C ⧸ A1.subgroupOf C) := Fintype.ofFinite _
        have hcardQ : Nat.card (C ⧸ A1.subgroupOf C) = p := hidx_C
        rw [← hcardQ, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hcop_x : (orderOf x).Coprime p := hxCp'
      have hd1 : orderOf (qA x) ∣ p := orderOf_dvd_of_pow_eq_one hpow1
      have hd2 : orderOf (qA x) ∣ orderOf x := orderOf_map_dvd qA x
      have hord1 : orderOf (qA x) = 1 :=
        Nat.eq_one_of_dvd_one ((hcop_x.coprime_dvd_left hd2).dvd_of_dvd_mul_left (by simpa using hd1))
      have hq1 : qA x = 1 := orderOf_eq_one_iff.mp hord1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq1
      exact hq1
    have hcard_eq : Nat.card Cp' = Nat.card (C ⊓ A1 : Subgroup K) := by
      rw [hCp_card] at hC_split
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (hC_split.symm.trans hC_card_inf)
    exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
  have hCp_sup_Cp' : Cp ⊔ Cp' = C := by
    have hmap := congrArg (Subgroup.map C.subtype) (nilpotent_sylow_sup_hallCompl C p)
    rw [Subgroup.map_sup] at hmap
    have htop : (⊤ : Subgroup C).map C.subtype = C := by ext x; simp
    rwa [htop] at hmap
  have hCp_inf_A1 : Cp ⊓ A1 = ⊥ := by
    have hle_p : Nat.card (Cp ⊓ A1 : Subgroup K) ∣ p := by
      rw [← hCp_card]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases hp.out.eq_one_or_self_of_dvd _ hle_p with h1 | hp_eq
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have hCp_le : Cp ≤ A1 := by
        have hEq : Cp ⊓ A1 = Cp := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp_eq, hCp_card])
        exact hEq ▸ inf_le_right
      have hC_le : C ≤ A1 := by
        rw [← hCp_sup_Cp']; exact sup_le hCp_le (hCp'_eq ▸ inf_le_right)
      exact hnot_C_le_A1 hC_le
  have hCp_sup_A1 : Cp ⊔ A1 = ⊤ := by
    have h1 : C ≤ Cp ⊔ A1 := by
      rw [← hCp_sup_Cp']; exact sup_le le_sup_left (hCp'_eq ▸ inf_le_right.trans le_sup_right)
    rw [← hCA1_top]
    exact le_antisymm (sup_le (by rintro _ ⟨x, _, rfl⟩; exact Subgroup.mem_sup_left x.2) le_sup_right)
      (sup_le h1 le_sup_right)
  have hCp'_cent : Cp' = Subgroup.centralizer (Cp : Set K) ⊓ A1 := by
    apply le_antisymm
    · refine le_inf ?_ (hCp'_eq ▸ inf_le_right)
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      exact congrArg Subtype.val (hC_ab.is_comm.comm y x)
    · rw [hCp'_eq]
      refine le_inf ?_ inf_le_right
      intro a ⟨haC, haA1⟩
      apply centralizer_fittingSubgroup_le K
      intro c hc
      change c ∈ C at hc
      rw [← hCp_sup_Cp'] at hc
      have hCp_normC : Cp.Normal := hCp_norm
      rw [mem_sup_of_normal_left Cp Cp'] at hc
      obtain ⟨x, hx, y, hy, rfl⟩ := hc
      have hxa : x * a = a * x := haC x hx
      have hya : y * a = a * y := by
        have hyA1 : y ∈ A1 := (hCp'_eq ▸ hy).2
        exact congrArg Subtype.val (hA1_ab.is_comm.comm ⟨y, hyA1⟩ ⟨a, haA1⟩)
      calc x * y * a = x * (y * a) := by group
        _ = x * (a * y) := by rw [hya]
        _ = (x * a) * y := by group
        _ = (a * x) * y := by rw [hxa]
        _ = a * (x * y) := by group
  have hnot_q_Cp' : ¬ q ∣ Nat.card Cp' := by
    intro hq_dvd
    have hq_dvd_C : q ∣ Nat.card C := dvd_trans hq_dvd (hC_split ▸ dvd_mul_left _ _)
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := C) q hq_dvd_C
    have hg_mem : g ∈ nilpotentSylowSub C q := by
      rw [mem_nilpotentSylowSub_iff]; exact ⟨1, by rw [pow_one, ← hg, pow_orderOf_eq_one]⟩
    rw [hC_qbot, Subgroup.mem_bot] at hg_mem
    rw [hg_mem, orderOf_one] at hg
    exact hq.out.ne_one hg.symm
  have hcent_Cp : Subgroup.centralizer (Cp : Set K) = C := by
    apply le_antisymm
    · intro g hg
      have hmem : g ∈ Cp ⊔ A1 := by rw [hCp_sup_A1]; trivial
      rw [mem_sup_of_normal_left Cp A1] at hmem
      obtain ⟨x, hxCp, a, haA1, rfl⟩ := hmem
      have hx_cent : x ∈ Subgroup.centralizer (Cp : Set K) := fun y hy => by
        obtain ⟨x', _, rfl⟩ := hxCp
        obtain ⟨y', _, rfl⟩ := hy
        exact congrArg Subtype.val (hC_ab.is_comm.comm y' x')
      have ha_cent : a ∈ Subgroup.centralizer (Cp : Set K) := by
        have : a = x⁻¹ * (x * a) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx_cent) hg
      have haCp' : a ∈ Cp' := by rw [hCp'_cent]; exact ⟨ha_cent, haA1⟩
      rw [← hCp_sup_Cp']
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxCp) (Subgroup.mem_sup_right haCp')
    · intro c hc x hx
      obtain ⟨x', _, rfl⟩ := hx
      exact congrArg Subtype.val (hC_ab.is_comm.comm x' ⟨c, hc⟩)
  have hconj_range_card :
      Nat.card (MonoidHom.range (MulAut.conjNormal (H := Cp) : K →* MulAut Cp)) = C.index := by
    let φ : K →* MulAut Cp := MulAut.conjNormal (H := Cp)
    have hker : φ.ker = C := by
      rw [← hcent_Cp]
      ext k
      simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro hk x hx
        have h1 : k * x * k⁻¹ = x := congrArg (fun ψ : MulAut Cp => (ψ ⟨x, hx⟩).1) hk
        calc x * k = (k * x * k⁻¹) * k := by rw [h1]
          _ = k * x := by group
      · intro hk
        ext ⟨x, hx⟩
        change k * x * k⁻¹ = x
        calc k * x * k⁻¹ = x * k * k⁻¹ := by rw [hk x hx]
          _ = x := by group
    have e1 := QuotientGroup.quotientKerEquivRange φ
    have e2 := QuotientGroup.quotientMulEquivOfEq hker
    rw [← Nat.card_congr e1.toEquiv, Nat.card_congr e2.toEquiv]
    rfl
  have hC_idx_eq_qr : C.index = q * r := by
    have hCp_cyc : IsCyclic Cp := isCyclic_of_prime_card hCp_card
    have hCp_nt : Nontrivial Cp := Finite.one_lt_card_iff_nontrivial.mp (by rw [hCp_card]; exact hp.out.one_lt)
    obtain ⟨x0, hx0⟩ := exists_ne (1 : Cp)
    have hCp_ab : IsMulCommutative Cp := inferInstance
    let _ : CommGroup Cp := CommGroup.mk (mul_comm := hCp_ab.is_comm.comm)
    obtain ⟨lp, hlp⟩ := exists_linChar_ne_one hx0
    have hlp_inj : Function.Injective lp := by
      rw [injective_iff_map_eq_one]
      have hker_dvd : Nat.card lp.ker ∣ p := by
        rw [← hCp_card]; exact Subgroup.card_subgroup_dvd_card lp.ker
      have hker_ne : lp.ker ≠ ⊤ := fun htop => hlp (by rw [← MonoidHom.mem_ker, htop]; trivial)
      have hker_bot : lp.ker = ⊥ := by
        rcases hp.out.eq_one_or_self_of_dvd _ hker_dvd with h1 | hp_eq
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · exact absurd (Subgroup.eq_top_of_card_eq _ (hp_eq.trans hCp_card.symm)) hker_ne
      intro x hx
      have : x ∈ lp.ker := hx
      rwa [hker_bot, Subgroup.mem_bot] at this
    let eC := nilpotentMulEquivSylowProdHallCompl C p
    let lC : C →* ℂˣ := (lp.comp eCp.toMonoidHom).comp ((MonoidHom.fst Cp_C Cp'_C).comp eC.symm.toMonoidHom)
    have hIl_eq_C : inertiaSubgroup C (repOfLinChar lC) = C := by
      apply le_antisymm
      · intro g hg
        have hmem : g ∈ Cp ⊔ A1 := by rw [hCp_sup_A1]; trivial
        rw [mem_sup_of_normal_left Cp A1] at hmem
        obtain ⟨x, hxCp, a, haA1, rfl⟩ := hmem
        have hxC : x ∈ C := by obtain ⟨x', _, rfl⟩ := hxCp; exact x'.2
        have haI : a ∈ inertiaSubgroup C (repOfLinChar lC) := by
          have : a = x⁻¹ * (x * a) := by group
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (le_inertiaSubgroup C _ hxC)) hg
        have hfix := (mem_inertiaSubgroup_repOfLinChar C lC a).mp haI
        have ha_cent : a ∈ Subgroup.centralizer (Cp : Set K) := by
          intro y hy
          obtain ⟨yC, hyCpC, rfl⟩ := hy
          have hconj_in : a⁻¹ * yC.1 * a ∈ Cp := by
            simpa using hCp_norm.conj_mem yC.1 ⟨yC, hyCpC, rfl⟩ a⁻¹
          obtain ⟨zC, hzCpC, hz_eq⟩ := hconj_in
          have hconjC : conjNormalHom C a yC = zC := Subtype.ext hz_eq.symm
          have hl_eq := hfix yC
          rw [hconjC] at hl_eq
          have hl_Cp : ∀ (u : C) (hu : u ∈ Cp_C), lC u = lp (eCp ⟨u, hu⟩) := fun u hu => by
            have hu_eq : eC (⟨u, hu⟩, 1) = u := by change u * 1 = u; exact mul_one u
            have hsymm : eC.symm u = (⟨u, hu⟩, 1) := eC.symm_apply_eq.mpr hu_eq.symm
            change lp (eCp (eC.symm u).1) = lp (eCp ⟨u, hu⟩)
            rw [hsymm]
          rw [hl_Cp zC hzCpC, hl_Cp yC hyCpC] at hl_eq
          have heq_zy : zC = yC := congrArg Subtype.val (eCp.injective (hlp_inj hl_eq))
          have h1 : a⁻¹ * yC.1 * a = yC.1 := by rw [← hz_eq, heq_zy]; rfl
          calc yC.1 * a = a * (a⁻¹ * yC.1 * a) := by group
            _ = a * yC.1 := by rw [h1]
        have haC : a ∈ C := hcent_Cp ▸ ha_cent
        exact C.mul_mem hxC haC
      · exact le_inertiaSubgroup C (repOfLinChar lC)
    have hC_idx_cd : C.index ∈ cd K := by
      let I := inertiaSubgroup C (repOfLinChar lC)
      let eIC : I ≃* C := MulEquiv.subgroupCongr hIl_eq_C
      have h1 := gallagher_clifford_cd C (repOfLinChar lC) (repOfLinChar_isIrreducible lC)
        ((repOfLinChar lC).comp eIC.toMonoidHom) (fun c => rfl) 1 (one_mem_cd _)
      rw [hIl_eq_C, Module.finrank_self, mul_one, mul_one] at h1
      exact h1
    have hC_idx_ne1 : C.index ≠ 1 := by
      intro h1
      have hCtop : C = ⊤ := Subgroup.index_eq_one.mp h1
      apply hK_na
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a ∈ C := by rw [hCtop]; trivial
      have hb : b ∈ C := by rw [hCtop]; trivial
      exact congrArg Subtype.val (hC_ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    have hnot_p_dvd : ¬ p ∣ C.index := by
      rw [← hconj_range_card]
      have hdvd : Nat.card (MonoidHom.range (MulAut.conjNormal (H := Cp) : K →* MulAut Cp)) ∣
          Nat.card (MulAut Cp) := Subgroup.card_subgroup_dvd_card _
      have hAut_card : Nat.card (MulAut Cp) = p - 1 := by
        rw [Nat.card_congr (hCp_cyc.mulAutMulEquiv Cp).toEquiv, hCp_card, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
      intro hp_dvd
      have h1 : p ∣ p - 1 := dvd_trans hp_dvd (hAut_card ▸ hdvd)
      have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) h1
      have hp2 := hp.out.two_le
      omega
    rcases hcd hC_idx_cd with h1 | hpq_eq | hpr_eq | hqr_eq
    · exact absurd h1 hC_idx_ne1
    · exact absurd (hpq_eq ▸ dvd_mul_right p q) hnot_p_dvd
    · exact absurd (hpr_eq ▸ dvd_mul_right p r) hnot_p_dvd
    · exact Set.mem_singleton_iff.mp hqr_eq
  have hCp'_A1_idx : (Cp'.subgroupOf A1).index = q * r := by
    have h1 := Subgroup.card_mul_index (Cp'.subgroupOf A1)
    have h2 : Nat.card (Cp'.subgroupOf A1) = Nat.card Cp' := by
      have hle : Cp' ≤ A1 := hCp'_eq ▸ inf_le_right
      let eqv : Cp' ≃ Cp'.subgroupOf A1 := {
        toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      exact (Nat.card_congr eqv).symm
    have hK1 : Nat.card K = Nat.card A1 * p := by rw [← hA1_idx, Subgroup.card_mul_index]
    have hK2 : Nat.card K = Nat.card C * (q * r) := by rw [← hC_idx_eq_qr, Subgroup.card_mul_index]
    rw [hC_split, hCp_card] at hK2
    have hA1_card : Nat.card A1 = Nat.card Cp' * (q * r) := by
      have hpos : 0 < p := hp.out.pos
      nlinarith
    rw [h2, hA1_card] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  rw [hC_idx_eq_qr] at hconj_range_card
  exact ⟨hCp_norm, hCp_card, hCp_sup_A1, hCp_inf_A1, hCp'_eq, hCp'_cent, hnot_q_Cp',
    hconj_range_card, hCp'_A1_idx⟩

end Step4_3

section Step4_4

lemma step4_orbit_counting_contradiction {K U : Type} [Group K] [Finite K]
    [CommGroup U] [Finite U] [MulDistribMulAction K U]
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (Cp Cp' A1 Bq Br : Subgroup K) [hCp_norm : Cp.Normal]
    (hCp_card : Nat.card Cp = p) (hCp_sup_A1 : Cp ⊔ A1 = ⊤)
    (hA1_ab : IsMulCommutative A1)
    (hCp'_cent : Cp' = Subgroup.centralizer (Cp : Set K) ⊓ A1)
    (hnot_q_Cp' : ¬ q ∣ Nat.card Cp')
    (hBq_p : IsPGroup q Bq) (hBq_card : Nat.card Bq = q)
    (hBq_le_A1 : Bq ≤ A1) (hBr_le_A1 : Br ≤ A1)
    (hBq_sylK : ∃ P : Sylow q K, (P : Subgroup K) = Bq)
    (hBr_sylK : ∃ P : Sylow r K, (P : Subgroup K) = Br)
    (hBq_Br_comm : ∀ b ∈ Bq, ∀ c ∈ Br, b * c = c * b)
    (hU_nt : Nontrivial U) (hU_pow : ∀ u : U, u ^ q = 1)
    (hCp_free : ∀ u : U, (∀ c ∈ Cp, c • u = u) → u = 1)
    (hqr_dvd_n :
      let _ : Module (ZMod q) (Additive U) := zmodModuleOfPowEqOne hU_pow
      q * r ∣ Module.finrank (ZMod q) (Additive U))
    (hstab_idx : ∀ u : U, u ≠ 1 →
      (MulAction.stabilizer K u).index = p * q ∨ (MulAction.stabilizer K u).index = p * r) :
    False := by
  classical
  let _ : Module (ZMod q) (Additive U) := zmodModuleOfPowEqOne hU_pow
  let n := Module.finrank (ZMod q) (Additive U)
  have hU_card : Nat.card U = q ^ n := card_eq_pow_finrank_zmod
  let Uq : Subgroup U := {
    carrier := { u : U | ∀ b ∈ Bq, b • u = u }
    mul_mem' := fun {u₁ u₂} h₁ h₂ b hb => by rw [smul_mul', h₁ b hb, h₂ b hb]
    one_mem' := fun b _ => smul_one b
    inv_mem' := fun {u} hu b hb => by rw [smul_inv', hu b hb]
  }
  let Ur : Subgroup U := {
    carrier := { u : U | ∀ b ∈ Br, b • u = u }
    mul_mem' := fun {u₁ u₂} h₁ h₂ b hb => by rw [smul_mul', h₁ b hb, h₂ b hb]
    one_mem' := fun b _ => smul_one b
    inv_mem' := fun {u} hu b hb => by rw [smul_inv', hu b hb]
  }
  have hUq_inf_Ur : Uq ⊓ Ur = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨huq, hur⟩
    rw [Subgroup.mem_bot]
    by_contra hu1
    let IK := MulAction.stabilizer K u
    have hBq_le : Bq ≤ IK := fun b hb => huq b hb
    have hBr_le : Br ≤ IK := fun b hb => hur b hb
    obtain ⟨Pq, hPq⟩ := hBq_sylK
    obtain ⟨Pr, hPr⟩ := hBr_sylK
    have hidx_ne : IK.index ≠ 0 := Nat.card_pos.ne'
    have hnot_q : ¬ q ∣ IK.index := by
      intro hq_dvd
      have hcard_mul := Subgroup.card_mul_index IK
      have hBq_dvd : Nat.card Bq ∣ Nat.card IK := Subgroup.card_dvd_of_le hBq_le
      have hfac := Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne' |>.mpr hBq_dvd q
      have hPq_fac : (Nat.card Bq).factorization q = (Nat.card K).factorization q := by
        rw [← hPq, Pq.card_eq_multiplicity, Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul, hq.out.factorization_self, mul_one]
      have hmul_fac : (Nat.card K).factorization q =
          (Nat.card IK).factorization q + IK.index.factorization q := by
        rw [← hcard_mul, Nat.factorization_mul Nat.card_pos.ne' hidx_ne]; rfl
      have hidx_pos : 1 ≤ IK.index.factorization q :=
        (hq.out.dvd_iff_one_le_factorization hidx_ne).mp hq_dvd
      omega
    have hnot_r : ¬ r ∣ IK.index := by
      intro hr_dvd
      have hcard_mul := Subgroup.card_mul_index IK
      have hBr_dvd : Nat.card Br ∣ Nat.card IK := Subgroup.card_dvd_of_le hBr_le
      have hfac := Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne' |>.mpr hBr_dvd r
      have hPr_fac : (Nat.card Br).factorization r = (Nat.card K).factorization r := by
        rw [← hPr, Pr.card_eq_multiplicity, Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul, hr.out.factorization_self, mul_one]
      have hmul_fac : (Nat.card K).factorization r =
          (Nat.card IK).factorization r + IK.index.factorization r := by
        rw [← hcard_mul, Nat.factorization_mul Nat.card_pos.ne' hidx_ne]; rfl
      have hidx_pos : 1 ≤ IK.index.factorization r :=
        (hr.out.dvd_iff_one_le_factorization hidx_ne).mp hr_dvd
      omega
    rcases hstab_idx u hu1 with hpq_eq | hpr_eq
    · exact hnot_q (hpq_eq ▸ dvd_mul_left q p)
    · exact hnot_r (hpr_eq ▸ dvd_mul_left r p)
  have hUr_bot : Ur = ⊥ := by
    let _ : MulAction Bq Ur := {
      smul := fun b u => ⟨b.1 • u.1, fun c hc => by
        rw [← mul_smul, ← hBq_Br_comm b.1 b.2 c hc, mul_smul, u.2 c hc]⟩
      one_smul := fun u => Subtype.ext (one_smul K u.1)
      mul_smul := fun b₁ b₂ u => Subtype.ext (mul_smul b₁.1 b₂.1 u.1)
    }
    have hmod := hBq_p.card_modEq_card_fixedPoints Ur
    have hfix_card : Nat.card (MulAction.fixedPoints Bq Ur) = 1 := by
      have hsub : Subsingleton (MulAction.fixedPoints Bq Ur) := ⟨fun a b => by
        have ha : a.1.1 = 1 := by
          have hmem : a.1.1 ∈ Uq ⊓ Ur := ⟨fun x hx => congrArg Subtype.val (a.2 ⟨x, hx⟩), a.1.2⟩
          rwa [hUq_inf_Ur, Subgroup.mem_bot] at hmem
        have hb : b.1.1 = 1 := by
          have hmem : b.1.1 ∈ Uq ⊓ Ur := ⟨fun x hx => congrArg Subtype.val (b.2 ⟨x, hx⟩), b.1.2⟩
          rwa [hUq_inf_Ur, Subgroup.mem_bot] at hmem
        exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
      have : Nonempty (MulAction.fixedPoints Bq Ur) := ⟨⟨1, fun b => Subtype.ext (smul_one b.1)⟩⟩
      exact Nat.card_unique
    rw [hfix_card] at hmod
    have hUr_p : IsPGroup q Ur := fun u => ⟨1, by rw [pow_one]; exact Subtype.ext (hU_pow u.1)⟩
    obtain ⟨k, hk⟩ := hUr_p.exists_card_eq
    match k with
    | 0 => exact Subgroup.eq_bot_of_card_eq Ur (hk.trans (pow_zero q))
    | m + 1 =>
      exfalso
      have hq_dvd_Ur : q ∣ Nat.card Ur := hk ▸ dvd_pow_self q (Nat.succ_ne_zero m)
      have hmod0 : Nat.card Ur ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hq_dvd_Ur
      have h10 : 1 ≡ 0 [MOD q] := hmod.symm.trans hmod0
      exact hq.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h10)
  have hex_uniq : ∀ u : U, u ≠ 1 → ∃! c : Cp, c.1⁻¹ • u ∈ Uq := by
    intro u hu1
    let IK := MulAction.stabilizer K u
    have hidx_ne : IK.index ≠ 0 := Nat.card_pos.ne'
    have hIK_pr : IK.index = p * r := by
      rcases hstab_idx u hu1 with hpq_eq | hpr_eq
      · exfalso
        have hnot_r : ¬ r ∣ IK.index := by
          rw [hpq_eq]
          intro hr_dvd
          rcases hr.out.dvd_mul.mp hr_dvd with hrp | hrq
          · exact hpr ((hp.out.eq_one_or_self_of_dvd r hrp).resolve_left hr.out.ne_one).symm
          · exact hqr ((hq.out.eq_one_or_self_of_dvd r hrq).resolve_left hr.out.ne_one).symm
        let Sr_IK : Sylow r IK := default
        let Sr_K_sub : Subgroup K := (Sr_IK : Subgroup IK).map IK.subtype
        have eSr : (Sr_IK : Subgroup IK) ≃* Sr_K_sub :=
          (Sr_IK : Subgroup IK).equivMapOfInjective IK.subtype Subtype.coe_injective
        have hSr_p : IsPGroup r Sr_K_sub := Sr_IK.2.map IK.subtype
        have hSr_card : Nat.card Sr_K_sub = r ^ (Nat.card K).factorization r := by
          rw [← Nat.card_congr eSr.toEquiv, Sr_IK.card_eq_multiplicity]
          have hcard_mul := Subgroup.card_mul_index IK
          have hr0 : IK.index.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_r
          rw [← hcard_mul, Nat.factorization_mul Nat.card_pos.ne' hidx_ne]
          simp [hr0]
        obtain ⟨P_IK, hP_IK_le⟩ := hSr_p.exists_le_sylow
        have hP_IK_eq : (P_IK : Subgroup K) = Sr_K_sub :=
          (Subgroup.eq_of_le_of_card_ge hP_IK_le (by rw [P_IK.card_eq_multiplicity, hSr_card])).symm
        obtain ⟨Pr, hPr⟩ := hBr_sylK
        obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Pr P_IK
        have hk_mem : k ∈ Cp ⊔ A1 := by rw [hCp_sup_A1]; trivial
        rw [mem_sup_of_normal_left Cp A1] at hk_mem
        obtain ⟨c, hcCp, a, haA1, rfl⟩ := hk_mem
        have hc_inv_u_Ur : c⁻¹ • u ∈ Ur := by
          intro b hbBr
          have hba : a * b * a⁻¹ = b := by
            have hcomm : a * b = b * a :=
              congrArg Subtype.val (hA1_ab.is_comm.comm ⟨a, haA1⟩ ⟨b, hBr_le_A1 hbBr⟩)
            calc a * b * a⁻¹ = b * a * a⁻¹ := by rw [hcomm]
              _ = b := by group
          have hconj_in : c * b * c⁻¹ ∈ IK := by
            have h1 : (c * a) * b * (c * a)⁻¹ = c * b * c⁻¹ := by
              calc (c * a) * b * (c * a)⁻¹ = c * (a * b * a⁻¹) * c⁻¹ := by group
                _ = c * b * c⁻¹ := by rw [hba]
            rw [← h1]
            have hmem1 : (c * a) * b * (c * a)⁻¹ ∈ (((c * a) • Pr : Sylow r K) : Subgroup K) := by
              rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
              exact ⟨b, hPr ▸ hbBr, rfl⟩
            rw [hk, hP_IK_eq] at hmem1
            obtain ⟨y, _, hy⟩ := hmem1
            rw [← hy]
            exact y.2
          have hfix : (c * b * c⁻¹) • u = u := hconj_in
          calc b • (c⁻¹ • u) = c⁻¹ • ((c * b * c⁻¹) • u) := by
                rw [← mul_smul, ← mul_smul]; congr 1; group
            _ = c⁻¹ • u := by rw [hfix]
        rw [hUr_bot, Subgroup.mem_bot] at hc_inv_u_Ur
        have : u = c • (c⁻¹ • u) := by rw [← mul_smul, mul_inv_cancel, one_smul]
        rw [hc_inv_u_Ur, smul_one] at this
        exact hu1 this
      · exact hpr_eq
    have hnot_q : ¬ q ∣ IK.index := by
      rw [hIK_pr]
      intro hq_dvd
      rcases hq.out.dvd_mul.mp hq_dvd with hqp | hqr'
      · exact hpq ((hp.out.eq_one_or_self_of_dvd q hqp).resolve_left hq.out.ne_one).symm
      · exact hqr ((hr.out.eq_one_or_self_of_dvd q hqr').resolve_left hq.out.ne_one)
    let Sq_IK : Sylow q IK := default
    let Sq_K_sub : Subgroup K := (Sq_IK : Subgroup IK).map IK.subtype
    have eSq : (Sq_IK : Subgroup IK) ≃* Sq_K_sub :=
      (Sq_IK : Subgroup IK).equivMapOfInjective IK.subtype Subtype.coe_injective
    have hSq_p : IsPGroup q Sq_K_sub := Sq_IK.2.map IK.subtype
    have hSq_card : Nat.card Sq_K_sub = q ^ (Nat.card K).factorization q := by
      rw [← Nat.card_congr eSq.toEquiv, Sq_IK.card_eq_multiplicity]
      have hcard_mul := Subgroup.card_mul_index IK
      have hq0 : IK.index.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_q
      rw [← hcard_mul, Nat.factorization_mul Nat.card_pos.ne' hidx_ne]
      simp [hq0]
    obtain ⟨P_IK, hP_IK_le⟩ := hSq_p.exists_le_sylow
    have hP_IK_eq : (P_IK : Subgroup K) = Sq_K_sub :=
      (Subgroup.eq_of_le_of_card_ge hP_IK_le (by rw [P_IK.card_eq_multiplicity, hSq_card])).symm
    obtain ⟨Pq, hPq⟩ := hBq_sylK
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Pq P_IK
    have hk_mem : k ∈ Cp ⊔ A1 := by rw [hCp_sup_A1]; trivial
    rw [mem_sup_of_normal_left Cp A1] at hk_mem
    obtain ⟨c0, hc0, a0, ha0, rfl⟩ := hk_mem
    have hc0_in : c0⁻¹ • u ∈ Uq := by
      intro b hbBq
      have hba : a0 * b * a0⁻¹ = b := by
        have hcomm : a0 * b = b * a0 :=
          congrArg Subtype.val (hA1_ab.is_comm.comm ⟨a0, ha0⟩ ⟨b, hBq_le_A1 hbBq⟩)
        calc a0 * b * a0⁻¹ = b * a0 * a0⁻¹ := by rw [hcomm]
          _ = b := by group
      have hconj_in : c0 * b * c0⁻¹ ∈ IK := by
        have h1 : (c0 * a0) * b * (c0 * a0)⁻¹ = c0 * b * c0⁻¹ := by
          calc (c0 * a0) * b * (c0 * a0)⁻¹ = c0 * (a0 * b * a0⁻¹) * c0⁻¹ := by group
            _ = c0 * b * c0⁻¹ := by rw [hba]
        rw [← h1]
        have hmem1 : (c0 * a0) * b * (c0 * a0)⁻¹ ∈ (((c0 * a0) • Pq : Sylow q K) : Subgroup K) := by
          rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
          exact ⟨b, hPq ▸ hbBq, rfl⟩
        rw [hk, hP_IK_eq] at hmem1
        obtain ⟨y, _, hy⟩ := hmem1
        rw [← hy]
        exact y.2
      have hfix : (c0 * b * c0⁻¹) • u = u := hconj_in
      calc b • (c0⁻¹ • u) = c0⁻¹ • ((c0 * b * c0⁻¹) • u) := by
            rw [← mul_smul, ← mul_smul]; congr 1; group
        _ = c0⁻¹ • u := by rw [hfix]
    refine ⟨⟨c0, hc0⟩, hc0_in, fun c1 hc1_in => ?_⟩
    by_contra hne
    let v : U := c0⁻¹ • u
    have hv1 : v ≠ 1 := fun h0 => hu1 (by
      have : u = c0 • v := by simp [v, ← mul_smul]
      rw [h0, smul_one] at this; exact this)
    let c : Cp := ⟨c0, hc0⟩⁻¹ * c1
    have hc_ne1 : c ≠ 1 := fun h0 => hne (inv_mul_eq_one.mp h0).symm
    have hv_Uq : v ∈ Uq := hc0_in
    have hcv_Uq : c.1⁻¹ • v ∈ Uq := by
      have heq : c.1⁻¹ • v = c1.1⁻¹ • u := by
        have hc1 : c.1 = c0⁻¹ * c1.1 := rfl
        rw [hc1]; dsimp only [v]; rw [← mul_smul]; congr 1; group
      rwa [heq]
    have hBq_nt : Nontrivial Bq := Finite.one_lt_card_iff_nontrivial.mp (by rw [hBq_card]; exact hq.out.one_lt)
    obtain ⟨b, hb1⟩ := exists_ne (1 : Bq)
    have hb_not_cent : b.1 ∉ Subgroup.centralizer (Cp : Set K) := by
      intro hbC
      have hbA1 : b.1 ∈ A1 := hBq_le_A1 b.2
      have hbCp' : b.1 ∈ Cp' := by rw [hCp'_cent]; exact ⟨hbC, hbA1⟩
      have hd1 : orderOf b.1 ∣ Nat.card Cp' := by
        rw [Subgroup.orderOf_coe (⟨b.1, hbCp'⟩ : Cp')]; exact orderOf_dvd_natCard (⟨b.1, hbCp'⟩ : Cp')
      have hd2 : orderOf b.1 ∣ q := by
        rw [Subgroup.orderOf_coe b, ← hBq_card]; exact orderOf_dvd_natCard b
      rcases hq.out.eq_one_or_self_of_dvd _ hd2 with h1 | hq_eq
      · exact hb1 (Subtype.ext (orderOf_eq_one_iff.mp h1))
      · exact hnot_q_Cp' (hq_eq ▸ hd1)
    let c' : K := c.1 * b.1 * c.1⁻¹ * b.1⁻¹
    have hc'_Cp : c' ∈ Cp := by
      have h1 : b.1 * c.1⁻¹ * b.1⁻¹ ∈ Cp := hCp_norm.conj_mem c.1⁻¹ (Cp.inv_mem c.2) b.1
      have : c' = c.1 * (b.1 * c.1⁻¹ * b.1⁻¹) := by dsimp only [c']; group
      rw [this]; exact Cp.mul_mem c.2 h1
    have hc'_ne1 : c' ≠ 1 := by
      intro h0
      have hcomm_bc : c.1 * b.1 = b.1 * c.1 := by
        calc c.1 * b.1 = c' * (b.1 * c.1) := by dsimp only [c']; group
          _ = b.1 * c.1 := by rw [h0, one_mul]
      have hgen : Subgroup.zpowers c = ⊤ := by
        have hdvd : Nat.card (Subgroup.zpowers c) ∣ p := by
          rw [← hCp_card]; exact Subgroup.card_subgroup_dvd_card _
        have hgt1 : 1 < Nat.card (Subgroup.zpowers c) := by
          have : Nontrivial (Subgroup.zpowers c) :=
            ⟨⟨⟨c, Subgroup.mem_zpowers c⟩, 1, fun h => hc_ne1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card_iff_nontrivial.mpr this
        have heq_p : Nat.card (Subgroup.zpowers c) = p :=
          (hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
        exact Subgroup.eq_top_of_card_eq _ (heq_p.trans hCp_card.symm)
      apply hb_not_cent
      intro x hx
      have hx_mem : (⟨x, hx⟩ : Cp) ∈ Subgroup.zpowers c := by rw [hgen]; trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
      have hxk : x = c.1 ^ k := by
        have := congrArg Subtype.val hk.symm
        simpa using this
      rw [hxk]
      have hconj_c : b.1 * c.1 * b.1⁻¹ = c.1 := by
        calc b.1 * c.1 * b.1⁻¹ = c.1 * b.1 * b.1⁻¹ := by rw [hcomm_bc]
          _ = c.1 := by group
      have hconj_pow : b.1 * c.1 ^ k * b.1⁻¹ = c.1 ^ k := by
        have := map_zpow (MulAut.conj b.1) c.1 k
        simpa [MulAut.conj_apply, hconj_c] using this
      calc c.1 ^ k * b.1 = (b.1 * c.1 ^ k * b.1⁻¹) * b.1 := by rw [hconj_pow]
        _ = b.1 * c.1 ^ k := by group
    have hc'_fix_v : c' • v = v := by
      have hbv : b.1 • v = v := hv_Uq b.1 b.2
      have hbinv_v : b.1⁻¹ • v = v := by
        calc b.1⁻¹ • v = b.1⁻¹ • (b.1 • v) := by rw [hbv]
          _ = v := by rw [← mul_smul, inv_mul_cancel, one_smul]
      have hbcv : b.1 • (c.1⁻¹ • v) = c.1⁻¹ • v := hcv_Uq b.1 b.2
      calc c' • v = c.1 • (b.1 • (c.1⁻¹ • (b.1⁻¹ • v))) := by
            simp only [c', mul_smul]
        _ = c.1 • (b.1 • (c.1⁻¹ • v)) := by rw [hbinv_v]
        _ = c.1 • (c.1⁻¹ • v) := by rw [hbcv]
        _ = v := by rw [← mul_smul, mul_inv_cancel, one_smul]
    have hCp_fix_v : ∀ x ∈ Cp, x • v = v := by
      let c'Cp : Cp := ⟨c', hc'_Cp⟩
      have hgen : Subgroup.zpowers c'Cp = ⊤ := by
        have hdvd : Nat.card (Subgroup.zpowers c'Cp) ∣ p := by
          rw [← hCp_card]; exact Subgroup.card_subgroup_dvd_card _
        have hgt1 : 1 < Nat.card (Subgroup.zpowers c'Cp) := by
          have : Nontrivial (Subgroup.zpowers c'Cp) :=
            ⟨⟨⟨c'Cp, Subgroup.mem_zpowers c'Cp⟩, 1, fun h => hc'_ne1 (congrArg (fun z => z.1.1) h)⟩⟩
          exact Finite.one_lt_card_iff_nontrivial.mpr this
        exact Subgroup.eq_top_of_card_eq _
          (((hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)).trans hCp_card.symm)
      intro x hx
      have hx_mem : (⟨x, hx⟩ : Cp) ∈ Subgroup.zpowers c'Cp := by rw [hgen]; trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
      have hxk : x = c' ^ k := by
        have := congrArg Subtype.val hk.symm
        simpa [c'Cp] using this
      rw [hxk]
      have hmem_stab : c' ∈ MulAction.stabilizer K v := hc'_fix_v
      exact Subgroup.zpow_mem _ hmem_stab k
    exact hv1 (hCp_free v hCp_fix_v)
  let eqv : Cp × { v : Uq // v ≠ 1 } ≃ { u : U // u ≠ 1 } := {
    toFun := fun x => ⟨x.1.1 • x.2.1.1, fun h0 => x.2.2 (Subtype.ext (by
      have : x.2.1.1 = x.1.1⁻¹ • (x.1.1 • x.2.1.1) := by rw [← mul_smul, inv_mul_cancel, one_smul]
      rw [h0, smul_one] at this; exact this))⟩
    invFun := fun u =>
      let c := Classical.choose (hex_uniq u.1 u.2)
      let hc := (Classical.choose_spec (hex_uniq u.1 u.2)).1
      (c, ⟨⟨c.1⁻¹ • u.1, hc⟩, fun h0 => u.2 (by
        have h1 : c.1⁻¹ • u.1 = 1 := congrArg Subtype.val h0
        have : u.1 = c.1 • (c.1⁻¹ • u.1) := by rw [← mul_smul, mul_inv_cancel, one_smul]
        rw [h1, smul_one] at this; exact this)⟩)
    left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by
      dsimp only
      have hu1 : c.1 • v.1 ≠ 1 := fun h0 => hv (Subtype.ext (by
        have : v.1 = c.1⁻¹ • (c.1 • v.1) := by rw [← mul_smul, inv_mul_cancel, one_smul]
        rw [h0, smul_one] at this; exact this))
      have hspec := Classical.choose_spec (hex_uniq (c.1 • v.1) hu1)
      have hc_eq : Classical.choose (hex_uniq (c.1 • v.1) hu1) = c := by
        have hmem : c.1⁻¹ • (c.1 • v.1) ∈ Uq := by
          rw [← mul_smul, inv_mul_cancel, one_smul]; exact v.2
        exact (hspec.2 c hmem).symm
      refine Prod.ext hc_eq ?_
      apply Subtype.ext; apply Subtype.ext
      change (Classical.choose (hex_uniq (c.1 • v.1) hu1)).1⁻¹ • (c.1 • v.1) = v.1
      rw [hc_eq, ← mul_smul, inv_mul_cancel, one_smul]
    right_inv := fun ⟨u, hu⟩ => by
      dsimp only
      apply Subtype.ext
      change (Classical.choose (hex_uniq u hu)).1 • ((Classical.choose (hex_uniq u hu)).1⁻¹ • u) = u
      rw [← mul_smul, mul_inv_cancel, one_smul]
  }
  have hcard_sub1 : ∀ (T : Type) [One T] [Finite T], Nat.card { x : T // x ≠ 1 } = Nat.card T - 1 := by
    intro T _ _
    let _ : Fintype T := Fintype.ofFinite T
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card { x : T // x ≠ 1 } = (Finset.univ.erase (1 : T)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
  have hcount : Nat.card U - 1 = p * (Nat.card Uq - 1) := by
    have h1 := Nat.card_congr eqv
    rw [Nat.card_prod, hCp_card, hcard_sub1 Uq, hcard_sub1 U] at h1
    exact h1.symm
  have hUq_pow : ∀ v : Uq, v ^ q = 1 := fun v => Subtype.ext (hU_pow v.1)
  let _ : Module (ZMod q) (Additive Uq) := zmodModuleOfPowEqOne hUq_pow
  let nq := Module.finrank (ZMod q) (Additive Uq)
  have hUq_card : Nat.card Uq = q ^ nq := card_eq_pow_finrank_zmod
  rw [hU_card, hUq_card] at hcount
  have hnq_pos : 0 < nq := by
    by_contra h0
    have hnq0 : nq = 0 := by omega
    rw [hnq0, pow_zero] at hcount
    simp only [Nat.sub_self, mul_zero] at hcount
    have hU_gt1 : 1 < Nat.card U := Finite.one_lt_card_iff_nontrivial.mpr hU_nt
    rw [hU_card] at hU_gt1
    omega
  obtain ⟨k, e, hk_pr, hn_eq⟩ := prime_pow_of_prime_quot hq.out hp.out hnq_pos hcount
  have hqr_k : q * r ∣ k ^ (e + 1) := by
    have h1 : q * r ∣ n := hqr_dvd_n
    rwa [← hn_eq]
  have hq_dvd_k : q ∣ k := hq.out.dvd_of_dvd_pow (dvd_trans (dvd_mul_right q r) hqr_k)
  have hr_dvd_k : r ∣ k := hr.out.dvd_of_dvd_pow (dvd_trans (dvd_mul_left r q) hqr_k)
  have hqk : q = k := (hk_pr.eq_one_or_self_of_dvd q hq_dvd_k).resolve_left hq.out.ne_one
  have hrk : r = k := (hk_pr.eq_one_or_self_of_dvd r hr_dvd_k).resolve_left hr.out.ne_one
  exact hqr (hqk.trans hrk.symm)

lemma step4_contradiction {Gbar K : Type} [Group Gbar] [Finite Gbar] [Group K] [Finite K]
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcdG : cd Gbar ⊆ {1, p * q, p * r, q * r})
    (Qbar : Subgroup Gbar) [hQbar_norm : Qbar.Normal] (hQbar_p : IsPGroup q Qbar)
    (eQuot : Gbar →* K) (heQuot_surj : Function.Surjective eQuot) (heQuot_ker : eQuot.ker = Qbar)
    {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀] [FiniteDimensional ℂ W₀]
    (θ : Representation ℂ Qbar W₀)
    (A1 : Subgroup K) (hA1_ab : IsMulCommutative A1) (hT_eq : inertiaSubgroup Qbar θ = A1.comap eQuot)
    (Cp Cp' : Subgroup K) [hCp_norm : Cp.Normal]
    (hCp_card : Nat.card Cp = p)
    (hCp_sup_A1 : Cp ⊔ A1 = ⊤) (hCp_inf_A1 : Cp ⊓ A1 = ⊥)
    (hCp'_cent : Cp' = Subgroup.centralizer (Cp : Set K) ⊓ A1)
    (hnot_q_Cp' : ¬ q ∣ Nat.card Cp')
    (hconj_qr : Nat.card (MonoidHom.range (MulAut.conjNormal (H := Cp) : K →* MulAut Cp)) = q * r)
    (hCp'_A1_idx : (Cp'.subgroupOf A1).index = q * r) : False := by
  classical
  let Q' : Subgroup Gbar := ⁅Qbar, Qbar⁆
  have hQ'_norm : Q'.Normal := Subgroup.commutator_normal Qbar Qbar
  let G0 := Gbar ⧸ Q'
  let q0 : Gbar →* G0 := QuotientGroup.mk' Q'
  let U0 : Subgroup G0 := Qbar.map q0
  have hU0_norm : U0.Normal := Subgroup.Normal.map hQbar_norm q0 (QuotientGroup.mk'_surjective Q')
  have hU0_p : IsPGroup q U0 := hQbar_p.map q0
  have hU0_ab : IsMulCommutative U0 := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    obtain ⟨x, hx, hxa⟩ := a.2
    obtain ⟨y, hy, hyb⟩ := b.2
    change a.1 * b.1 = b.1 * a.1
    rw [← hxa, ← hyb, ← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq]
    have hcomm_eq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator (Qbar.inv_mem hy) (Qbar.inv_mem hx)
  let _ : CommGroup U0 := CommGroup.mk (mul_comm := hU0_ab.is_comm.comm)
  have hQ'_le_ker : Q' ≤ eQuot.ker := by
    rw [heQuot_ker]; exact Subgroup.commutator_le_left Qbar Qbar
  let eK : G0 →* K := QuotientGroup.lift Q' eQuot hQ'_le_ker
  have heK_surj : Function.Surjective eK := fun k => by
    obtain ⟨g, rfl⟩ := heQuot_surj k; exact ⟨q0 g, rfl⟩
  have heK_ker : eK.ker = U0 := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q' x
    simp only [MonoidHom.mem_ker, U0, Subgroup.mem_map]
    change eQuot g = 1 ↔ ∃ y ∈ Qbar, q0 y = q0 g
    constructor
    · intro hg
      exact ⟨g, by rw [← heQuot_ker]; exact hg, rfl⟩
    · rintro ⟨y, hyQ, hy_eq⟩
      have hmem : y⁻¹ * g ∈ Q' := QuotientGroup.eq.mp hy_eq
      have hgy : g = y * (y⁻¹ * g) := by group
      rw [hgy, map_mul]
      have hy1 : eQuot y = 1 := by rw [← MonoidHom.mem_ker, heQuot_ker]; exact hyQ
      have h2 : eQuot (y⁻¹ * g) = 1 := hQ'_le_ker hmem
      rw [hy1, h2, mul_one]
  let ψ0 : G0 →* MulAut U0 := MulAut.conjNormal (H := U0)
  have hker_le_ψ0 : eK.ker ≤ ψ0.ker := by
    rw [heK_ker]
    intro u hu
    rw [MonoidHom.mem_ker]
    ext ⟨x, hx⟩
    change u * x * u⁻¹ = x
    have hcomm : u * x = x * u := congrArg Subtype.val (hU0_ab.is_comm.comm ⟨u, hu⟩ ⟨x, hx⟩)
    calc u * x * u⁻¹ = x * u * u⁻¹ := by rw [hcomm]
      _ = x := by group
  let eG0_K : G0 ⧸ eK.ker ≃* K := QuotientGroup.quotientKerEquivOfSurjective eK heK_surj
  let α : K →* MulAut U0 := (QuotientGroup.lift eK.ker ψ0 hker_le_ψ0).comp eG0_K.symm.toMonoidHom
  have hα_eK : ∀ g : G0, α (eK g) = ψ0 g := fun g => by
    change QuotientGroup.lift eK.ker ψ0 hker_le_ψ0 (eG0_K.symm (eK g)) = ψ0 g
    have hinv : eG0_K.symm (eK g) = QuotientGroup.mk' eK.ker g := by
      apply eG0_K.injective; rw [eG0_K.apply_symm_apply]; rfl
    rw [hinv]; rfl
  let W := U0 →* ℂˣ
  have hW_fin : Finite W := finite_linChar
  have hW_p : IsPGroup q W := isPGroup_linChar hU0_p
  let _ : MulDistribMulAction K W := {
    smul := fun k χ => χ.comp (α k⁻¹).toMonoidHom
    one_smul := fun χ => MonoidHom.ext fun u => by
      change χ (α (1 : K)⁻¹ u) = χ u; simp
    mul_smul := fun k₁ k₂ χ => MonoidHom.ext fun u => by
      change χ (α (k₁ * k₂)⁻¹ u) = χ (α k₂⁻¹ (α k₁⁻¹ u))
      rw [mul_inv_rev, map_mul, MulAut.mul_apply]
    smul_one := fun _ => MonoidHom.ext fun _ => rfl
    smul_mul := fun _ _ _ => MonoidHom.ext fun _ => rfl
  }
  have hCp_nontriv_W : ∃ c ∈ Cp, ∃ w : W, c • w ≠ w := by
    by_contra htriv
    push Not at htriv
    have hα_Cp : ∀ c ∈ Cp, α c = 1 := fun c hc => by
      apply MulEquiv.ext; intro u
      by_contra hne
      have hdiff : α c u * u⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
      obtain ⟨w, hw⟩ := exists_linChar_ne_one hdiff
      have hfix := congrArg (fun ξ : W => ξ u) (htriv c⁻¹ (Cp.inv_mem hc) w)
      change w (α c⁻¹⁻¹ u) = w u at hfix
      rw [inv_inv] at hfix
      apply hw
      rw [map_mul, map_inv w, hfix, mul_inv_cancel]
    let Pbar : Subgroup Gbar := Cp.comap eQuot
    have hQbar_le_Pbar : Qbar ≤ Pbar := by
      intro x hx
      change eQuot x ∈ Cp
      have h1 : eQuot x = 1 := by rw [← MonoidHom.mem_ker, heQuot_ker]; exact hx
      rw [h1]; exact Cp.one_mem
    have hPbar_card : Nat.card Pbar = Nat.card Qbar * p := by
      have h1 := Subgroup.card_mul_index (Qbar.subgroupOf Pbar)
      have hsub : Nat.card (Qbar.subgroupOf Pbar) = Nat.card Qbar := by
        let eqv : Qbar ≃ Qbar.subgroupOf Pbar := {
          toFun := fun x => ⟨⟨x.1, hQbar_le_Pbar x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        exact (Nat.card_congr eqv).symm
      have hidx : (Qbar.subgroupOf Pbar).index = p := by
        let φ : Pbar →* Cp := {
          toFun := fun x => ⟨eQuot x.1, x.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        }
        have hsurj : Function.Surjective φ := by
          rintro ⟨c, hc⟩
          obtain ⟨g, rfl⟩ := heQuot_surj c
          exact ⟨⟨g, hc⟩, rfl⟩
        have hker : φ.ker = Qbar.subgroupOf Pbar := by
          ext ⟨g, hg⟩
          simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ]
          change (⟨eQuot g, hg⟩ : Cp) = 1 ↔ g ∈ Qbar
          rw [Subtype.ext_iff]
          change eQuot g = 1 ↔ g ∈ Qbar
          rw [← heQuot_ker, MonoidHom.mem_ker]
        have e1 := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
        have e2 := QuotientGroup.quotientMulEquivOfEq hker
        change Nat.card (Pbar ⧸ Qbar.subgroupOf Pbar) = p
        rw [Nat.card_congr e2.symm.toEquiv, Nat.card_congr e1.toEquiv, hCp_card]
      rw [hsub, hidx] at h1
      exact h1.symm
    let P0_syl : Sylow p Pbar := default
    let P0 : Subgroup Gbar := (P0_syl : Subgroup Pbar).map Pbar.subtype
    have eP0 : (P0_syl : Subgroup Pbar) ≃* P0 :=
      (P0_syl : Subgroup Pbar).equivMapOfInjective Pbar.subtype Subtype.coe_injective
    have hP0_p : IsPGroup p P0 := P0_syl.2.map Pbar.subtype
    have hQbar_cop_p : (Nat.card Qbar).Coprime p := by
      obtain ⟨e, he⟩ := hQbar_p.exists_card_eq
      rw [he]; exact ((Nat.coprime_primes hq.out hp.out).mpr hpq.symm).pow_left e
    have hP0_card : Nat.card P0 = p := by
      rw [← Nat.card_congr eP0.toEquiv]
      have h1 := P0_syl.card_eq_multiplicity
      rw [hPbar_card, Nat.factorization_mul Nat.card_pos.ne' hp.out.ne_zero] at h1
      have hQ0 : (Nat.card Qbar).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hp.out.not_dvd_one (hQbar_cop_p.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
      simp only [Finsupp.coe_add, Pi.add_apply, hQ0, zero_add, hp.out.factorization_self, pow_one] at h1
      exact h1
    have hQP0_le : ⁅Qbar, P0⁆ ≤ ⁅Qbar, Qbar⁆ := by
      rw [Subgroup.commutator_le]
      rintro x hx _ ⟨y, _, rfl⟩
      change ⁅x, y.1⁆ ∈ Q'
      rw [← QuotientGroup.eq_one_iff]
      change q0 ⁅x, y.1⁆ = 1
      have hyCp : eQuot y.1 ∈ Cp := y.2
      have hα1 : α (eQuot y.1) = 1 := hα_Cp _ hyCp
      have hψ1 : ψ0 (q0 y.1) = 1 := by
        have : eK (q0 y.1) = eQuot y.1 := rfl
        rw [← hα_eK (q0 y.1), this, hα1]
      have hfix : q0 y.1 * q0 x * (q0 y.1)⁻¹ = q0 x :=
        congrArg (fun ξ : MulAut U0 => (ξ ⟨q0 x, ⟨x, hx, rfl⟩⟩).1) hψ1
      simp only [commutatorElement_def, map_mul, map_inv]
      calc q0 x * q0 y.1 * (q0 x)⁻¹ * (q0 y.1)⁻¹
          = q0 x * (q0 y.1 * q0 x * (q0 y.1)⁻¹)⁻¹ := by group
        _ = q0 x * (q0 x)⁻¹ := by rw [hfix]
        _ = 1 := mul_inv_cancel _
    have hQbar_nil : Group.IsNilpotent Qbar := hQbar_p.isNilpotent
    have hQP0_bot : ⁅Qbar, P0⁆ = ⊥ :=
      coprime_stability Qbar P0 hP0_p hQbar_cop_p (Subgroup.commutator_le_left Qbar P0) hQP0_le
    have hP0_cent : P0 ≤ Subgroup.centralizer (Qbar : Set Gbar) := fun y hy x hx =>
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hQP0_bot hx y hy).symm
    have hP0_le_T : P0 ≤ inertiaSubgroup Qbar θ := by
      intro x hx
      have hconj_id : conjRep Qbar θ x = θ := by
        apply MonoidHom.ext; intro y
        change θ (conjNormalHom Qbar x y) = θ y
        congr 1; apply Subtype.ext
        change x⁻¹ * y.1 * x = y.1
        have hcomm : y.1 * x = x * y.1 := hP0_cent hx y.1 y.2
        calc x⁻¹ * y.1 * x = x⁻¹ * (x * y.1) := by rw [← hcomm]; group
          _ = y.1 := by group
      change Nonempty (θ.Equiv (conjRep Qbar θ x))
      rw [hconj_id]
      exact ⟨Representation.Equiv.refl θ⟩
    have hP0_map_le : P0.map eQuot ≤ Cp ⊓ A1 := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨y, _, rfl⟩ := hx; exact y.2
      · have hxT := hP0_le_T hx
        rw [hT_eq] at hxT
        exact hxT
    rw [hCp_inf_A1, le_bot_iff, Subgroup.map_eq_bot_iff, heQuot_ker] at hP0_map_le
    have hP0_nt : Nontrivial P0 := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP0_card]; exact hp.out.one_lt)
    obtain ⟨x, hx1⟩ := exists_ne (1 : P0)
    have hxQ : x.1 ∈ Qbar := hP0_map_le x.2
    have hd1 : orderOf x.1 ∣ Nat.card Qbar := by
      rw [Subgroup.orderOf_coe (⟨x.1, hxQ⟩ : Qbar)]; exact orderOf_dvd_natCard (⟨x.1, hxQ⟩ : Qbar)
    have hd2 : orderOf x.1 ∣ p := by
      rw [Subgroup.orderOf_coe x, ← hP0_card]; exact orderOf_dvd_natCard x
    have hord1 : orderOf x.1 = 1 :=
      Nat.eq_one_of_dvd_one ((hQbar_cop_p.coprime_dvd_left hd1).dvd_of_dvd_mul_left (by simpa using hd2))
    exact hx1 (Subtype.ext (orderOf_eq_one_iff.mp hord1))
  let _ : Fintype Cp := Fintype.ofFinite Cp
  let π : W →* W := {
    toFun := fun w => ∏ c : Cp, c.1 • w
    map_one' := by simp
    map_mul' := fun a b => by simp [smul_mul', Finset.prod_mul_distrib]
  }
  have hπ_equiv : ∀ (k : K) (w : W), π (k • w) = k • π w := fun k w => by
    dsimp [π]
    change ∏ c : Cp, c.1 • k • w = MulDistribMulAction.toMonoidHom W k (∏ c : Cp, c.1 • w)
    rw [map_prod]
    let conjCp : Cp ≃ Cp := {
      toFun := fun c => ⟨k⁻¹ * c.1 * k, by simpa using hCp_norm.conj_mem c.1 c.2 k⁻¹⟩
      invFun := fun c => ⟨k * c.1 * k⁻¹, hCp_norm.conj_mem c.1 c.2 k⟩
      left_inv := fun c => Subtype.ext (by group)
      right_inv := fun c => Subtype.ext (by group)
    }
    refine Fintype.prod_equiv conjCp _ _ fun c => ?_
    change c.1 • k • w = k • (k⁻¹ * c.1 * k) • w
    rw [← mul_smul, ← mul_smul]
    congr 1; group
  have hπ_Cp : ∀ (c : Cp) (w : W), π (c.1 • w) = π w := fun c w => by
    dsimp [π]
    let mulC : Cp ≃ Cp := Equiv.mulRight c
    refine Fintype.prod_equiv mulC _ _ fun d => ?_
    change d.1 • c.1 • w = (d.1 * c.1) • w
    rw [mul_smul]
  let V : Subgroup W := π.ker
  have hV_inv : ∀ (k : K) (v : V), k • v.1 ∈ V := fun k v => by
    change π (k • v.1) = 1
    rw [hπ_equiv, v.2, smul_one]
  have hV_ne : V ≠ ⊥ := by
    obtain ⟨c, hc, w, hcw⟩ := hCp_nontriv_W
    let v : W := (c • w) * w⁻¹
    have hv1 : v ≠ 1 := fun h => hcw (mul_inv_eq_one.mp h)
    have hvV : v ∈ V := by
      change π ((c • w) * w⁻¹) = 1
      have hww : w * w⁻¹ = 1 := MonoidHom.ext fun x => mul_inv_cancel (w x)
      rw [map_mul, hπ_Cp ⟨c, hc⟩ w, ← map_mul, hww, map_one]
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hvV
    exact hv1 hvV
  have hV_Cp_free : ∀ v : V, (∀ c ∈ Cp, c • v.1 = v.1) → v = 1 := fun v hfix => by
    apply Subtype.ext
    have h1 : π v.1 = 1 := v.2
    have h2 : π v.1 = v.1 ^ p := by
      dsimp [π]
      have hconst : ∀ c : Cp, c.1 • v.1 = v.1 := fun c => hfix c.1 c.2
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, hCp_card]
    rw [h2] at h1
    obtain ⟨k, hk⟩ := hW_p.exists_orderOf_eq_pow v.1
    have hd : q ^ k ∣ p := by rw [← hk]; exact orderOf_dvd_of_pow_eq_one h1
    rcases hp.out.eq_one_or_self_of_dvd (q ^ k) hd with hqk1 | hqkp
    · exact orderOf_eq_one_iff.mp (hk.trans hqk1)
    · exfalso
      have hq_dvd : q ∣ p := by
        match k with
        | 0 => simp at hqkp; exact absurd hqkp.symm hp.out.ne_one
        | m + 1 => exact hqkp ▸ dvd_pow_self q (Nat.succ_ne_zero m)
      exact hpq ((hp.out.eq_one_or_self_of_dvd q hq_dvd).resolve_left hq.out.ne_one).symm
  let U : Subgroup V := {
    carrier := { v : V | v ^ q = 1 }
    mul_mem' := fun {a b} (ha : a ^ q = 1) (hb : b ^ q = 1) => by
      change (a * b) ^ q = 1; rw [mul_pow, ha, hb, one_mul]
    one_mem' := one_pow q
    inv_mem' := fun {a} (ha : a ^ q = 1) => by
      change a⁻¹ ^ q = 1; rw [inv_pow, ha, inv_one]
  }
  have hU_ne : U ≠ ⊥ := by
    have hex : ∃ v : V, v ≠ 1 := by
      by_contra hall; push Not at hall
      apply hV_ne; ext w
      exact ⟨fun hw => congrArg Subtype.val (hall ⟨w, hw⟩), fun hw => hw.symm ▸ V.one_mem⟩
    obtain ⟨v, hv1⟩ := hex
    have hVp : IsPGroup q V := hW_p.to_subgroup V
    obtain ⟨k, hk⟩ := hVp.exists_orderOf_eq_pow v
    match k with
    | 0 => exfalso; exact hv1 (orderOf_eq_one_iff.mp hk)
    | m + 1 =>
      let u : V := v ^ (q ^ m)
      have huU : u ∈ U := by
        change (v ^ (q ^ m)) ^ q = 1
        rw [← pow_mul, ← pow_succ, ← hk, pow_orderOf_eq_one]
      have hu1 : u ≠ 1 := by
        intro h0
        have hd : orderOf v ∣ q ^ m := orderOf_dvd_of_pow_eq_one h0
        rw [hk] at hd
        have hle := Nat.le_of_dvd (pow_pos hq.out.pos m) hd
        have hlt : q ^ m < q ^ (m + 1) := Nat.pow_lt_pow_right hq.out.one_lt (Nat.lt_succ_self m)
        omega
      intro hbot
      rw [hbot, Subgroup.mem_bot] at huU
      exact hu1 huU
  let instKU : MulDistribMulAction K U := {
    smul := fun k u => ⟨⟨k • u.1.1, hV_inv k u.1⟩, by
      apply Subtype.ext
      change (k • u.1.1) ^ q = 1
      rw [← smul_pow']
      have huq : u.1.1 ^ q = 1 := by simpa using congrArg Subtype.val u.2
      rw [huq]
      exact MonoidHom.ext fun _ => rfl⟩
    one_smul := fun u => Subtype.ext (Subtype.ext (one_smul K u.1.1))
    mul_smul := fun k₁ k₂ u => Subtype.ext (Subtype.ext (mul_smul k₁ k₂ u.1.1))
    smul_one := fun k => Subtype.ext (Subtype.ext (smul_one k))
    smul_mul := fun k u₁ u₂ => Subtype.ext (Subtype.ext (smul_mul' k u₁.1.1 u₂.1.1))
  }
  let _ : SMul K U := instKU.toSMul
  let _ : HSMul K U U := @instHSMul K U instKU.toSMul
  have hU_pow : ∀ u : U, u ^ q = 1 := fun u => Subtype.ext u.2
  let _ : Module (ZMod q) (Additive U) := zmodModuleOfPowEqOne hU_pow
  have : Finite (Additive U) := Finite.of_equiv U Additive.ofMul
  have hU_fd : FiniteDimensional (ZMod q) (Additive U) :=
    FiniteDimensional.of_finite_basis (Module.Basis.ofVectorSpace (ZMod q) (Additive U)) (Set.toFinite _)
  let ρ0 : Representation (ZMod q) K (Additive U) := {
    toFun := fun k => {
      toFun := fun x => Additive.ofMul (k • Additive.toMul x)
      map_add' := fun x y => congrArg Additive.ofMul (smul_mul' k (Additive.toMul x) (Additive.toMul y))
      map_smul' := fun a x => by
        change Additive.ofMul (k • (Additive.toMul x) ^ a.val) =
          Additive.ofMul ((k • Additive.toMul x) ^ a.val)
        rw [smul_pow']
    }
    map_one' := by apply LinearMap.ext; intro x; exact congrArg Additive.ofMul (one_smul K _)
    map_mul' := fun k₁ k₂ => by
      apply LinearMap.ext; intro x
      exact congrArg Additive.ofMul (mul_smul k₁ k₂ _)
  }
  have hCp_free_U : ∀ x : Additive U, (∀ c ∈ Cp, ρ0 c x = x) → x = 0 := fun x hfix => by
    have h1 : Additive.toMul x = 1 := by
      apply Subtype.ext
      apply hV_Cp_free (Additive.toMul x).1
      intro c hc
      exact congrArg (fun z => (Additive.toMul z).1.1) (hfix c hc)
    exact congrArg Additive.ofMul h1
  let n := Module.finrank (ZMod q) (Additive U)
  have hqr_dvd_n : q * r ∣ n :=
    mul_dvd_finrank_of_frobenius_action hpq ρ0 Cp hCp_card hCp_free_U (hconj_qr ▸ dvd_rfl)
  have hU_card : Nat.card U = q ^ n := card_eq_pow_finrank_zmod
  have hstab_U_eq : ∀ u : U, MulAction.stabilizer K u =
      (inertiaSubgroup U0 (repOfLinChar u.1.1)).map eK := fun u => by
    ext k
    obtain ⟨g, rfl⟩ := heK_surj k
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
    constructor
    · intro hfix
      refine ⟨g, ?_, rfl⟩
      rw [mem_inertiaSubgroup_repOfLinChar]
      intro x
      have h1 := congrArg (fun z : U => z.1.1 x) hfix
      change u.1.1 (α (eK g)⁻¹ x) = u.1.1 x at h1
      rw [← map_inv eK, hα_eK g⁻¹] at h1
      have harg : ψ0 g⁻¹ x = conjNormalHom U0 g x := Subtype.ext (by
        change g⁻¹ * x.1 * (g⁻¹)⁻¹ = g⁻¹ * x.1 * g; rw [inv_inv])
      rwa [harg] at h1
    · rintro ⟨g', hg', hgg'⟩
      apply Subtype.ext; apply Subtype.ext; apply MonoidHom.ext; intro x
      change u.1.1 (α (eK g)⁻¹ x) = u.1.1 x
      rw [← hgg', ← map_inv eK, hα_eK g'⁻¹]
      have harg : ψ0 g'⁻¹ x = conjNormalHom U0 g' x := Subtype.ext (by
        change g'⁻¹ * x.1 * (g'⁻¹)⁻¹ = g'⁻¹ * x.1 * g'; rw [inv_inv])
      rw [harg]
      exact (mem_inertiaSubgroup_repOfLinChar U0 u.1.1 g').mp hg' x
  have hstab_comap : ∀ u : U, (MulAction.stabilizer K u).comap eK =
      inertiaSubgroup U0 (repOfLinChar u.1.1) := fun u => by
    rw [hstab_U_eq u, Subgroup.comap_map_eq, heK_ker]
    exact sup_eq_left.mpr (le_inertiaSubgroup U0 (repOfLinChar u.1.1))
  have hstab_idx : ∀ u : U, u ≠ 1 →
      (MulAction.stabilizer K u).index = p * q ∨ (MulAction.stabilizer K u).index = p * r := by
    intro u hu1
    let IK := MulAction.stabilizer K u
    let IG0 := inertiaSubgroup U0 (repOfLinChar u.1.1)
    have hidx_eq : IK.index = IG0.index := by
      dsimp only [IK, IG0]
      rw [← hstab_comap u, Subgroup.index_comap_of_surjective _ heK_surj]
    obtain ⟨d, hd0, hdvd⟩ := exists_dvd_mem_cd_of_linChar U0 u.1.1
    have hdG : d ∈ cd Gbar := cd_mono_of_surjective q0 (QuotientGroup.mk'_surjective Q') hd0
    have hd_mem := hcdG hdG
    rw [← hidx_eq] at hdvd
    have hCp_inf_IK : Cp ⊓ IK = ⊥ := by
      have hd_p : Nat.card (Cp ⊓ IK : Subgroup K) ∣ p := by
        rw [← hCp_card]; exact Subgroup.card_dvd_of_le inf_le_left
      rcases hp.out.eq_one_or_self_of_dvd _ hd_p with h1 | hp_eq
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · exfalso
        have hCp_le : Cp ≤ IK := by
          have hEq : Cp ⊓ IK = Cp := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp_eq, hCp_card])
          exact hEq ▸ inf_le_right
        have hu0 : Additive.ofMul u = (0 : Additive U) := hCp_free_U (Additive.ofMul u) fun c hc =>
          congrArg Additive.ofMul (hCp_le hc)
        exact hu1 hu0
    have hp_dvd_IK : p ∣ IK.index := by
      have hsub : IK.subgroupOf Cp = ⊥ := by
        rw [eq_bot_iff]; intro c hc
        have : c.1 ∈ Cp ⊓ IK := ⟨c.2, hc⟩
        rw [hCp_inf_IK, Subgroup.mem_bot] at this
        exact Subtype.ext this
      have hsub_idx : (IK.subgroupOf Cp).index = p := by
        rw [hsub, Subgroup.index_bot, hCp_card]
      rw [← hsub_idx]
      exact index_subgroupOf_dvd_of_normal IK Cp
    have hIK_ne_p : IK.index ≠ p := by
      intro hIK_p
      have hCp_sup_IK : Cp ⊔ IK = ⊤ := by
        have hmul := card_sup_mul_card_inf_of_normal Cp IK
        rw [hCp_inf_IK, card_bot, mul_one, hCp_card] at hmul
        have hKcard : Nat.card K = p * Nat.card IK := by
          rw [← hIK_p, mul_comm, Subgroup.card_mul_index]
        exact Subgroup.eq_top_of_card_eq _ (hmul.trans hKcard.symm)
      let eIK_A1 : IK ≃* A1 := by
        let f1 : IK →* K ⧸ Cp := (QuotientGroup.mk' Cp).comp IK.subtype
        let f2 : A1 →* K ⧸ Cp := (QuotientGroup.mk' Cp).comp A1.subtype
        have hf1_bij : Function.Bijective f1 := by
          refine ⟨fun a b hab => ?_, fun q' => ?_⟩
          · have hmem : a.1⁻¹ * b.1 ∈ Cp ⊓ IK :=
              ⟨QuotientGroup.eq.mp hab, IK.mul_mem (IK.inv_mem a.2) b.2⟩
            rw [hCp_inf_IK, Subgroup.mem_bot] at hmem
            exact Subtype.ext (inv_mul_eq_one.mp hmem)
          · obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective Cp q'
            have hk : k ∈ Cp ⊔ IK := by rw [hCp_sup_IK]; trivial
            rw [mem_sup_of_normal_left Cp IK] at hk
            obtain ⟨c, hc, x, hx, rfl⟩ := hk
            refine ⟨⟨x, hx⟩, ?_⟩
            change QuotientGroup.mk' Cp x = QuotientGroup.mk' Cp (c * x)
            simp only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff c).mpr hc, one_mul]
        have hf2_bij : Function.Bijective f2 := by
          refine ⟨fun a b hab => ?_, fun q' => ?_⟩
          · have hmem : a.1⁻¹ * b.1 ∈ Cp ⊓ A1 :=
              ⟨QuotientGroup.eq.mp hab, A1.mul_mem (A1.inv_mem a.2) b.2⟩
            rw [hCp_inf_A1, Subgroup.mem_bot] at hmem
            exact Subtype.ext (inv_mul_eq_one.mp hmem)
          · obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective Cp q'
            have hk : k ∈ Cp ⊔ A1 := by rw [hCp_sup_A1]; trivial
            rw [mem_sup_of_normal_left Cp A1] at hk
            obtain ⟨c, hc, x, hx, rfl⟩ := hk
            refine ⟨⟨x, hx⟩, ?_⟩
            change QuotientGroup.mk' Cp x = QuotientGroup.mk' Cp (c * x)
            simp only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff c).mpr hc, one_mul]
        exact (MulEquiv.ofBijective f1 hf1_bij).trans (MulEquiv.ofBijective f2 hf2_bij).symm
      have hIK_ab : IsMulCommutative IK := ⟨⟨fun a b => by
        apply eIK_A1.injective; rw [map_mul, map_mul, hA1_ab.is_comm.comm]⟩⟩
      let u0 : U0 →* ℂˣ := u.1.1
      let kerU : Subgroup IG0 := (u0.ker.map U0.subtype).subgroupOf IG0
      have hkerU_norm : kerU.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨y, hy_ker, hy_eq⟩ := hx
        have hfix := (mem_inertiaSubgroup_repOfLinChar U0 u0 g.1⁻¹).mp (IG0.inv_mem g.2) y
        have hmem : conjNormalHom U0 g.1⁻¹ y ∈ u0.ker := by
          rw [MonoidHom.mem_ker, hfix]; exact hy_ker
        refine ⟨conjNormalHom U0 g.1⁻¹ y, hmem, ?_⟩
        have hy_eq' : y.1 = x.1 := hy_eq
        change g.1⁻¹⁻¹ * y.1 * g.1⁻¹ = g.1 * x.1 * g.1⁻¹
        rw [inv_inv, hy_eq']
      let L := IG0 ⧸ kerU
      let qL : IG0 →* L := QuotientGroup.mk' kerU
      let Z0 : Subgroup L := (U0.subgroupOf IG0).map qL
      have hZ0_le_cent : Z0 ≤ Subgroup.center L := by
        rintro _ ⟨x, hxU, rfl⟩
        rw [Subgroup.mem_center_iff]
        intro l
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective kerU l
        rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        have hfix := (mem_inertiaSubgroup_repOfLinChar U0 u0 g.1).mp g.2 ⟨x.1, hxU⟩
        let y : U0 := (⟨x.1, hxU⟩ : U0)⁻¹ * conjNormalHom U0 g.1 ⟨x.1, hxU⟩
        have hy_ker : y ∈ u0.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hfix, inv_mul_cancel]
        refine ⟨y, hy_ker, ?_⟩
        change x.1⁻¹ * (g.1⁻¹ * x.1 * g.1) = (g.1 * x.1)⁻¹ * (x.1 * g.1)
        group
      have hZ0_norm : Z0.Normal := ⟨fun x hx g => by
        rw [Subgroup.mem_center_iff.mp (hZ0_le_cent hx) g, mul_inv_cancel_right]; exact hx⟩
      have eL_IK : L ⧸ Z0 ≃* IK := by
        let φ1 : IG0 →* IK := {
          toFun := fun g => ⟨eK g.1, by
            have hg : g.1 ∈ inertiaSubgroup U0 (repOfLinChar u.1.1) := g.2
            rw [← hstab_comap u] at hg; exact hg⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        }
        have hφ1_surj : Function.Surjective φ1 := by
          rintro ⟨k, hk⟩
          obtain ⟨g, rfl⟩ := heK_surj k
          exact ⟨⟨g, by change g ∈ inertiaSubgroup U0 (repOfLinChar u.1.1); rw [← hstab_comap u]; exact hk⟩, rfl⟩
        have hφ1_ker : φ1.ker = U0.subgroupOf IG0 := by
          ext g
          simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ1]
          change (⟨eK g.1, _⟩ : IK) = 1 ↔ g.1 ∈ U0
          rw [Subtype.ext_iff]
          change eK g.1 = 1 ↔ g.1 ∈ U0
          rw [← heK_ker, MonoidHom.mem_ker]
        have hker_le_φ1 : kerU ≤ φ1.ker := by
          rw [hφ1_ker]; rintro g ⟨y, _, hy⟩
          have hy' : y.1 = g.1 := hy
          change g.1 ∈ U0; rw [← hy']; exact y.2
        let φ2 : L →* IK := QuotientGroup.lift kerU φ1 hker_le_φ1
        have hφ2_surj : Function.Surjective φ2 := fun k => by
          obtain ⟨g, rfl⟩ := hφ1_surj k; exact ⟨qL g, rfl⟩
        have hφ2_ker : φ2.ker = Z0 := by
          ext l
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective kerU l
          simp only [MonoidHom.mem_ker, Z0, Subgroup.mem_map]
          change φ1 g = 1 ↔ ∃ x ∈ U0.subgroupOf IG0, qL x = qL g
          constructor
          · intro hg; exact ⟨g, by rw [← hφ1_ker]; exact hg, rfl⟩
          · rintro ⟨x, hx, hxq⟩
            have hmem : x⁻¹ * g ∈ kerU := QuotientGroup.eq.mp hxq
            have hg_eq : g = x * (x⁻¹ * g) := by group
            rw [hg_eq, map_mul]
            have hx1 : φ1 x = 1 := by rw [← MonoidHom.mem_ker, hφ1_ker]; exact hx
            have h2 : φ1 (x⁻¹ * g) = 1 := hker_le_φ1 hmem
            rw [hx1, h2, mul_one]
        exact (QuotientGroup.quotientMulEquivOfEq hφ2_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φ2 hφ2_surj)
      have hLZ0_ab : IsMulCommutative (L ⧸ Z0) := ⟨⟨fun a b => by
        apply eL_IK.injective; rw [map_mul, map_mul, hIK_ab.is_comm.comm]⟩⟩
      have hL_nil : Group.IsNilpotent L := isNilpotent_of_quotient_center_comm Z0 hZ0_le_cent hLZ0_ab
      have hZ0_card : Nat.card Z0 = q := by
        let φZ : Z0 →* ℂˣ := {
          toFun := fun z => u0 ⟨(Classical.choose z.2).1, (Classical.choose_spec z.2).1⟩
          map_one' := by
            have hspec := Classical.choose_spec Z0.one_mem
            have hmem : Classical.choose Z0.one_mem ∈ kerU := by
              rw [← QuotientGroup.eq_one_iff]; exact hspec.2
            obtain ⟨y, hy_ker, hy_eq⟩ := hmem
            have : (⟨(Classical.choose Z0.one_mem).1, hspec.1⟩ : U0) = y :=
              Subtype.ext hy_eq.symm
            rw [this]; exact hy_ker
          map_mul' := fun a b => by
            have ha := Classical.choose_spec a.2
            have hb := Classical.choose_spec b.2
            have hab := Classical.choose_spec (Z0.mul_mem a.2 b.2)
            set xa := Classical.choose a.2
            set xb := Classical.choose b.2
            set xab := Classical.choose (Z0.mul_mem a.2 b.2)
            have hmem : (xa * xb)⁻¹ * xab ∈ kerU := by
              apply QuotientGroup.eq.mp
              change qL (xa * xb) = qL xab
              rw [map_mul, ha.2, hb.2, hab.2]
            obtain ⟨y, hy_ker, hy_eq⟩ := hmem
            have hy_eq' : y.1 = ((xa * xb)⁻¹ * xab).1 := hy_eq
            have h1 : u0 ⟨xab.1, hab.1⟩ = u0 ⟨xa.1, ha.1⟩ * u0 ⟨xb.1, hb.1⟩ := by
              have heq : (⟨xab.1, hab.1⟩ : U0) = ⟨xa.1, ha.1⟩ * ⟨xb.1, hb.1⟩ * y := by
                apply Subtype.ext
                change xab.1 = xa.1 * xb.1 * y.1
                rw [hy_eq']; change xab.1 = xa.1 * xb.1 * ((xa.1 * xb.1)⁻¹ * xab.1); group
              rw [heq, map_mul, map_mul, MonoidHom.mem_ker.mp hy_ker, mul_one]
            exact h1
        }
        have hφZ_inj : Function.Injective φZ := by
          rw [injective_iff_map_eq_one]
          intro z hz
          have hspec := Classical.choose_spec z.2
          have hx_ker : Classical.choose z.2 ∈ kerU :=
            ⟨⟨(Classical.choose z.2).1, hspec.1⟩, hz, rfl⟩
          apply Subtype.ext
          change z.1 = 1
          rw [← hspec.2]
          exact (QuotientGroup.eq_one_iff _).mpr hx_ker
        have hZ0_nt : Nontrivial Z0 := by
          have hex : ∃ y : U0, u0 y ≠ 1 := by
            by_contra hall; push Not at hall
            apply hu1; apply Subtype.ext; apply Subtype.ext; exact MonoidHom.ext hall
          obtain ⟨y, hy⟩ := hex
          let g : IG0 := ⟨y.1, le_inertiaSubgroup U0 _ y.2⟩
          refine ⟨⟨⟨qL g, ⟨g, y.2, rfl⟩⟩, 1, fun h1 => hy ?_⟩⟩
          have hker_g : g ∈ kerU := by
            rw [← QuotientGroup.eq_one_iff]; exact congrArg Subtype.val h1
          obtain ⟨y', hy'_ker, hy'_eq⟩ := hker_g
          have : y = y' := Subtype.ext hy'_eq.symm
          rw [this]; exact hy'_ker
        have hZ0_pow : ∀ z : Z0, z ^ q = 1 := fun z => by
          apply hφZ_inj
          rw [map_pow, map_one]
          have hspec := Classical.choose_spec z.2
          have huq : u0 ^ q = 1 := by
            have h := congrArg Subtype.val u.2
            rw [Subgroup.coe_pow, Subgroup.coe_one] at h
            exact h
          have h1 : (u0 ^ q) ⟨(Classical.choose z.2).1, hspec.1⟩ = 1 := by rw [huq]; rfl
          rw [MonoidHom.pow_apply] at h1
          exact h1
        have hφZ_roots : ∀ z : Z0, φZ z ∈ rootsOfUnity q ℂ := fun z => by
          rw [mem_rootsOfUnity, ← map_pow, hZ0_pow z, map_one]
        let toR : Z0 → rootsOfUnity q ℂ := fun z => ⟨φZ z, hφZ_roots z⟩
        have htoR_inj : Function.Injective toR := fun a b hab =>
          hφZ_inj (congrArg Subtype.val hab)
        have hle_q : Nat.card Z0 ≤ q := by
          have h1 := Nat.card_le_card_of_injective toR htoR_inj
          have h2 : Nat.card (rootsOfUnity q ℂ) ≤ q := by
            have : NeZero q := ⟨hq.out.ne_zero⟩
            exact card_rootsOfUnity ℂ q
          exact h1.trans h2
        have hZ0_p : IsPGroup q Z0 := fun z => ⟨1, by rw [pow_one]; exact hZ0_pow z⟩
        obtain ⟨k, hk⟩ := hZ0_p.exists_card_eq
        have hgt1 : 1 < Nat.card Z0 := Finite.one_lt_card_iff_nontrivial.mpr hZ0_nt
        rw [hk] at hle_q hgt1 ⊢
        match k with
        | 0 => simp at hgt1
        | 1 => exact pow_one q
        | m + 2 =>
          exfalso
          have hq2 : q * q ≤ q ^ (m + 2) := by
            have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq.out.pos
            have : q * q * 1 ≤ q * q * q ^ m := Nat.mul_le_mul_left _ h1
            simpa [pow_add, pow_two, mul_comm] using this
          nlinarith [hq.out.two_le]
      have hL_ab : IsMulCommutative L := by
        let Lq := nilpotentSylowSub L q
        let Lq' := nilpotentHallCompl L q
        have hLq'_ab : IsMulCommutative Lq' := by
          let f : Lq' →* L ⧸ Z0 := (QuotientGroup.mk' Z0).comp Lq'.subtype
          have hf_inj : Function.Injective f := by
            rw [injective_iff_map_eq_one]
            intro x hx
            have hxZ : x.1 ∈ Z0 := (QuotientGroup.eq_one_iff x.1).mp hx
            have hd1 : orderOf x.1 ∣ q := by
              rw [Subgroup.orderOf_coe (⟨x.1, hxZ⟩ : Z0), ← hZ0_card]; exact orderOf_dvd_natCard (⟨x.1, hxZ⟩ : Z0)
            have hcop_x : (orderOf x.1).Coprime q := x.2
            exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
              (hcop_x.dvd_of_dvd_mul_left (by simpa using hd1))))
          exact ⟨⟨fun a b => hf_inj (by rw [map_mul, map_mul, hLZ0_ab.is_comm.comm])⟩⟩
        have hLq_ab : IsMulCommutative Lq := by
          let f : Lq →* L ⧸ Z0 := (QuotientGroup.mk' Z0).comp Lq.subtype
          have hker_cent : f.ker ≤ Subgroup.center Lq := by
            intro x hx
            rw [Subgroup.mem_center_iff]; intro y
            have hxZ : x.1 ∈ Z0 := (QuotientGroup.eq_one_iff x.1).mp hx
            exact Subtype.ext (Subgroup.mem_center_iff.mp (hZ0_le_cent hxZ) y.1)
          have hIm_cyc : IsCyclic f.range := by
            have hcard_IK : Nat.card IK = Nat.card Cp' * (q * r) := by
              rw [Nat.card_congr eIK_A1.toEquiv]
              have h1 := Subgroup.card_mul_index (Cp'.subgroupOf A1)
              have hsub : Nat.card (Cp'.subgroupOf A1) = Nat.card Cp' := by
                have hle : Cp' ≤ A1 := hCp'_cent ▸ inf_le_right
                let eqv : Cp' ≃ Cp'.subgroupOf A1 := {
                  toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
                  invFun := fun x => ⟨x.1.1, x.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                }
                exact (Nat.card_congr eqv).symm
              rw [hsub, hCp'_A1_idx] at h1
              exact h1.symm
            have hIm_p : IsPGroup q f.range := fun y => by
              obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
              obtain ⟨k, hk⟩ := nilpotentSylowSub_isPGroup L q x
              exact ⟨k, by rw [← map_pow, hk, map_one]⟩
            have hIm_dvd : Nat.card f.range ∣ Nat.card IK := by
              rw [← Nat.card_congr eL_IK.toEquiv]
              exact Subgroup.card_subgroup_dvd_card f.range
            obtain ⟨k, hk⟩ := hIm_p.exists_card_eq
            have hnot_q2 : ¬ q * q ∣ Nat.card IK := by
              rw [hcard_IK]
              intro hd
              have h1 : q ∣ Nat.card Cp' * r := by
                have : q * q ∣ q * (Nat.card Cp' * r) := by
                  convert hd using 1; ring
                exact (Nat.mul_dvd_mul_iff_left hq.out.pos).mp this
              rcases hq.out.dvd_mul.mp h1 with hqCp' | hqr'
              · exact hnot_q_Cp' hqCp'
              · exact hqr ((hr.out.eq_one_or_self_of_dvd q hqr').resolve_left hq.out.ne_one)
            rw [hk] at hIm_dvd
            match k with
            | 0 =>
              have : Subsingleton f.range := (Nat.card_eq_one_iff_unique.mp hk).1
              infer_instance
            | 1 => exact isCyclic_of_prime_card (by rw [hk, pow_one])
            | m + 2 =>
              exfalso
              exact hnot_q2 (dvd_trans ⟨q ^ m, by ring⟩ hIm_dvd)
          have hker_eq : f.rangeRestrict.ker = f.ker := by
            ext x; simp [MonoidHom.mem_ker]
          exact f.rangeRestrict.isMulCommutative_of_isCyclic_of_ker_le_center (hker_eq ▸ hker_cent)
        let eL := nilpotentMulEquivSylowProdHallCompl L q
        exact ⟨⟨fun a b => by
          obtain ⟨⟨a1, a2⟩, rfl⟩ := eL.surjective a
          obtain ⟨⟨b1, b2⟩, rfl⟩ := eL.surjective b
          rw [← map_mul, ← map_mul]
          congr 1
          exact Prod.ext (hLq_ab.is_comm.comm a1 b1) (hLq'_ab.is_comm.comm a2 b2)⟩⟩
      let uZ : Z0 →* ℂˣ := {
        toFun := fun z => u0 ⟨(Classical.choose z.2).1, (Classical.choose_spec z.2).1⟩
        map_one' := by
          have hspec := Classical.choose_spec Z0.one_mem
          have hmem : Classical.choose Z0.one_mem ∈ kerU := by
            rw [← QuotientGroup.eq_one_iff]; exact hspec.2
          obtain ⟨y, hy_ker, hy_eq⟩ := hmem
          have : (⟨(Classical.choose Z0.one_mem).1, hspec.1⟩ : U0) = y := Subtype.ext hy_eq.symm
          rw [this]; exact hy_ker
        map_mul' := fun a b => by
          have ha := Classical.choose_spec a.2
          have hb := Classical.choose_spec b.2
          have hab := Classical.choose_spec (Z0.mul_mem a.2 b.2)
          have hmem : (Classical.choose a.2 * Classical.choose b.2)⁻¹ *
              Classical.choose (Z0.mul_mem a.2 b.2) ∈ kerU := by
            apply QuotientGroup.eq.mp
            change qL (Classical.choose a.2 * Classical.choose b.2) =
              qL (Classical.choose (Z0.mul_mem a.2 b.2))
            rw [map_mul, ha.2, hb.2, hab.2]
          obtain ⟨y, hy_ker, hy_eq⟩ := hmem
          have hy_eq' : y.1 = ((Classical.choose a.2 * Classical.choose b.2)⁻¹ *
              Classical.choose (Z0.mul_mem a.2 b.2)).1 := hy_eq
          have heq : (⟨(Classical.choose (Z0.mul_mem a.2 b.2)).1, hab.1⟩ : U0) =
              ⟨(Classical.choose a.2).1, ha.1⟩ * ⟨(Classical.choose b.2).1, hb.1⟩ * y := by
            apply Subtype.ext
            change (Classical.choose (Z0.mul_mem a.2 b.2)).1 =
              (Classical.choose a.2).1 * (Classical.choose b.2).1 * y.1
            rw [hy_eq']
            change (Classical.choose (Z0.mul_mem a.2 b.2)).1 =
              (Classical.choose a.2).1 * (Classical.choose b.2).1 *
                (((Classical.choose a.2).1 * (Classical.choose b.2).1)⁻¹ *
                  (Classical.choose (Z0.mul_mem a.2 b.2)).1)
            group
          rw [heq, map_mul, map_mul, MonoidHom.mem_ker.mp hy_ker, mul_one]
      }
      obtain ⟨u_extL, hu_extL⟩ := extend_linChar_of_isMulCommutative Z0 uZ
      let u_ext : IG0 →* ℂˣ := u_extL.comp qL
      have hu_ext_U0 : ∀ x : U0, u_ext ⟨x.1, le_inertiaSubgroup U0 _ x.2⟩ = u0 x := fun x => by
        let gx : IG0 := ⟨x.1, le_inertiaSubgroup U0 _ x.2⟩
        have hmemZ : qL gx ∈ Z0 := ⟨gx, x.2, rfl⟩
        change u_extL (qL gx) = u0 x
        rw [hu_extL ⟨qL gx, hmemZ⟩]
        have hspec := Classical.choose_spec hmemZ
        have hdiff : gx⁻¹ * Classical.choose hmemZ ∈ kerU := by
          apply QuotientGroup.eq.mp; exact hspec.2.symm
        obtain ⟨y, hy_ker, hy_eq⟩ := hdiff
        have hy_eq' : y.1 = (gx⁻¹ * Classical.choose hmemZ).1 := hy_eq
        have heq : (⟨(Classical.choose hmemZ).1, hspec.1⟩ : U0) = x * y := by
          apply Subtype.ext
          change (Classical.choose hmemZ).1 = x.1 * y.1
          rw [hy_eq']; change (Classical.choose hmemZ).1 = x.1 * (x.1⁻¹ * (Classical.choose hmemZ).1); group
        change u0 ⟨(Classical.choose hmemZ).1, hspec.1⟩ = u0 x
        rw [heq, map_mul, MonoidHom.mem_ker.mp hy_ker, mul_one]
      have hp_cd0 : p ∈ cd G0 := by
        have h1 := gallagher_clifford_cd U0 (repOfLinChar u0) (repOfLinChar_isIrreducible u0)
          (repOfLinChar u_ext) (fun x => by
            apply LinearMap.ext; intro z
            change (u_ext ⟨x.1, le_inertiaSubgroup U0 _ x.2⟩ : ℂ) • z = (u0 x : ℂ) • z
            rw [hu_ext_U0 x]) 1 (one_mem_cd _)
        rw [← hidx_eq, hIK_p, Module.finrank_self, mul_one, mul_one] at h1
        exact h1
      have hp_cdG : p ∈ cd Gbar := cd_mono_of_surjective q0 (QuotientGroup.mk'_surjective Q') hp_cd0
      rcases hcdG hp_cdG with h1 | hpq_eq | hpr_eq | hqr_eq
      · exact hp.out.ne_one h1
      · have : 1 = q := Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
        exact hq.out.ne_one this.symm
      · have : 1 = r := Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith)
        exact hr.out.ne_one this.symm
      · rw [Set.mem_singleton_iff] at hqr_eq
        have hq_dvd : q ∣ p := ⟨r, by linarith⟩
        exact hpq ((hp.out.eq_one_or_self_of_dvd q hq_dvd).resolve_left hq.out.ne_one).symm
    rcases hd_mem with rfl | rfl | rfl | rfl
    · exact absurd (dvd_trans hp_dvd_IK hdvd) hp.out.not_dvd_one
    · obtain ⟨k, hk⟩ := hp_dvd_IK
      have hk_dvd : k ∣ q := by
        rw [hk] at hdvd; exact (Nat.mul_dvd_mul_iff_left hp.out.pos).mp hdvd
      rcases hq.out.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
      · exact absurd (by simpa using hk) hIK_ne_p
      · exact Or.inl hk
    · obtain ⟨k, hk⟩ := hp_dvd_IK
      have hk_dvd : k ∣ r := by
        rw [hk] at hdvd; exact (Nat.mul_dvd_mul_iff_left hp.out.pos).mp hdvd
      rcases hr.out.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
      · exact absurd (by simpa using hk) hIK_ne_p
      · exact Or.inr hk
    · exfalso
      have hp_qr : p ∣ q * r := dvd_trans hp_dvd_IK hdvd
      rcases hp.out.dvd_mul.mp hp_qr with hpq' | hpr'
      · exact hpq ((hq.out.eq_one_or_self_of_dvd p hpq').resolve_left hp.out.ne_one)
      · exact hpr ((hr.out.eq_one_or_self_of_dvd p hpr').resolve_left hp.out.ne_one)
  have hA1_card : Nat.card A1 = Nat.card Cp' * (q * r) := by
    have h1 := Subgroup.card_mul_index (Cp'.subgroupOf A1)
    have hsub : Nat.card (Cp'.subgroupOf A1) = Nat.card Cp' := by
      have hle : Cp' ≤ A1 := hCp'_cent ▸ inf_le_right
      let eqv : Cp' ≃ Cp'.subgroupOf A1 := {
        toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      exact (Nat.card_congr eqv).symm
    rw [hsub, hCp'_A1_idx] at h1
    exact h1.symm
  have hK_card : Nat.card K = p * Nat.card A1 := by
    have hmul := card_sup_mul_card_inf_of_normal Cp A1
    rw [hCp_sup_A1, Subgroup.card_top, hCp_inf_A1, card_bot, mul_one, hCp_card] at hmul
    exact hmul
  let _ : CommGroup A1 := CommGroup.mk (mul_comm := hA1_ab.is_comm.comm)
  let Bq : Subgroup K := (nilpotentSylowSub A1 q).map A1.subtype
  let Br : Subgroup K := (nilpotentSylowSub A1 r).map A1.subtype
  have eBq : nilpotentSylowSub A1 q ≃* Bq :=
    (nilpotentSylowSub A1 q).equivMapOfInjective A1.subtype Subtype.coe_injective
  have eBr : nilpotentSylowSub A1 r ≃* Br :=
    (nilpotentSylowSub A1 r).equivMapOfInjective A1.subtype Subtype.coe_injective
  have hBq_p : IsPGroup q Bq := (nilpotentSylowSub_isPGroup A1 q).map A1.subtype
  have hBr_p : IsPGroup r Br := (nilpotentSylowSub_isPGroup A1 r).map A1.subtype
  have hBq_card : Nat.card Bq = q := by
    rw [← Nat.card_congr eBq.toEquiv]
    have h1 : Nat.card (nilpotentSylowSub A1 q) = q ^ (Nat.card A1).factorization q :=
      (Classical.arbitrary (Sylow q A1)).card_eq_multiplicity
    have hCp'0 : (Nat.card Cp').factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot_q_Cp'
    have hr0 : r.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hqr ((hr.out.eq_one_or_self_of_dvd q hd).resolve_left hq.out.ne_one)
    rw [hA1_card, Nat.factorization_mul Nat.card_pos.ne' (Nat.mul_pos hq.out.pos hr.out.pos).ne',
      Nat.factorization_mul hq.out.ne_zero hr.out.ne_zero] at h1
    simp only [Finsupp.coe_add, Pi.add_apply, hCp'0, hr0, hq.out.factorization_self, zero_add,
      add_zero, pow_one] at h1
    exact h1
  have hBq_sylK : ∃ P : Sylow q K, (P : Subgroup K) = Bq := by
    have hcard_K_q : Nat.card Bq = q ^ (Nat.card K).factorization q := by
      rw [hBq_card, hK_card, hA1_card,
        Nat.factorization_mul hp.out.ne_zero (Nat.mul_pos Nat.card_pos (Nat.mul_pos hq.out.pos hr.out.pos)).ne',
        Nat.factorization_mul Nat.card_pos.ne' (Nat.mul_pos hq.out.pos hr.out.pos).ne',
        Nat.factorization_mul hq.out.ne_zero hr.out.ne_zero]
      have hp0 : p.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hpq ((hp.out.eq_one_or_self_of_dvd q hd).resolve_left hq.out.ne_one).symm
      have hCp'0 : (Nat.card Cp').factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnot_q_Cp'
      have hr0 : r.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hqr ((hr.out.eq_one_or_self_of_dvd q hd).resolve_left hq.out.ne_one)
      simp [hp0, hCp'0, hr0, hq.out.factorization_self]
    exact ⟨⟨Bq, hBq_p, fun {H} hH hle => by
      obtain ⟨P, hP⟩ := hH.exists_le_sylow
      have hPcard : Nat.card (P : Subgroup K) = q ^ (Nat.card K).factorization q :=
        P.card_eq_multiplicity
      have hHleP : Nat.card H ≤ Nat.card Bq := by
        rw [hcard_K_q, ← hPcard]; exact Subgroup.card_le_of_le hP
      exact (Subgroup.eq_of_le_of_card_ge hle hHleP).symm⟩, rfl⟩
  have hBr_sylK : ∃ P : Sylow r K, (P : Subgroup K) = Br := by
    have hcard_K_r : Nat.card Br = r ^ (Nat.card K).factorization r := by
      rw [← Nat.card_congr eBr.toEquiv]
      have h1 : Nat.card (nilpotentSylowSub A1 r) = r ^ (Nat.card A1).factorization r :=
        (Classical.arbitrary (Sylow r A1)).card_eq_multiplicity
      rw [h1, hK_card, Nat.factorization_mul hp.out.ne_zero Nat.card_pos.ne']
      have hp0 : p.factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hpr ((hp.out.eq_one_or_self_of_dvd r hd).resolve_left hr.out.ne_one).symm
      simp [hp0]
    exact ⟨⟨Br, hBr_p, fun {H} hH hle => by
      obtain ⟨P, hP⟩ := hH.exists_le_sylow
      have hPcard : Nat.card (P : Subgroup K) = r ^ (Nat.card K).factorization r :=
        P.card_eq_multiplicity
      have hHleP : Nat.card H ≤ Nat.card Br := by
        rw [hcard_K_r, ← hPcard]; exact Subgroup.card_le_of_le hP
      exact (Subgroup.eq_of_le_of_card_ge hle hHleP).symm⟩, rfl⟩
  have hBq_le_A1 : Bq ≤ A1 := by rintro _ ⟨b, _, rfl⟩; exact b.2
  have hBr_le_A1 : Br ≤ A1 := by rintro _ ⟨c, _, rfl⟩; exact c.2
  have hBq_Br_comm : ∀ b ∈ Bq, ∀ c ∈ Br, b * c = c * b := fun b hb c hc =>
    congrArg Subtype.val (hA1_ab.is_comm.comm ⟨b, hBq_le_A1 hb⟩ ⟨c, hBr_le_A1 hc⟩)
  have hU_nt : Nontrivial U := by
    have hex : ∃ u : U, u ≠ 1 := by
      by_contra hall; push Not at hall
      apply hU_ne; ext v
      exact ⟨fun hv => congrArg Subtype.val (hall ⟨v, hv⟩), fun hv => hv.symm ▸ U.one_mem⟩
    obtain ⟨u, hu⟩ := hex
    exact ⟨⟨u, 1, hu⟩⟩
  have hCp_free_U' : ∀ u : U, (∀ c ∈ Cp, c • u = u) → u = 1 := fun u hfix =>
    hCp_free_U (Additive.ofMul u) fun c hc => congrArg Additive.ofMul (hfix c hc)
  exact step4_orbit_counting_contradiction hpq hpr hqr Cp Cp' A1 Bq Br hCp_card hCp_sup_A1
    hA1_ab hCp'_cent hnot_q_Cp' hBq_p hBq_card hBq_le_A1 hBr_le_A1 hBq_sylK hBr_sylK hBq_Br_comm
    hU_nt hU_pow hCp_free_U' hqr_dvd_n hstab_idx

end Step4_4

section FinalAssembly

lemma step4_false {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd : cd G ⊆ {1, p * q, p * r, q * r})
    (hQ_na : ¬ IsMulCommutative (nilpotentSylowSub (fittingSubgroup G) q))
    (hH_ab : IsMulCommutative (nilpotentHallCompl (fittingSubgroup G) q))
    (hK_na : ¬ IsMulCommutative (G ⧸ fittingSubgroup G)) : False := by
  let F := fittingSubgroup G
  let K := G ⧸ F
  let C := fittingSubgroup K
  have hsq : ∀ d ∈ cd G, Squarefree d := fun d hd =>
    squarefree_of_cd_subset hp.out hq.out hr.out hpq hpr hqr (hcd hd)
  have hC_qbot : nilpotentSylowSub C q = ⊥ :=
    sylow_q_fitting_quotient_eq_bot hpq hpr hqr hcd hQ_na hH_ab
  have ⟨hC_cyc, hC_sq⟩ := isCyclic_fitting_quotient hsq
  have hHF_char : (nilpotentHallCompl F q).Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    ext x; change (orderOf (φ x)).Coprime q ↔ (orderOf x).Coprime q
    rw [φ.orderOf_eq x]
  let HG : Subgroup G := (nilpotentHallCompl F q).map F.subtype
  have hHG_norm : HG.Normal := normal_map_subtype_of_characteristic F (nilpotentHallCompl F q)
  let Gbar := G ⧸ HG
  let qH : G →* Gbar := QuotientGroup.mk' HG
  let Qbar : Subgroup Gbar := F.map qH
  have hQbar_norm : Qbar.Normal := Subgroup.Normal.map inferInstance qH (QuotientGroup.mk'_surjective HG)
  have hHG_le_F : HG ≤ F := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let eQuot : Gbar →* K := QuotientGroup.lift HG (QuotientGroup.mk' F) (fun x hx => by
    rw [QuotientGroup.ker_mk']; exact hHG_le_F hx)
  have heQuot_surj : Function.Surjective eQuot := fun k => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F k; exact ⟨qH g, rfl⟩
  have heQuot_ker : eQuot.ker = Qbar := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective HG x
    simp only [MonoidHom.mem_ker, Qbar, Subgroup.mem_map]
    change QuotientGroup.mk' F g = 1 ↔ ∃ y ∈ F, qH y = qH g
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro hg; exact ⟨g, hg, rfl⟩
    · rintro ⟨y, hyF, hy_eq⟩
      have hmem : y⁻¹ * g ∈ HG := QuotientGroup.eq.mp hy_eq
      have : g = y * (y⁻¹ * g) := by group
      rw [this]; exact F.mul_mem hyF (hHG_le_F hmem)
  have hQbar_p : IsPGroup q Qbar := by
    have hmap : Qbar = ((nilpotentSylowSub F q).map F.subtype).map qH := by
      apply le_antisymm
      · rintro _ ⟨x, hxF, rfl⟩
        have hx : (⟨x, hxF⟩ : F) ∈ nilpotentSylowSub F q ⊔ nilpotentHallCompl F q := by
          rw [nilpotent_sylow_sup_hallCompl]; trivial
        rw [mem_sup_of_normal_left] at hx
        obtain ⟨a, haQ, b, hbH, hab⟩ := hx
        refine ⟨a.1, ⟨a, haQ, rfl⟩, ?_⟩
        apply QuotientGroup.eq.mpr
        have : a.1⁻¹ * x = b.1 := by
          have hv : a.1 * b.1 = x := congrArg Subtype.val hab
          calc a.1⁻¹ * x = a.1⁻¹ * (a.1 * b.1) := by rw [hv]
            _ = b.1 := by group
        rw [this]; exact ⟨b, hbH, rfl⟩
      · rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact ⟨a.1, a.2, rfl⟩
    have hP1 : IsPGroup q ((nilpotentSylowSub F q).map F.subtype) :=
      (nilpotentSylowSub_isPGroup F q).map F.subtype
    rw [hmap]
    exact hP1.map qH
  obtain ⟨W₀, _, _, _, θ, _, _, hTidx, hTQ_ab⟩ :=
    exists_abelian_inertia_prime_index hpq hpr hqr hcd hQ_na
  let Tbar := inertiaSubgroup Qbar θ
  let A1 : Subgroup K := Tbar.map eQuot
  have hT_eq : Tbar = A1.comap eQuot := by
    rw [Subgroup.comap_map_eq, heQuot_ker]
    exact (sup_eq_left.mpr (le_inertiaSubgroup Qbar θ)).symm
  have hA1_idx_eq : A1.index = Tbar.index := by
    rw [← Subgroup.index_comap_of_surjective _ heQuot_surj, ← hT_eq]
  have hA1_ab : IsMulCommutative A1 := by
    let φ : Tbar →* A1 := {
      toFun := fun t => ⟨eQuot t.1, ⟨t.1, t.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
    }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    have hφ_ker : φ.ker = Qbar.subgroupOf Tbar := by
      ext t
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ]
      change (⟨eQuot t.1, _⟩ : A1) = 1 ↔ t.1 ∈ Qbar
      rw [Subtype.ext_iff]
      change eQuot t.1 = 1 ↔ t.1 ∈ Qbar
      rw [← heQuot_ker, MonoidHom.mem_ker]
    have e1 := (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    exact ⟨⟨fun a b => by
      obtain ⟨a', rfl⟩ := e1.surjective a
      obtain ⟨b', rfl⟩ := e1.surjective b
      rw [← map_mul, ← map_mul, hTQ_ab.is_comm.comm]⟩⟩
  have hcdGbar : cd Gbar ⊆ {1, p * q, p * r, q * r} :=
    Set.Subset.trans (cd_mono_of_surjective qH (QuotientGroup.mk'_surjective HG)) hcd
  have hcdK : cd K ⊆ {1, p * q, p * r, q * r} :=
    Set.Subset.trans (cd_mono_of_surjective (QuotientGroup.mk' F) (QuotientGroup.mk'_surjective F)) hcd
  rcases hTidx with hTp | hTr
  · have hA1_p : A1.index = p := hA1_idx_eq.trans hTp
    obtain ⟨hCp_norm, hCp_card, hCp_sup_A1, hCp_inf_A1, _, hCp'_cent, hnot_q_Cp',
      hconj_qr, hCp'_A1_idx⟩ :=
      quotient_fitting_structure hpq hpr hqr hcdK hK_na hC_cyc hC_sq hC_qbot A1 hA1_p hA1_ab
    exact step4_contradiction hpq hpr hqr hcdGbar Qbar hQbar_p eQuot heQuot_surj heQuot_ker
      θ A1 hA1_ab hT_eq _ _ hCp_card hCp_sup_A1 hCp_inf_A1 hCp'_cent hnot_q_Cp'
      hconj_qr hCp'_A1_idx
  · have hA1_r : A1.index = r := hA1_idx_eq.trans hTr
    have hcdGbar' : cd Gbar ⊆ {1, r * q, r * p, q * p} := fun d hd => by
      rcases hcdGbar hd with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith))))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · rw [Set.mem_singleton_iff] at h4
        exact Or.inr (Or.inl (by linarith))
    have hcdK' : cd K ⊆ {1, r * q, r * p, q * p} := fun d hd => by
      rcases hcdK hd with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith))))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · rw [Set.mem_singleton_iff] at h4
        exact Or.inr (Or.inl (by linarith))
    obtain ⟨hCr_norm, hCr_card, hCr_sup_A1, hCr_inf_A1, _, hCr'_cent, hnot_q_Cr',
      hconj_qp, hCr'_A1_idx⟩ :=
      quotient_fitting_structure hqr.symm hpr.symm hpq.symm hcdK' hK_na hC_cyc hC_sq hC_qbot A1 hA1_r hA1_ab
    exact step4_contradiction hqr.symm hpr.symm hpq.symm hcdGbar' Qbar hQbar_p eQuot heQuot_surj heQuot_ker
      θ A1 hA1_ab hT_eq _ _ hCr_card hCr_sup_A1 hCr_inf_A1 hCr'_cent hnot_q_Cr'
      hconj_qp hCr'_A1_idx

lemma main_proof (G : Type) [Group G] [Finite G] (hsolv : Group.IsSolvable G)
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcd_eq : cd G = {1, p * q, p * r, q * r}) :
    derivedSeries G 3 = ⊥ := by
  have : Group.IsSolvable G := hsolv
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hcd : cd G ⊆ {1, p * q, p * r, q * r} := hcd_eq.subset
  have hsq : ∀ d ∈ cd G, Squarefree d := fun d hd =>
    squarefree_of_cd_subset hp hq hr hpq hpr hqr (hcd hd)
  let F := fittingSubgroup G
  by_cases hF_ab : IsMulCommutative F
  · exact derivedSeries_three_eq_bot_of_fitting_comm hsq hF_ab
  · have hex_s1 : ∃ (s₁ : ℕ) (_ : Fact s₁.Prime),
        s₁ ∣ Nat.card F ∧ ¬ IsMulCommutative (nilpotentSylowSub F s₁) := by
      by_contra hall
      push Not at hall
      apply hF_ab
      let e := nilpotentSylowEquiv F
      have hpi_ab : IsMulCommutative
          ((s : (Nat.card F).primeFactors) → (P : Sylow (s : ℕ) F) → P) := by
        refine ⟨⟨fun a b => ?_⟩⟩
        funext s P
        have : Fact (s : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors s.2⟩
        have hS_eq : (P : Subgroup F) = nilpotentSylowSub F (s : ℕ) :=
          congrArg (fun Q : Sylow (s : ℕ) F => (Q : Subgroup F)) (nilpotent_sylow_unique (s : ℕ) P _)
        let eS : (P : Subgroup F) ≃* nilpotentSylowSub F (s : ℕ) := MulEquiv.subgroupCongr hS_eq
        have hcomm_s : IsMulCommutative (nilpotentSylowSub F (s : ℕ)) :=
          hall (s : ℕ) inferInstance (Nat.dvd_of_mem_primeFactors s.2)
        exact eS.injective (by simp only [Pi.mul_apply]; rw [map_mul, map_mul, hcomm_s.is_comm.comm])
      exact ⟨⟨fun a b => e.symm.injective (by rw [map_mul, map_mul, hpi_ab.is_comm.comm])⟩⟩
    obtain ⟨s₁, hs₁_pr, _, hna₁⟩ := hex_s1
    by_cases hex_s2 : ∃ (s₂ : ℕ) (_ : Fact s₂.Prime),
        s₂ ≠ s₁ ∧ ¬ IsMulCommutative (nilpotentSylowSub F s₂)
    · obtain ⟨s₂, hs₂_pr, hs12, hna₂⟩ := hex_s2
      exact derivedSeries_three_eq_bot_of_two_nonabelian_sylow hp hq hr hpq hpr hqr hcd
        hs12.symm hna₁ hna₂
    · push Not at hex_s2
      by_cases hK_ab : IsMulCommutative (G ⧸ F)
      · exact derivedSeries_add_eq_bot_of_quotient F
          (derivedSeries_one_eq_bot_iff_isMulCommutative.mpr hK_ab)
          (derivedSeries_two_fitting_eq_bot hsq)
      · exfalso
        have hH_ab : IsMulCommutative (nilpotentHallCompl F s₁) := by
          let H := nilpotentHallCompl F s₁
          let e := nilpotentSylowEquiv H
          have hpi_ab : IsMulCommutative
              ((t : (Nat.card H).primeFactors) → (P : Sylow (t : ℕ) H) → P) := by
            refine ⟨⟨fun a b => ?_⟩⟩
            funext t P
            have ht_pr : (t : ℕ).Prime := Nat.prime_of_mem_primeFactors t.2
            have : Fact (t : ℕ).Prime := ⟨ht_pr⟩
            have ht_dvd_H : (t : ℕ) ∣ Nat.card H := Nat.dvd_of_mem_primeFactors t.2
            have ht_ne_s1 : (t : ℕ) ≠ s₁ := by
              intro hEq
              have hcop := nilpotentHallCompl_card_coprime F s₁
              rw [hEq] at ht_dvd_H
              exact hs₁_pr.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ht_dvd_H dvd_rfl)
            have hcomm_t : IsMulCommutative (nilpotentSylowSub F (t : ℕ)) :=
              hex_s2 (t : ℕ) inferInstance ht_ne_s1
            let f : (P : Subgroup H) →* nilpotentSylowSub F (t : ℕ) := {
              toFun := fun x => ⟨x.1.1, by
                rw [mem_nilpotentSylowSub_iff]
                obtain ⟨k, hk⟩ := P.2 x
                have hxk : x.1.1 ^ (t : ℕ) ^ k = 1 := by
                  simpa using congrArg (fun z : H => z.1) (congrArg Subtype.val hk)
                exact ⟨k, hxk⟩⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl
            }
            have hf_inj : Function.Injective f := fun x y hxy =>
              Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy))
            exact hf_inj (by simp only [Pi.mul_apply]; rw [map_mul, map_mul, hcomm_t.is_comm.comm])
          exact ⟨⟨fun a b => e.symm.injective (by rw [map_mul, map_mul, hpi_ab.is_comm.comm])⟩⟩
        have hs1_in_pqr : s₁ = p ∨ s₁ = q ∨ s₁ = r := by
          have hs1_cd : s₁ ∈ cd (nilpotentSylowSub F s₁) := by
            have hex : ∃ d ∈ cd (nilpotentSylowSub F s₁), d ≠ 1 := by
              by_contra hall; push Not at hall
              exact hna₁ (isMulCommutative_of_cd_subset_one hall)
            obtain ⟨d, hd, hd1⟩ := hex
            have := sylow_cd_subset_of_squarefree hsq s₁ d hd
            rwa [this.resolve_left hd1] at hd
          have hS1_norm : ((nilpotentSylowSub F s₁).map F.subtype).Normal :=
            normal_map_subtype_of_characteristic F _
          have eS1 := (nilpotentSylowSub F s₁).equivMapOfInjective F.subtype Subtype.coe_injective
          have hs1_map : s₁ ∈ cd ((nilpotentSylowSub F s₁).map F.subtype) := by
            rwa [← cd_eq_of_mulEquiv eS1]
          obtain ⟨d, hdG, hdvd⟩ := exists_dvd_mem_cd_of_normal_deg _ hs1_map
          rcases hcd hdG with rfl | rfl | rfl | rfl
          · exact absurd hdvd hs₁_pr.out.not_dvd_one
          · rcases hs₁_pr.out.dvd_mul.mp hdvd with h1 | h2
            · exact Or.inl ((hp.eq_one_or_self_of_dvd _ h1).resolve_left hs₁_pr.out.ne_one)
            · exact Or.inr (Or.inl ((hq.eq_one_or_self_of_dvd _ h2).resolve_left hs₁_pr.out.ne_one))
          · rcases hs₁_pr.out.dvd_mul.mp hdvd with h1 | h2
            · exact Or.inl ((hp.eq_one_or_self_of_dvd _ h1).resolve_left hs₁_pr.out.ne_one)
            · exact Or.inr (Or.inr ((hr.eq_one_or_self_of_dvd _ h2).resolve_left hs₁_pr.out.ne_one))
          · rcases hs₁_pr.out.dvd_mul.mp hdvd with h1 | h2
            · exact Or.inr (Or.inl ((hq.eq_one_or_self_of_dvd _ h1).resolve_left hs₁_pr.out.ne_one))
            · exact Or.inr (Or.inr ((hr.eq_one_or_self_of_dvd _ h2).resolve_left hs₁_pr.out.ne_one))
        rcases hs1_in_pqr with rfl | rfl | rfl
        · have hcd' : cd G ⊆ {1, q * s₁, q * r, s₁ * r} := fun d hd => by
            rcases hcd hd with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr h3)))
            · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.mp h4)))
          exact step4_false hpq.symm hqr hpr hcd' hna₁ hH_ab hK_ab
        · exact step4_false hpq hpr hqr hcd hna₁ hH_ab hK_ab
        · have hcd' : cd G ⊆ {1, p * s₁, p * q, s₁ * q} := fun d hd => by
            rcases hcd hd with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inl h3)
            · rw [Set.mem_singleton_iff] at h4
              exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith))))
          exact step4_false hpr hpq hqr.symm hcd' hna₁ hH_ab hK_ab

end FinalAssembly

end Part4

end ModPart4

end MO327987Proof

theorem OMA.solution : type_of% @OMA.S_mo_327987.main :=
  MO327987Proof.Part4.main_proof
