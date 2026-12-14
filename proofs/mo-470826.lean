import OMAStatements.S_mo_470826
import Mathlib

namespace OMA.Mo470826Helper

open OMA.S_mo_470826

private theorem parity {A : Type*} [DecidableEq A] (f : A → A)
    (hf : Function.Involutive f) (S : Finset A)
    (hs : ∀ a ∈ S, f a ∈ S ∧ f a ≠ a) : S.card % 2 = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨hfa, hne⟩ := hs a ha
      let T := (S.erase a).erase (f a)
      have hm : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hsub : T ⊂ S :=
        lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
      have hc : T.card = S.card - 1 - 1 := by
        dsimp [T]
        rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem ha]
      have htwo : 1 < S.card := Finset.one_lt_card.mpr ⟨f a, hfa, a, ha, hne⟩
      have hh := ih T hsub (by
        intro b hb
        change b ∈ (S.erase a).erase (f a) at hb
        simp only [Finset.mem_erase] at hb
        obtain ⟨hfb, hn⟩ := hs b hb.2.2
        refine ⟨?_, hn⟩
        change f b ∈ (S.erase a).erase (f a)
        simp only [Finset.mem_erase]
        exact ⟨fun he => hb.2.1 (hf.injective he),
          fun he => hb.1 (by simpa only [hf b] using congrArg f he), hfb⟩)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

section Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

@[local simp] private theorem mem_point {G : FinPermGroup X} {x : X} {g : Equiv.Perm X} :
    g ∈ pointStab G x ↔ g ∈ G.carrier ∧ g x = x := by simp [pointStab]

@[local simp] private theorem mem_two {G : FinPermGroup X} {x y : X} {g : Equiv.Perm X} :
    g ∈ twoPointStab G x y ↔ g ∈ G.carrier ∧ g x = x ∧ g y = y := by
  simp [twoPointStab]

@[local simp] private theorem mem_fix {g : Equiv.Perm X} {y : X} :
    y ∈ fixSet g ↔ g y = y := by simp [fixSet]

omit [Fintype X] [DecidableEq X] in
private theorem inv_eval (g : Equiv.Perm X) (x : X) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x

omit [Fintype X] [DecidableEq X] in
private theorem eval_inv (g : Equiv.Perm X) (x : X) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x

private theorem some_other (hX : 3 ≤ Fintype.card X) (x : X) : ∃ y : X, y ≠ x := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card X by omega)
  by_cases ha : a = x
  · exact ⟨b, ha ▸ hab.symm⟩
  · exact ⟨a, ha⟩

private theorem eval_inj {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hn : IsAbelianNormalInStab G x N) (hs : ActsSemiregularlyOff N x) {y : X}
    (hy : y ≠ x) : Set.InjOn (fun g : Equiv.Perm X => g y) (N : Set (Equiv.Perm X)) := by
  intro a ha b hb he
  change a y = b y at he
  have hh : (b⁻¹ * a) y = y := by
    change b⁻¹ (a y) = y
    rw [he, inv_eval]
  exact inv_mul_eq_iff_eq_mul.mp (hs _ (hn.2.2.1 _ (hn.2.2.2.1 _ hb) _ ha) y hy hh) |>.trans
    (mul_one b)

omit [Fintype X] [DecidableEq X] in
private theorem conj_fix (a b : Equiv.Perm X) {x : X} (h : b x = x) :
    (a * b * a⁻¹) (a x) = a x := by
  change a (b (a⁻¹ (a x))) = a x
  rw [inv_eval, h]

omit [Fintype X] [DecidableEq X] in
private theorem conjugator_inj (a : Equiv.Perm X) :
    Function.Injective (fun b : Equiv.Perm X => a * b * a⁻¹) := by
  intro b c h
  exact mul_left_cancel (mul_right_cancel h)

private theorem first {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hX : 3 ≤ Fintype.card X) (ht : IsDoublyTransitive G)
    (hn : IsAbelianNormalInStab G x N) (hs : ActsSemiregularlyOff N x) :
    N.card ∣ Fintype.card X - 1 ∧
    (Fintype.card X % 2 = 0 → N.card % 2 = 1) ∧
    (∀ g ∈ G.carrier, g x ≠ x → N ∩ conjSubgroup g N = {1}) ∧
    Fintype.card X * (N.card - 1) + 1 ≤ G.carrier.card := by
  have H (a : Equiv.Perm X) (ha : a ∈ N) := mem_point.mp (hn.2.1 ha)
  have hc : N.card ∣ Fintype.card X - 1 := by
    let S : Finset X := Finset.univ.erase x
    let O (y : X) := N.image (fun a => a y)
    let P := S.image O
    have memO {y z : X} : z ∈ O y ↔ ∃ a ∈ N, a y = z := Finset.mem_image
    have memS {y : X} : y ∈ S ↔ y ≠ x := by simp [S]
    have orbit_eq {y z w : X} (hy : w ∈ O y) (hz : w ∈ O z) : O y = O z := by
      obtain ⟨a, ha, haw⟩ := memO.mp hy
      obtain ⟨b, hb, hbw⟩ := memO.mp hz
      have incl (u v : X) (c d : Equiv.Perm X) (hc : c ∈ N) (hd : d ∈ N)
          (he : c u = d v) : O u ⊆ O v := by
        intro q hq
        obtain ⟨k, hk, rfl⟩ := memO.mp hq
        refine memO.mpr ⟨k * (c⁻¹ * d),
          hn.2.2.1 _ hk _ (hn.2.2.1 _ (hn.2.2.2.1 _ hc) _ hd), ?_⟩
        change k (c⁻¹ (d v)) = k u
        rw [← he, inv_eval]
      exact Finset.Subset.antisymm (incl y z a b ha hb (haw.trans hbw.symm))
        (incl z y b a hb ha (hbw.trans haw.symm))
    have cover : P.biUnion id = S := by
      ext z
      simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩
        obtain ⟨a, ha, rfl⟩ := memO.mp hz
        exact memS.mpr (fun he => memS.mp hy (a.injective (he.trans (H a ha).2.symm)))
      · intro hz
        exact ⟨O z, ⟨z, hz, rfl⟩, memO.mpr ⟨1, hn.1, rfl⟩⟩
    have hd : (P : Set (Finset X)).PairwiseDisjoint id := by
      intro A hA B hB hne
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (show A ∈ P from hA)
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (show B ∈ P from hB)
      exact Finset.disjoint_left.mpr (fun _ hy hz => hne (orbit_eq hy hz))
    have hcard (A : Finset X) (hA : A ∈ P) : A.card = N.card := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.card_image_of_injOn (eval_inj hn hs (memS.mp hy))
    have hS : S.card = Fintype.card X - 1 := by simp [S]
    rw [← hS, ← cover, Finset.card_biUnion hd]
    change N.card ∣ ∑ A ∈ P, A.card
    rw [Finset.sum_congr rfl hcard]
    simp [dvd_mul_left]
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro he
    have ho : ¬ 2 ∣ Fintype.card X - 1 := by omega
    by_contra hh
    exact ho (dvd_trans (show 2 ∣ N.card by omega) hc)
  · intro g _ hg
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, ha'⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
      exact hs _ ha _ hg (conj_fix g b (H b hb).2)
    · rintro rfl
      exact ⟨hn.1, Finset.mem_image.mpr ⟨1, hn.1, by simp⟩⟩
  · have tr (z : X) : ∃ a ∈ G.carrier, a x = z := by
      obtain ⟨y, hy⟩ := some_other hX x
      obtain ⟨w, hw⟩ := some_other hX z
      obtain ⟨a, ha, hx, _⟩ := ht x y z w hy.symm hw.symm
      exact ⟨a, ha, hx⟩
    choose a ha hax using tr
    let F (z : X) := (conjSubgroup (a z) N).erase 1
    have HF {z : X} {g : Equiv.Perm X} (hg : g ∈ F z) :
        g ≠ 1 ∧ g ∈ G.carrier ∧ g z = z ∧ ∀ w, g w = w → w = z := by
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      refine ⟨hne, G.mul_mem _ _ (G.mul_mem _ _ (ha z) (H b hb).1)
        (G.inv_mem _ (ha z)), ?_, ?_⟩
      · simpa only [hax] using conj_fix (a z) b (H b hb).2
      · intro w hw
        by_contra hnw
        have hne' : (a z)⁻¹ w ≠ x := by
          intro he
          apply hnw
          rw [← hax z, ← he, eval_inv]
        have hfb : b ((a z)⁻¹ w) = (a z)⁻¹ w :=
          (a z).injective (hw.trans (eval_inv (a z) w).symm)
        exact hne (by simp [hs b hb _ hne' hfb])
    have hd : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint F := by
      intro y _ z _ hne
      exact Finset.disjoint_left.mpr (fun _ hy hz => hne ((HF hz).2.2.2 y (HF hy).2.2.1))
    have hcard (z : X) : (F z).card = N.card - 1 := by
      dsimp [F, conjSubgroup]
      rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨1, hn.1, by simp⟩),
        Finset.card_image_of_injective _ (conjugator_inj (a z))]
    have hle : insert 1 (Finset.univ.biUnion F) ⊆ G.carrier := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact G.one_mem
      · exact (HF (Finset.mem_biUnion.mp hg).choose_spec.2).2.1
    have hnot : 1 ∉ Finset.univ.biUnion F := fun hh =>
      (HF (Finset.mem_biUnion.mp hh).choose_spec.2).1 rfl
    simpa [Finset.card_insert_of_notMem hnot, Finset.card_biUnion hd, hcard] using
      Finset.card_le_card hle

private theorem regular {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hn : IsAbelianNormalInStab G x N) (hr : ActsRegularlyOff N x) :
    (∀ y : X, y ≠ x →
      (pointStab G x).card = N.card * (twoPointStab G x y).card ∧
      N ∩ twoPointStab G x y = {1} ∧
      ∀ g ∈ twoPointStab G x y,
        (fixSet g).card = 1 + (N.filter (fun h => g * h * g⁻¹ = h)).card) ∧
    (3 ≤ Fintype.card X → ∀ g ∈ pointStab G x,
      (∀ h ∈ N, g * h = h * g) → g ∈ N) := by
  have H (a : Equiv.Perm X) (ha : a ∈ N) := mem_point.mp (hn.2.1 ha)
  have mapsOff (a : Equiv.Perm X) (ha : a x = x) {y : X} (hy : y ≠ x) :
      a y ≠ x := fun he => hy (a.injective (he.trans ha.symm))
  constructor
  · intro y hy
    refine ⟨?_, ?_, ?_⟩
    · symm
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        obtain ⟨hpG, hpx, _⟩ := mem_two.mp hp₂
        exact mem_point.mpr ⟨G.mul_mem _ _ (H _ hp₁).1 hpG,
          congrArg p.1 hpx |>.trans (H _ hp₁).2⟩
      · intro p hp q hq he
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
        have hev : p.1 y = q.1 y := by
          have h := congrArg (fun g : Equiv.Perm X => g y) he
          change p.1 (p.2 y) = q.1 (q.2 y) at h
          rwa [(mem_two.mp hp₂).2.2, (mem_two.mp hq₂).2.2] at h
        have he₁ := eval_inj hn hr.1 hy hp₁ hq₁ hev
        have he₂ : p.2 = q.2 := mul_left_cancel ((congrArg (fun a => a * p.2) he₁).symm.trans he)
        exact Prod.ext he₁ he₂
      · intro g hg
        obtain ⟨hgG, hgx⟩ := mem_point.mp hg
        obtain ⟨n, hnN, hny⟩ := hr.2 y (g y) hy (mapsOff g hgx hy)
        refine ⟨(n, n⁻¹ * g), Finset.mem_product.mpr ⟨hnN, mem_two.mpr ⟨?_, ?_, ?_⟩⟩,
          by simp⟩
        · exact G.mul_mem _ _ (G.inv_mem _ (H n hnN).1) hgG
        · change n⁻¹ (g x) = x
          exact congrArg (fun z => n⁻¹ z) (hgx.trans (H n hnN).2.symm) |>.trans (inv_eval n x)
        · change n⁻¹ (g y) = y
          rw [← hny, inv_eval]
    · ext a
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => hr.1 a h.1 y hy (mem_two.mp h.2).2.2,
        fun h => h ▸ ⟨hn.1, mem_two.mpr ⟨G.one_mem, rfl, rfl⟩⟩⟩
    · intro g hg
      let C := N.filter (fun h => g * h * g⁻¹ = h)
      let E := C.image (fun a => a y)
      have commute (a : Equiv.Perm X) (ha : a ∈ N) : g * a * g⁻¹ = a ↔ g (a y) = a y :=
        ⟨fun he => by
          have h := congrArg (fun b : Equiv.Perm X => b y) (mul_inv_eq_iff_eq_mul.mp he)
          change g (a y) = a (g y) at h
          rwa [(mem_two.mp hg).2.2] at h, fun he => by
          apply eval_inj hn hr.1 hy (hn.2.2.2.2.2 g (mem_point.mpr
            ⟨(mem_two.mp hg).1, (mem_two.mp hg).2.1⟩) a ha) ha
          change g (a (g⁻¹ y)) = a y
          have hgy : g⁻¹ y = y := by conv_lhs => rw [← (mem_two.mp hg).2.2, inv_eval]
          rwa [hgy]⟩
      have hE : fixSet g = insert x E := by
        ext u
        simp only [mem_fix, Finset.mem_insert, E, C, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hu
          by_cases hux : u = x
          · exact Or.inl hux
          · obtain ⟨a, ha, hau⟩ := hr.2 y u hy hux
            exact Or.inr ⟨a, ⟨ha, (commute a ha).2 (hau ▸ hu)⟩, hau⟩
        · rintro (rfl | ⟨a, ⟨ha, hc⟩, rfl⟩)
          · exact (mem_two.mp hg).2.1
          · exact (commute a ha).1 hc
      have hxE : x ∉ E := by
        intro hx
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
        exact mapsOff a (H a (Finset.mem_filter.mp ha).1).2 hy he
      rw [hE, Finset.card_insert_of_notMem hxE,
        Finset.card_image_of_injOn ((eval_inj hn hr.1 hy).mono
          (by intro a ha; exact (Finset.mem_filter.mp ha).1)), Nat.add_comm]
  · intro hX g hg hcomm
    obtain ⟨y, hy⟩ := some_other hX x
    obtain ⟨a, ha, hay⟩ := hr.2 y (g y) hy (mapsOff g (mem_point.mp hg).2 hy)
    suffices he : g = a from he ▸ ha
    ext z
    by_cases hz : z = x
    · subst z
      exact (mem_point.mp hg).2.trans (H a ha).2.symm
    · obtain ⟨b, hb, rfl⟩ := hr.2 y z hy hz
      calc
        g (b y) = b (g y) := congrArg (fun p : Equiv.Perm X => p y) (hcomm b hb)
        _ = b (a y) := by rw [hay]
        _ = a (b y) := congrArg (fun p : Equiv.Perm X => p y) (hn.2.2.2.2.1 b hb a ha)

private theorem third {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hn : IsAbelianNormalInStab G x N) (ho : N.card % 2 = 1)
    (he : Fintype.card X % 2 = 0) :
    (∀ t ∈ G.carrier, t ≠ 1 → t * t = 1 → (fixSet t).card % 2 = 0 ∧ t ∉ N) ∧
    (ActsRegularlyOff N x →
      ∀ t ∈ pointStab G x, t ≠ 1 → t * t = 1 → (fixSet t).card ≤ 2 →
        (fixSet t).card = 2 ∧ ∀ h ∈ N, t * h * t⁻¹ = h⁻¹) := by
  have stable (t : Equiv.Perm X) (ht : t * t = 1) : Function.Involutive t := fun y =>
    congrArg (fun p : Equiv.Perm X => p y) ht
  have fixed (t : Equiv.Perm X) (ht : t * t = 1) : (fixSet t).card % 2 = 0 := by
    have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (fun z => t z = z)
    have hm := parity t (stable t ht) (Finset.univ.filter (fun z => ¬ t z = z)) (by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh =>
        hz' (hh.symm.trans (stable t ht z))⟩, hz'⟩)
    change (fixSet t).card + _ = _ at hu
    rw [Finset.card_univ] at hu
    omega
  constructor
  · intro t _ ht ht2
    refine ⟨fixed t ht2, fun htn => ?_⟩
    have hp := parity (fun a => t * a) (fun a => by change t * (t * a) = a; rw [← mul_assoc, ht2, one_mul]) N
      (fun a ha => ⟨hn.2.2.1 _ htn _ ha, fun hh => ht (mul_right_cancel (hh.trans (one_mul a).symm))⟩)
    omega
  · intro hr t ht _ ht2 hle
    have hx : x ∈ fixSet t := mem_fix.mpr (mem_point.mp ht).2
    have hpos := Finset.card_pos.mpr (⟨x, hx⟩ : (fixSet t).Nonempty)
    have hcard : (fixSet t).card = 2 := by have := fixed t ht2; omega
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ fixSet t, y ≠ x := by
      by_contra! h
      have hin : fixSet t ⊆ {x} := fun a ha => Finset.mem_singleton.mpr (h a ha)
      have hh := Finset.card_le_card hin
      simp [hcard] at hh
    have htxy := mem_two.mpr ⟨(mem_point.mp ht).1, (mem_point.mp ht).2, mem_fix.mp hy⟩
    let C := N.filter (fun h => t * h * t⁻¹ = h)
    have hc : C.card = 1 := by
      have hh := ((regular hn hr).1 y hyx).2.2 t htxy
      change (fixSet t).card = 1 + C.card at hh
      omega
    have h1 : (1 : Equiv.Perm X) ∈ C := by simp [C, hn.1]
    have hC (a : Equiv.Perm X) (ha : a ∈ C) : a = 1 := by
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
      rw [hb] at ha h1
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp h1).symm
    refine ⟨hcard, fun h hh => ?_⟩
    let u := t * h * t⁻¹
    have hu : u ∈ N := hn.2.2.2.2.2 t ht h hh
    have htu : t * u * t⁻¹ = h := by
      dsimp [u]
      calc
        t * (t * h * t⁻¹) * t⁻¹ = (t * t) * h * (t * t)⁻¹ := by group
        _ = h := by simp [ht2]
    have hhu : h * u ∈ C := by
      refine Finset.mem_filter.mpr ⟨hn.2.2.1 _ hh _ hu, ?_⟩
      calc
        t * (h * u) * t⁻¹ = (t * h * t⁻¹) * (t * u * t⁻¹) := by group
        _ = h * u := by rw [htu]; exact hn.2.2.2.2.1 u hu h hh
    exact eq_inv_of_mul_eq_one_right (hC _ hhu)

end Perm

section Field

variable {K : Type*} [Field K]

private def U : Option K → K
  | none => 1
  | some z => z

private def V : Option K → K
  | none => 0
  | some _ => 1

private def projective (g : Equiv.Perm (Option K)) : Prop :=
  ∃ a b c d : K, a * d - b * c ≠ 0 ∧
    ∀ z, ∃ r : K, r ≠ 0 ∧ r * U (g z) = a * U z + b * V z ∧
      r * V (g z) = c * U z + d * V z

private theorem projective_one : projective (1 : Equiv.Perm (Option K)) := by
  refine ⟨1, 0, 0, 1, by simp, fun z => ⟨1, one_ne_zero, ?_, ?_⟩⟩ <;> simp

private theorem projective_mul {g h : Equiv.Perm (Option K)}
    (hg : projective g) (hh : projective h) : projective (g * h) := by
  obtain ⟨a, b, c, d, hg, Hg⟩ := hg
  obtain ⟨e, f, j, k, hh, Hh⟩ := hh
  refine ⟨a*e+b*j, a*f+b*k, c*e+d*j, c*f+d*k, ?_, ?_⟩
  · convert mul_ne_zero hg hh using 1
    ring
  · intro z
    obtain ⟨s, hs, hs₁, hs₂⟩ := Hg (h z)
    obtain ⟨r, hr, hr₁, hr₂⟩ := Hh z
    refine ⟨r*s, mul_ne_zero hr hs, ?_, ?_⟩
    · change r*s*U (g (h z)) = _
      linear_combination r*hs₁ + a*hr₁ + b*hr₂
    · change r*s*V (g (h z)) = _
      linear_combination r*hs₂ + c*hr₁ + d*hr₂

private theorem projective_inv {g : Equiv.Perm (Option K)} (hg : projective g) :
    projective g⁻¹ := by
  obtain ⟨a, b, c, d, hd, H⟩ := hg
  refine ⟨d, -b, -c, a, ?_, ?_⟩
  · convert hd using 1
    ring
  · intro z
    obtain ⟨r, hr, hr₁, hr₂⟩ := H (g⁻¹ z)
    rw [eval_inv] at hr₁ hr₂
    refine ⟨(a*d-b*c)/r, div_ne_zero hd hr, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_comm, eq_div_iff hr]
      linear_combination d*hr₁ - b*hr₂
    · rw [div_mul_eq_mul_div, eq_comm, eq_div_iff hr]
      linear_combination a*hr₂ - c*hr₁

private def affine (a b : K) (ha : a ≠ 0) : Equiv.Perm (Option K) :=
  Equiv.optionCongr
    { toFun := fun z => a*z+b
      invFun := fun z => (z-b)/a
      left_inv := fun z => by field_simp [ha]; ring
      right_inv := fun z => by field_simp [ha]; ring }

@[local simp] private theorem affine_none (a b : K) (ha : a ≠ 0) :
    affine a b ha none = none := rfl

@[local simp] private theorem affine_some (a b : K) (ha : a ≠ 0) (z : K) :
    affine a b ha (some z) = some (a*z+b) := rfl

private theorem projective_affine (a b : K) (ha : a ≠ 0) : projective (affine a b ha) := by
  refine ⟨a, b, 0, 1, by simpa using ha, fun z => ?_⟩
  cases z with
  | none => exact ⟨a, ha, by simp [U, V], by simp [U, V]⟩
  | some z => exact ⟨1, one_ne_zero, by simp [U, V], by simp [U, V]⟩

private theorem fixing_affine {g : Equiv.Perm (Option K)} (hg : projective g)
    (h : g none = none) : ∃ a b : K, ∃ ha : a ≠ 0, g = affine a b ha := by
  obtain ⟨a, b, c, d, hd, H⟩ := hg
  obtain ⟨r, _, _, hr⟩ := H none
  have hc : c = 0 := by simpa [h, V, U, eq_comm] using hr
  subst c
  have hab : a*d ≠ 0 := by simpa using hd
  have hA : a ≠ 0 := left_ne_zero_of_mul hab
  have hD : d ≠ 0 := right_ne_zero_of_mul hab
  refine ⟨a/d, b/d, div_ne_zero hA hD, ?_⟩
  apply Equiv.ext
  intro z
  cases z with
  | none => exact h
  | some z =>
    obtain ⟨s, _, hs₁, hs₂⟩ := H (some z)
    cases e : g (some z) with
    | none => exact False.elim (Option.some_ne_none z (g.injective (e.trans h.symm)))
    | some w =>
      simp only [e, U, V, mul_one, zero_mul, zero_add] at hs₁ hs₂
      rw [affine_some, Option.some.injEq]
      subst s
      rw [div_mul_eq_mul_div, ← add_div]
      exact (eq_div_iff hD).2 (by simpa [mul_comm] using hs₁)

private def transl (b : K) : Equiv.Perm (Option K) := affine 1 b one_ne_zero

@[local simp] private theorem transl_none (b : K) : transl b none = none := rfl

@[local simp] private theorem transl_some (b z : K) : transl b (some z) = some (z+b) := by
  simp [transl]

private theorem transl_inj : Function.Injective (transl (K := K)) := by
  intro b c h
  simpa using congrArg (fun p : Equiv.Perm (Option K) => p (some 0)) h

private theorem transl_zero : transl (0 : K) = 1 := by
  apply Equiv.ext
  intro z
  cases z <;> simp

private theorem transl_add (b c : K) : transl b * transl c = transl (b+c) := by
  apply Equiv.ext
  intro z
  cases z <;> simp [Equiv.Perm.mul_apply, add_comm, add_left_comm]

private theorem affine_transl (a b c : K) (ha : a ≠ 0) :
    affine a b ha * transl c = transl (a*c) * affine a b ha := by
  apply Equiv.ext
  intro z
  cases z with
  | none => rfl
  | some z =>
    simp only [Equiv.Perm.mul_apply, transl_some, affine_some, Option.some.injEq]
    ring

private noncomputable def flipFn (z : Option K) : Option K := by
  classical
  exact match z with
    | none => some 0
    | some u => if u = 0 then none else some u⁻¹

private noncomputable def flip : Equiv.Perm (Option K) where
  toFun := flipFn
  invFun := flipFn
  left_inv := by
    classical
    rintro (_ | u)
    · simp [flipFn]
    · by_cases h : u = 0 <;> simp [flipFn, h]
  right_inv := by
    classical
    rintro (_ | u)
    · simp [flipFn]
    · by_cases h : u = 0 <;> simp [flipFn, h]

private theorem flip_zero : flip (some (0 : K)) = none := by simp [flip, flipFn]

private theorem projective_flip : projective (flip : Equiv.Perm (Option K)) := by
  classical
  refine ⟨0, 1, 1, 0, by simp, fun z => ?_⟩
  cases z with
  | none => exact ⟨1, one_ne_zero, by simp [flip, flipFn, U, V], by simp [flip, flipFn, U, V]⟩
  | some z =>
    by_cases hz : z = 0
    · subst z
      exact ⟨1, one_ne_zero, by simp [flip, flipFn, U, V], by simp [flip, flipFn, U, V]⟩
    · exact ⟨z, hz, by simp [flip, flipFn, hz, U, V], by simp [flip, flipFn, hz, U, V]⟩

private theorem realization [Fintype K] [DecidableEq K] (hK : Fintype.card K % 2 = 1) :
    ∃ (G : FinPermGroup (Option K)) (N : Finset (Equiv.Perm (Option K))),
      Fintype.card (Option K) = Fintype.card K + 1 ∧ N.card = Fintype.card K ∧
      IsDoublyTransitive G ∧ IsAbelianNormalInStab G none N ∧ ActsRegularlyOff N none ∧
      ∃ t ∈ pointStab G none, t ≠ 1 ∧ t * t = 1 ∧ (fixSet t).card = 2 := by
  classical
  let G : FinPermGroup (Option K) :=
    { carrier := Finset.univ.filter projective
      one_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, projective_one⟩
      mul_mem := fun _ _ hg hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        projective_mul (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2⟩
      inv_mem := fun _ hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        projective_inv (Finset.mem_filter.mp hg).2⟩ }
  let N := (Finset.univ : Finset K).image transl
  have mg {g : Equiv.Perm (Option K)} : g ∈ G.carrier ↔ projective g := by simp [G]
  have mn {g : Equiv.Perm (Option K)} : g ∈ N ↔ ∃ b : K, transl b = g := by simp [N]
  have tr (b : K) : projective (transl b) := projective_affine 1 b one_ne_zero
  have toNone (p : Option K) : ∃ g : Equiv.Perm (Option K), projective g ∧ g p = none := by
    cases p with
    | none => exact ⟨1, projective_one, rfl⟩
    | some z =>
      refine ⟨flip * transl (-z), projective_mul projective_flip (tr _), ?_⟩
      simpa only [Equiv.Perm.mul_apply, transl_some, add_neg_cancel] using (flip_zero (K := K))
  have toPair (p q : Option K) (hpq : p ≠ q) :
      ∃ g : Equiv.Perm (Option K), projective g ∧ g p = none ∧ g q = some 0 := by
    obtain ⟨g, hg, hp⟩ := toNone p
    cases hq : g q with
    | none => exact False.elim (hpq (g.injective (hp.trans hq.symm)))
    | some z =>
      refine ⟨transl (-z) * g, projective_mul (tr _) hg, ?_, ?_⟩ <;>
        simp [Equiv.Perm.mul_apply, hp, hq]
  refine ⟨G, N, Fintype.card_option, ?_, ?_, ?_, ?_, ?_⟩
  · simp [N, Finset.card_image_of_injective _ transl_inj]
  · intro p q p' q' hpq hpq'
    obtain ⟨g, hg, hgp, hgq⟩ := toPair p q hpq
    obtain ⟨h, hh, hhp, hhq⟩ := toPair p' q' hpq'
    refine ⟨h⁻¹ * g, mg.mpr (projective_mul (projective_inv hh) hg), ?_, ?_⟩
    · change h⁻¹ (g p) = p'
      rw [hgp, ← hhp, inv_eval]
    · change h⁻¹ (g q) = q'
      rw [hgq, ← hhq, inv_eval]
  · refine ⟨mn.mpr ⟨0, transl_zero⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨b, rfl⟩ := mn.mp hg
      exact mem_point.mpr ⟨mg.mpr (tr b), transl_none b⟩
    · intro g hg h hh
      obtain ⟨b, rfl⟩ := mn.mp hg
      obtain ⟨c, rfl⟩ := mn.mp hh
      exact mn.mpr ⟨b+c, (transl_add b c).symm⟩
    · intro g hg
      obtain ⟨b, rfl⟩ := mn.mp hg
      refine mn.mpr ⟨-b, eq_inv_of_mul_eq_one_right ?_⟩
      rw [transl_add, add_neg_cancel, transl_zero]
    · intro g hg h hh
      obtain ⟨b, rfl⟩ := mn.mp hg
      obtain ⟨c, rfl⟩ := mn.mp hh
      rw [transl_add, transl_add, add_comm]
    · intro g hg h hh
      obtain ⟨b, rfl⟩ := mn.mp hh
      obtain ⟨a, c, ha, rfl⟩ := fixing_affine (mg.mp (mem_point.mp hg).1) (mem_point.mp hg).2
      refine mn.mpr ⟨a*b, ?_⟩
      rw [affine_transl, mul_assoc, mul_inv_cancel, mul_one]
  · constructor
    · intro g hg y hy hy'
      obtain ⟨b, rfl⟩ := mn.mp hg
      cases y with
      | none => exact (hy rfl).elim
      | some z =>
        have hb : b = 0 := by
          have he : z + b = z := by simpa using hy'
          exact add_left_cancel (he.trans (add_zero z).symm)
        simpa [hb] using (transl_zero (K := K))
    · intro y z hy hz
      cases y with
      | none => exact (hy rfl).elim
      | some y =>
        cases z with
        | none => exact (hz rfl).elim
        | some z =>
          exact ⟨transl (z-y), mn.mpr ⟨_, rfl⟩, by simp⟩
  · let t : Equiv.Perm (Option K) := affine (-1) 0 (neg_ne_zero.mpr one_ne_zero)
    have ht (z : K) : t (some z) = some (-z) := by simp [t]
    have h2 : (2 : K) ≠ 0 := by
      intro h
      have hh := (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec K 2).mp h)
      rcases hh with hh | hh
      · exact CharP.ringChar_ne_one hh
      · have := FiniteField.even_card_iff_char_two.mp hh
        omega
    refine ⟨t, mem_point.mpr ⟨mg.mpr (projective_affine _ _ _), rfl⟩, ?_, ?_, ?_⟩
    · intro he
      have hn : -(1 : K) = 1 := by
        have h := congrArg (fun a : Equiv.Perm (Option K) => a (some 1)) he
        simpa only [ht, Equiv.Perm.one_apply, Option.some.injEq] using h
      apply h2
      linear_combination -hn
    · apply Equiv.ext
      intro z
      cases z with
      | none => rfl
      | some z => simp [Equiv.Perm.mul_apply, ht]
    · have hfix : fixSet t = {none, some 0} := by
        ext z
        cases z with
        | none => simp [mem_fix, t]
        | some z =>
          simp only [mem_fix, ht, Option.some.injEq, Finset.mem_insert,
            Finset.mem_singleton, Option.some_ne_none, false_or]
          constructor
          · intro hz
            have hz' : (2 : K)*z = 0 := by linear_combination -hz
            exact (mul_eq_zero.mp hz').resolve_left h2
          · rintro rfl
            exact neg_zero
      rw [hfix]
      simp

end Field

end OMA.Mo470826Helper

open OMA.Mo470826Helper in
theorem OMA.solution : type_of% @OMA.S_mo_470826.main := by
  constructor
  · intro X _ _ G x N hX ht hn hs
    have hfirst := first hX ht hn hs
    exact ⟨hfirst, fun hr => ⟨(regular hn hr).1, (regular hn hr).2 hX⟩,
      fun he => third hn (hfirst.2.1 he) he⟩
  · intro K _ _ _ hK
    exact realization hK
