import OMAStatements.S_mo_57763
import Mathlib

-- Problem: mo-57763
-- Upstream: https://mathoverflow.net/questions/57763
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_57763
open OMA.S_mo_57763

theorem supList_le_iff (f : Baire) (l : List Baire) (n k : Nat) :
    supList f l n ≤ k ↔ f n ≤ k ∧ ∀ e ∈ l, e n ≤ k := by
  induction l with
  | nil => simp [supList]
  | cons e es ih =>
    simp only [supList, ptMax, max_le_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨he, hf, hs⟩
      refine ⟨hf, ?_⟩
      intro a ha
      rcases ha with rfl | ha
      · exact he
      · exact hs a ha
    · rintro ⟨hf, hs⟩
      exact ⟨hs e (Or.inl rfl), hf, fun a ha => hs a (Or.inr ha)⟩

theorem bound_le_iff {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (p : JechCond F) (n k : Nat) :
    (jechToHechler hmax p).bound n ≤ k ↔
      ∀ e : {f : Baire // F f}, JechMem e p → e.val n ≤ k := by
  change supList p.head.val (p.tail.map Subtype.val) n ≤ k ↔ _
  rw [supList_le_iff]
  constructor
  · rintro ⟨hh, ht⟩ e (he | he)
    · simpa [he] using hh
    · exact ht e.val (List.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h
    refine ⟨h p.head (Or.inl rfl), ?_⟩
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact h a (Or.inr ha)

theorem member_le_bound {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (p : JechCond F) (e : {f : Baire // F f}) (he : JechMem e p) (n : Nat) :
    e.val n ≤ (jechToHechler hmax p).bound n :=
  (bound_le_iff hmax p n _).mp (Nat.le_refl _) e he

theorem map_order {F : Baire → Prop} (hmax : ClosedUnderMax F)
    (p q : JechCond F) (h : JechLe q p) :
    HechlerLe (jechToHechler hmax q) (jechToHechler hmax p) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro n
    exact (bound_le_iff hmax p n _).mpr
      (fun e he => member_le_bound hmax q e (h.2.1 e he) n)
  · intro n hn hl
    change (jechToHechler hmax p).bound n < q.stem[n]
    have hh : ∀ e : {f : Baire // F f}, JechMem e p → e.val n < q.stem[n] :=
      fun e he => h.2.2 e he n hn hl
    have hp := hh p.head (Or.inl rfl)
    have hb : (jechToHechler hmax p).bound n ≤ q.stem[n] - 1 :=
      (bound_le_iff hmax p n _).mpr (fun e he => by have := hh e he; omega)
    omega

theorem countable_not_dom (P : Type) (p0 : P) (le : P → P → Prop)
    (d : BaireName P le) (D : Nat → P)
    (ht : ∀ a b c : P, le a b → le b c → le a c)
    (hd : ∀ p : P, ∃ i : Nat, le (D i) p) :
    ¬ ForcesDominating le d := by
  classical
  have hex : ∀ i n, ∃ r k, le r (D i) ∧ d.decides n k r :=
    fun i n => d.dense n (D i)
  choose r k hr hk using hex
  let g : Baire := fun n => (Finset.range (n + 1)).sup (fun i => k i n) + 1
  intro h
  obtain ⟨q, N, _, hq⟩ := h g p0
  obtain ⟨i, hi⟩ := hd q
  let n := max N i
  have hle : k i n ≤ (Finset.range (n + 1)).sup (fun j => k j n) :=
    Finset.le_sup (f := fun j => k j n) (Finset.mem_range.mpr (by dsimp [n]; omega))
  have hge := hq n (k i n) (r i n) (le_max_left _ _) (ht _ _ _ (hr i n) hi) (hk i n)
  dsimp [g] at hge
  omega

end OMA.Aux_mo_57763

open OMA.S_mo_57763 OMA.Aux_mo_57763 in
theorem OMA.solution : type_of% @OMA.S_mo_57763.main := by
  classical
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro F hd
    have hc : ∀ (s : Stem) (f g : Baire) (hf : F f) (hg : F g),
        Compatible (HechlerLe (F := F)) ⟨s, f, hf⟩ ⟨s, g, hg⟩ := by
      intro s f g hf hg
      obtain ⟨h, hh, hfh, hgh⟩ := hd f g hf hg
      refine ⟨⟨s, h, hh⟩, ⟨⟨[], by simp⟩, hfh, ?_⟩, ⟨⟨[], by simp⟩, hgh, ?_⟩⟩ <;>
        exact fun n hn hl => (Nat.not_lt_of_ge hl hn).elim
    refine ⟨hc, ?_⟩
    intro A ha
    refine ⟨fun p => Encodable.encode p.val.stem, ?_⟩
    intro p q he
    have hs : p.val.stem = q.val.stem := Encodable.encode_injective he
    apply Subtype.ext
    by_contra h
    apply ha p.val q.val p.property q.property h
    rcases p with ⟨⟨s, f, hf⟩, hp⟩
    rcases q with ⟨⟨t, g, hg⟩, hq⟩
    change s = t at hs
    subst t
    exact hc s f g hf hg
  · intro F hmax
    refine ⟨map_order hmax, ?_, ?_⟩
    · intro p q
      constructor
      · rintro ⟨r, hrp, hrq⟩
        exact ⟨jechToHechler hmax r, map_order hmax p r hrp, map_order hmax q r hrq⟩
      · rintro ⟨r, hrp, hrq⟩
        let t : JechCond F := ⟨r.stem, p.head, p.tail ++ q.head :: q.tail⟩
        have hp : ∀ e, JechMem e p → JechMem e t := by
          intro e he
          rcases he with he | he
          · exact Or.inl he
          · exact Or.inr (List.mem_append_left _ he)
        have hq : ∀ e, JechMem e q → JechMem e t := by
          intro e he
          apply Or.inr
          apply List.mem_append_right
          exact List.mem_cons.mpr he
        refine ⟨t, ⟨hrp.1, hp, ?_⟩, ⟨hrq.1, hq, ?_⟩⟩
        · intro e he n hn hl
          exact lt_of_le_of_lt (member_le_bound hmax p e he n) (hrp.2.2 n hn hl)
        · intro e he n hn hl
          exact lt_of_le_of_lt (member_le_bound hmax q e he n) (hrq.2.2 n hn hl)
    · intro r
      cases r with
      | mk s f hf => exact ⟨⟨s, ⟨f, hf⟩, []⟩, rfl⟩
  · intro F b hb p N
    obtain ⟨M, hM⟩ := hb p.bound p.bound_mem
    let m := max (max N M) p.stem.length
    let l : List Nat := List.ofFn (fun i : Fin (m + 1 - p.stem.length) =>
      p.bound (p.stem.length + i.val) + 1)
    let q : HechlerCond F := ⟨p.stem ++ l, p.bound, p.bound_mem⟩
    have hlen : q.stem.length = m + 1 := by
      simp [q, l]
      dsimp [m]
      omega
    have hs : p.stem.length ≤ m := le_max_right _ _
    have hv : ∀ n (hn : n < q.stem.length), p.stem.length ≤ n →
        q.stem[n] = p.bound n + 1 := by
      intro n hn hle
      change (p.stem ++ l)[n] = _
      rw [List.getElem_append_right hle]
      simp only [l, List.getElem_ofFn]
      rw [Nat.add_sub_of_le hle]
    refine ⟨q, m, by omega, ⟨⟨l, rfl⟩, fun _ => le_rfl, ?_⟩, ?_, ?_⟩
    · intro n hn hl
      rw [hv n hn hl]
      omega
    · dsimp [m]
      omega
    · rw [hv m _ hs]
      have hbm := hM m (by dsimp [m]; omega) trivial
      omega
  · intro F enum he
    let b : Baire := fun n => (Finset.range (n + 1)).sup (fun i => enum i n)
    refine ⟨b, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ := he f hf
    refine ⟨i, fun n hn _ => ?_⟩
    exact Finset.le_sup (f := fun j => enum j n) (Finset.mem_range.mpr (by omega))
  · exact countable_not_dom
  · intro F A hd _ hdom g p
    obtain ⟨f, hf, N, hN⟩ := hdom g
    obtain ⟨h, hh, hph, hfh⟩ := hd p.bound f p.bound_mem hf
    let q : HechlerCond F := ⟨p.stem, h, hh⟩
    refine ⟨q, N, ⟨⟨[], by simp [q]⟩, hph, ?_⟩, ?_⟩
    · intro n hn hl
      change n < p.stem.length at hn
      omega
    · intro r m hm hr hNm hpm ha
      exact lt_of_le_of_lt (le_trans (hN m hNm ha) (hfh m)) (hr.2.2 m hm hpm)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g hf hg
      refine ⟨ptMax f g, ?_, fun n => le_max_left _ _, fun n => le_max_right _ _⟩
      intro M
      obtain ⟨Nf, hNf⟩ := hf M
      obtain ⟨Ng, hNg⟩ := hg M
      refine ⟨max Nf Ng, ?_⟩
      intro n hn
      have h1 := hNf n (le_trans (le_max_left _ _) hn)
      have h2 := hNg n (le_trans (le_max_right _ _) hn)
      dsimp [ptMax, id] at *
      omega
    · intro f g hg hfg M
      obtain ⟨N, hN⟩ := hg M
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      have h2 := hfg n
      omega
    · intro f hf
      refine ⟨fun n => f n + 1, ?_, fun n => Nat.le_succ _, ⟨0, Nat.lt_succ_self _⟩⟩
      intro M
      obtain ⟨N, hN⟩ := hf (M + 1)
      refine ⟨N, fun n hn => ?_⟩
      have hh := hN n hn
      change f n + (M + 1) ≤ n at hh
      change f n + 1 + M ≤ n
      omega
    · intro f hf
      obtain ⟨N, hN⟩ := hf 0
      exact ⟨N, fun n hn _ => by simpa using hN n hn⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro f g _ _
      exact ⟨ptMax f g, trivial, fun n => le_max_left _ _, fun n => le_max_right _ _⟩
    · intro f g _ _
      trivial
    · intro g
      exact ⟨g, trivial, 0, fun _ _ _ => le_rfl⟩
