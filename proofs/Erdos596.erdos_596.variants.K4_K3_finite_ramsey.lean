import FormalConjectures.ErdosProblems.«596»
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Pigeonhole

namespace OMA.E596
open Finset SimpleGraph Combinatorics
open scoped Classical

private lemma triRamsey : ∀ n : ℕ, ∃ m : ℕ, ∀ C : Fin m × Fin m → Fin (n + 1),
    ∃ a b c : Fin m, a < b ∧ b < c ∧ C (a, b) = C (a, c) ∧ C (a, b) = C (b, c)
  | 0 => ⟨3, fun _ => ⟨0, 1, 2, by decide, by decide, Fin.ext (by omega), Fin.ext (by omega)⟩⟩
  | n + 1 => by
    obtain ⟨m, hm⟩ := triRamsey n
    let N := (n + 2) * m
    refine ⟨N + 1, fun C => ?_⟩
    obtain ⟨q, _, hq⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin (n + 2)))) (f := fun i => C (0, i.succ))
      (fun _ _ => mem_univ _) univ_nonempty (show _ * m ≤ _ by simp [N])
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hq
    let f (i : Fin m) : Fin (N + 1) := (T.orderEmbOfFin hcard i).succ
    have hf : StrictMono f := fun _ _ h => Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hcard).strictMono h)
    have f0 (i : Fin m) : C (0, f i) = q := (mem_filter.mp (hT (T.orderEmbOfFin_mem hcard i))).2
    by_cases hex : ∃ i j : Fin m, i < j ∧ C (f i, f j) = q
    · obtain ⟨i, j, hij, he⟩ := hex
      exact ⟨0, f i, f j, Fin.succ_pos _, hf hij, (f0 i).trans (f0 j).symm, (f0 i).trans he.symm⟩
    · let U := (univ : Finset (Fin (n + 2))).erase q
      have hU : U.card = n + 1 := by simp [U]
      let lo (d : Fin (n + 2)) : Fin (n + 1) := if h : d ∈ U then U.equivFinOfCardEq hU ⟨d, h⟩ else 0
      have al {i j : Fin m} (h : i < j) : C (f i, f j) ∈ U :=
        mem_erase_of_ne_of_mem (fun eq => hex ⟨i, j, h, eq⟩) (mem_univ _)
      have dec {d e} (hd : d ∈ U) (he : e ∈ U) (eq : lo d = lo e) : d = e := by simpa [lo, hd, he] using eq
      obtain ⟨a, b, c, hab, hbc, h1, h2⟩ := hm fun ij => lo (C (f ij.1, f ij.2))
      exact ⟨f a, f b, f c, hf hab, hf hbc, dec (al hab) (al (hab.trans hbc)) h1, dec (al hab) (al hbc) h2⟩

private structure Sys (P : Type) where
  V : Type
  fin : Finite V
  G : SimpleGraph V
  part : V → P
  prop : ∀ {x y}, G.Adj x y → part x ≠ part y
  four : ∀ f : Fin 4 → V, ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)

private instance {P : Type} (S : Sys P) : Finite S.V := S.fin

variable {P : Type} [DecidableEq P] (S : Sys P) (a b : P)

private abbrev Alph := {e : S.V × S.V // S.part e.1 = a ∧ S.part e.2 = b ∧ S.G.Adj e.1 e.2}
private abbrev Ln (ι : Type) := Line (Alph S a b) ι
private instance {ι : Type} [Finite ι] : Finite (Ln S a b ι) := Finite.of_injective Line.idxFun fun _ _ h => Line.ext h
private abbrev Vtx (ι : Type) := (Bool × (ι → S.V)) ⊕ (Ln S a b ι × S.V)

variable {S a b} {ι : Type}

private def vpart : Vtx S a b ι → P
  | .inl (l, _) => if l then a else b
  | .inr (_, v) => S.part v

private def tag : Vtx S a b ι → Option (Ln S a b ι)
  | .inl _ => none
  | .inr (l, _) => some l

private abbrev fits (l : Ln S a b ι) (x : Vtx S a b ι) := tag x = none ∨ tag x = some l

private noncomputable def rd (l : Ln S a b ι) : Vtx S a b ι → S.V
  | .inl (_, w) => w l.proper.choose
  | .inr (_, v) => v

private def lG : SimpleGraph (Vtx S a b ι) where
  Adj x y := vpart x ≠ vpart y ∧ (∃ l, fits l x ∧ fits l y) ∧ ∀ l, fits l x → fits l y → S.G.Adj (rd l x) (rd l y)
  symm := ⟨fun _ _ ⟨hne, ⟨l, hx, hy⟩, h⟩ => ⟨hne.symm, ⟨l, hy, hx⟩, fun k hk ht => (h k ht hk).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def pl (l : Ln S a b ι) (v : S.V) : Vtx S a b ι :=
  if S.part v = a then .inl (true, l.map (·.val.1) v)
  else if S.part v = b then .inl (false, l.map (·.val.2) v)
  else .inr (l, v)

private lemma pl_part (l : Ln S a b ι) (v : S.V) : vpart (pl l v) = S.part v := by
  by_cases ha : S.part v = a <;> by_cases hb : S.part v = b <;> simp_all [pl, vpart]

private lemma pl_fits (l : Ln S a b ι) (v : S.V) : fits l (pl l v) := by
  by_cases ha : S.part v = a <;> by_cases hb : S.part v = b <;> simp_all [fits, tag, pl]

private lemma pl_rd (l : Ln S a b ι) (v : S.V) : rd l (pl l v) = v := by
  unfold pl; split
  · simp [rd, Line.map, l.proper.choose_spec]
  split
  · simp [rd, Line.map, l.proper.choose_spec]
  · rfl

private lemma pl_adj (hab : a ≠ b) (l : Ln S a b ι) {v w : S.V} (h : S.G.Adj v w) :
    lG.Adj (pl l v) (pl l w) := by
  refine ⟨by simpa only [pl_part] using S.prop h, ⟨l, pl_fits l v, pl_fits l w⟩, fun k hv hw => ?_⟩
  by_cases hkl : k = l
  · subst k; simpa only [pl_rd] using h
  have sp (x : S.V) (hx : fits k (pl l x)) : S.part x = a ∨ S.part x = b := by
    by_contra! hn; simp [fits, tag, pl, hn.1, hn.2, Ne.symm hkl] at hx
  rcases sp v hv with hva | hvb <;> rcases sp w hw with hwa | hwb
  · exact (S.prop h (hva.trans hwa.symm)).elim
  · cases hi : l.idxFun k.proper.choose with
    | none => simpa [rd, pl, hva, hwb, Ne.symm hab, Line.map, hi] using h
    | some e => simpa [rd, pl, hva, hwb, Ne.symm hab, Line.map, hi] using e.2.2.2
  · cases hi : l.idxFun k.proper.choose with
    | none => simpa [rd, pl, hvb, hwa, Ne.symm hab, Line.map, hi] using h
    | some e => simpa [rd, pl, hvb, hwa, Ne.symm hab, Line.map, hi] using e.2.2.2.symm
  · exact (S.prop h (hvb.trans hwb.symm)).elim

private abbrev Pres (S T : Sys P) (f : S.V → T.V) :=
  (∀ x, T.part (f x) = S.part x) ∧ ∀ {x y}, S.G.Adj x y → T.G.Adj (f x) (f y)

private lemma focus (S : Sys P) (a b : P) {n : ℕ} (hn : 0 < n) :
    ∃ T : Sys P, ∀ C : T.V → T.V → Fin n, ∃ f : S.V → T.V,
      Pres S T f ∧ ∃ d, ∀ x y, S.part x = a → S.part y = b → S.G.Adj x y → C (f x) (f y) = d := by
  let z : Fin n := ⟨0, hn⟩
  by_cases hab : a = b
  · exact ⟨S, fun _ => ⟨id, ⟨fun _ => rfl, id⟩, z, fun _ _ hx hy h => (S.prop h (hx.trans (hab.trans hy.symm))).elim⟩⟩
  obtain ⟨ι, hι, lines⟩ := Line.exists_mono_in_high_dimension (Alph S a b) (Fin n)
  let l₀ := (lines fun _ => z).choose
  let T : Sys P := ⟨Vtx S a b ι, inferInstance, lG, vpart, (·.1), fun f hf => by
    obtain ⟨l, hl⟩ : ∃ l : Ln S a b ι, ∀ i, fits l (f i) := by
      by_cases ht : ∃ i l, tag (f i) = some l
      · obtain ⟨i, l, hi⟩ := ht
        refine ⟨l, fun j => if hij : i = j then hij ▸ Or.inr hi else ?_⟩
        obtain ⟨k, hki, hkj⟩ := (hf i j hij).2.1
        exact (show k = l by simpa [fits, hi, eq_comm] using hki) ▸ hkj
      · refine ⟨l₀, fun i => Or.inl ?_⟩
        cases h : tag (f i) with | none => rfl | some l => exact (ht ⟨i, l, h⟩).elim
    exact S.four (fun i => rd l (f i)) fun i j hij => (hf i j hij).2.2 l (hl i) (hl j)⟩
  refine ⟨T, fun C => ?_⟩
  obtain ⟨l, d, hd⟩ := lines fun w => C (.inl (true, fun i => (w i).val.1)) (.inl (false, fun i => (w i).val.2))
  refine ⟨pl l, ⟨pl_part l, pl_adj hab l⟩, d, fun x y hx hy hxy => ?_⟩
  let e : Alph S a b := ⟨(x, y), hx, hy, hxy⟩
  have hL : (l.map (·.val.1)) x = fun i => (l e i).val.1 := Line.map_apply _ l e
  have hR : (l.map (·.val.2)) y = fun i => (l e i).val.2 := Line.map_apply _ l e
  simpa only [pl, hx, hy, if_true, if_pos, Ne.symm hab, if_false, hL, hR] using hd e

private lemma canonical (S : Sys P) {n : ℕ} (hn : 0 < n) (pairs : Finset (P × P)) :
    ∃ T : Sys P, ∀ C : T.V → T.V → Fin n, ∃ f : S.V → T.V,
      Pres S T f ∧ ∃ d : P × P → Fin n, ∀ x y, S.G.Adj x y → (S.part x, S.part y) ∈ pairs → C (f x) (f y) = d (S.part x, S.part y) := by
  induction pairs using Finset.induction_on with
  | empty => exact ⟨S, fun _ => ⟨id, ⟨fun _ => rfl, id⟩, fun _ => ⟨0, hn⟩, fun _ _ _ h => (notMem_empty _ h).elim⟩⟩
  | @insert p pairs _ ih =>
    obtain ⟨U, hu⟩ := ih; obtain ⟨T, ht⟩ := focus U p.1 p.2 hn
    refine ⟨T, fun C => ?_⟩
    obtain ⟨g, hg, col, hcol⟩ := ht C; obtain ⟨f, hf, d, hd⟩ := hu fun x y => C (g x) (g y)
    refine ⟨g ∘ f, ⟨fun x => (hg.1 _).trans (hf.1 x), fun h => hg.2 (hf.2 h)⟩, fun q => if q = p then col else d q, fun x y hxy hp => ?_⟩
    dsimp only
    by_cases he : (S.part x, S.part y) = p
    · rw [if_pos he]; exact hcol _ _ ((hf.1 _).trans (congrArg Prod.fst he)) ((hf.1 _).trans (congrArg Prod.snd he)) (hf.2 hxy)
    · rw [if_neg he]; exact hd _ _ hxy ((mem_insert.mp hp).resolve_left he)

end OMA.E596

open SimpleGraph OMA.E596 in
theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.K4_K3_finite_ramsey := fun n hn => by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨m, hm⟩ := triRamsey k
  let S : Sys (Fin m) := ⟨(Fin 3 → Fin m) × Fin 3, inferInstance,
    ⟨fun (t, i) (u, j) => t = u ∧ t i ≠ u j, ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun _ h => h.2 rfl⟩⟩,
    fun (t, i) => t i, (·.2), fun f hf => by
      have h := Fintype.card_le_of_injective (fun i => (f i).2) fun i j hij => by_contra fun hne =>
        let ⟨ht, hv⟩ := hf i j hne; hv (congr ht hij)
      simp at h⟩
  obtain ⟨T, ht⟩ := canonical S hn Finset.univ
  refine ⟨T.V, T.G, fun ⟨f⟩ => T.four f fun _ _ hij => f.toHom.map_adj hij, fun K hK => ?_⟩
  have cov {x y} (h : T.G.Adj x y) : ∃ i, (K i).Adj x y := by rwa [hK.1, iSup_adj] at h
  let C (x y : T.V) : Fin (k + 1) := if h : T.G.Adj x y then (cov h).choose else 0
  have covd {x y} (h : T.G.Adj x y) : (K (C x y)).Adj x y := by simpa only [C, dif_pos h] using (cov h).choose_spec
  obtain ⟨f, hf, d, hd⟩ := ht C; obtain ⟨a, b, c, hab, hbc, hac, hbc'⟩ := hm d
  let u (i : Fin 3) : S.V := (![a, b, c], i)
  have ed {x y : S.V} (h : S.G.Adj x y) : (K (d (S.part x, S.part y))).Adj (f x) (f y) :=
    hd x y h (Finset.mem_univ _) ▸ covd (hf.2 h)
  have e01 : (K (d (a, b))).Adj (f (u 0)) (f (u 1)) := ed (show S.G.Adj (u 0) (u 1) from ⟨rfl, hab.ne⟩)
  have e02 : (K (d (a, b))).Adj (f (u 0)) (f (u 2)) := hac ▸ ed (show S.G.Adj (u 0) (u 2) from ⟨rfl, (hab.trans hbc).ne⟩)
  have e12 : (K (d (a, b))).Adj (f (u 1)) (f (u 2)) := hbc' ▸ ed (show S.G.Adj (u 1) (u 2) from ⟨rfl, hbc.ne⟩)
  have eds (i j : Fin 3) (hne : i ≠ j) : (K (d (a, b))).Adj (f (u i)) (f (u j)) := by
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | exact e01 | exact e02 | exact e12 | exact e01.symm | exact e02.symm | exact e12.symm
  exact ⟨d (a, b), ⟨⟨⟨fun i => f (u i), eds _ _⟩, fun i j hij => by_contra fun hne => (eds i j hne).ne hij⟩⟩⟩
