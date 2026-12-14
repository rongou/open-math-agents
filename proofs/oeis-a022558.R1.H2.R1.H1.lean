import OMAReductions.R_oeis_a022558_R1_H2_R1
import Mathlib

/-!
For an avoider whose final entry lies below its maximum, the entries smaller than
the final entry form a subpermutation. After the longest increasing prefix of that
subpermutation, the remaining low entries follow the last high entry. Deleting
those entries gives a permutation with increasing low values. Its initial
consecutive minima account for the innermost sum.

The translation from order embeddings to explicit inequalities follows
`oeis-a022558.R1.H1`.
-/

namespace A022558LastValue

open OMA.S_oeis_a022558
open scoped BigOperators

private structure Word (n : ℕ) where
  val : ℕ → ℕ
  bound : ∀ i, i < n → val i < n
  inj : ∀ {i j}, i < n → j < n → val i = val j → i = j
  outside : ∀ i, n ≤ i → val i = 0

private instance {n : ℕ} : CoeFun (Word n) (fun _ => ℕ → ℕ) := ⟨Word.val⟩

private theorem Word.ext {n : ℕ} {p q : Word n} (h : ∀ i, i < n → p i = q i) : p = q := by
  have he : p.val = q.val := funext fun i => by
    by_cases hi : i < n
    · exact h i hi
    · rw [p.outside i (by omega), q.outside i (by omega)]
  cases p
  cases q
  cases he
  rfl

private def Word.ofPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Word n where
  val i := if hi : i < n then (p ⟨i, hi⟩).val else 0
  bound i hi := by simp [hi]
  inj := by
    intro i j hi hj h
    simp only [dif_pos hi, dif_pos hj] at h
    exact congrArg Fin.val (p.injective (Fin.ext h))
  outside i hi := dif_neg (by omega)

private theorem Word.ofPerm_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    Word.ofPerm p i.val = (p i).val := dif_pos i.isLt

private noncomputable def Word.toPerm {n : ℕ} (p : Word n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨p i.val, p.bound _ i.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => Fin.ext (p.inj i.isLt j.isLt (congrArg Fin.val h)), rfl⟩)

private theorem Word.toPerm_apply {n : ℕ} (p : Word n) (i : Fin n) :
    (p.toPerm i).val = p i.val := rfl

private noncomputable def Word.equiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Word n where
  toFun := Word.ofPerm
  invFun := Word.toPerm
  left_inv p := Equiv.ext fun i => Fin.ext (Word.ofPerm_apply p i)
  right_inv p := Word.ext fun i hi => Word.ofPerm_apply p.toPerm ⟨i, hi⟩

private instance (n : ℕ) : Finite (Word n) := Finite.of_equiv _ (Word.equiv n)

private theorem Word.surj {n : ℕ} (p : Word n) (v : ℕ) (hv : v < n) :
    ∃ i, i < n ∧ p i = v := by
  obtain ⟨i, hi⟩ := p.toPerm.surjective ⟨v, hv⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

private def Inc {n : ℕ} (p : Word n) (w : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < w → p i < p j

private def Prefix {n : ℕ} (p : Word n) (w : ℕ) : Prop := w ≤ n ∧ Inc p w

private theorem Prefix.mono {n : ℕ} {p : Word n} {a b : ℕ} (h : Prefix p b) (hab : a ≤ b) :
    Prefix p a := ⟨hab.trans h.1, fun i j hij hj => h.2 i j hij (by omega)⟩

private def Bad4 {n : ℕ} (p : Word n) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    p b < p a ∧ p a < p d ∧ p d < p c

private def Bad6 {n : ℕ} (p : Word n) : Prop :=
  ∃ a b c d e f : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < n ∧
    p b < p d ∧ p d < p f ∧ p f < p a ∧ p a < p c ∧ p c < p e

private def Good {n : ℕ} (p : Word n) : Prop := ¬ Bad4 p ∧ ¬ Bad6 p

private theorem avoids4_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    AvoidsPattern p ![2, 1, 4, 3] ↔ ¬ Bad4 (Word.ofPerm p) := by
  apply not_congr
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(f 0).val, (f 1).val, (f 2).val, (f 3).val, ?_, ?_, ?_, (f 3).isLt, ?_, ?_, ?_⟩
    · exact f.strictMono (by decide : (0 : Fin 4) < 1)
    · exact f.strictMono (by decide : (1 : Fin 4) < 2)
    · exact f.strictMono (by decide : (2 : Fin 4) < 3)
    all_goals simp only [Word.ofPerm_apply]
    · exact (hf 1 0).mpr (by decide)
    · exact (hf 0 3).mpr (by decide)
    · exact (hf 3 2).mpr (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, hba, had, hdc⟩
    let va : Fin n := ⟨a, by omega⟩
    let vb : Fin n := ⟨b, by omega⟩
    let vc : Fin n := ⟨c, by omega⟩
    let vd : Fin n := ⟨d, hd⟩
    let f : Fin 4 → Fin n := ![va, vb, vc, vd]
    have hm : StrictMono f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, va, vb, vc, vd, Fin.lt_def] at hij ⊢ <;> omega
    have hba' : (p vb).val < (p va).val := by simpa only [← Word.ofPerm_apply] using hba
    have had' : (p va).val < (p vd).val := by simpa only [← Word.ofPerm_apply] using had
    have hdc' : (p vd).val < (p vc).val := by simpa only [← Word.ofPerm_apply] using hdc
    refine ⟨OrderEmbedding.ofStrictMono f hm, fun i j => ?_⟩
    clear hba had hdc
    fin_cases i <;> fin_cases j <;>
      simp [f, Fin.lt_def, OrderEmbedding.ofStrictMono, -Fin.val_fin_lt] <;> omega

private theorem avoids6_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    AvoidsPattern p ![4, 1, 5, 2, 6, 3] ↔ ¬ Bad6 (Word.ofPerm p) := by
  apply not_congr
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val,
      ?_, ?_, ?_, ?_, ?_, (f 5).isLt, ?_, ?_, ?_, ?_, ?_⟩
    · exact f.strictMono (by decide : (0 : Fin 6) < 1)
    · exact f.strictMono (by decide : (1 : Fin 6) < 2)
    · exact f.strictMono (by decide : (2 : Fin 6) < 3)
    · exact f.strictMono (by decide : (3 : Fin 6) < 4)
    · exact f.strictMono (by decide : (4 : Fin 6) < 5)
    all_goals simp only [Word.ofPerm_apply]
    · exact (hf 1 3).mpr (by decide)
    · exact (hf 3 5).mpr (by decide)
    · exact (hf 5 0).mpr (by decide)
    · exact (hf 0 2).mpr (by decide)
    · exact (hf 2 4).mpr (by decide)
  · rintro ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf, hbd, hdf, hfa, hac, hce⟩
    let va : Fin n := ⟨a, by omega⟩
    let vb : Fin n := ⟨b, by omega⟩
    let vc : Fin n := ⟨c, by omega⟩
    let vd : Fin n := ⟨d, by omega⟩
    let ve : Fin n := ⟨e, by omega⟩
    let vf : Fin n := ⟨f, hf⟩
    let g : Fin 6 → Fin n := ![va, vb, vc, vd, ve, vf]
    have hm : StrictMono g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g, va, vb, vc, vd, ve, vf, Fin.lt_def] at hij ⊢ <;> omega
    have hbd' : (p vb).val < (p vd).val := by simpa only [← Word.ofPerm_apply] using hbd
    have hdf' : (p vd).val < (p vf).val := by simpa only [← Word.ofPerm_apply] using hdf
    have hfa' : (p vf).val < (p va).val := by simpa only [← Word.ofPerm_apply] using hfa
    have hac' : (p va).val < (p vc).val := by simpa only [← Word.ofPerm_apply] using hac
    have hce' : (p vc).val < (p ve).val := by simpa only [← Word.ofPerm_apply] using hce
    refine ⟨OrderEmbedding.ofStrictMono g hm, fun i j => ?_⟩
    clear hbd hdf hfa hac hce
    fin_cases i <;> fin_cases j <;>
      simp [g, Fin.lt_def, OrderEmbedding.ofStrictMono, -Fin.val_fin_lt] <;> omega

private theorem prefix_iff {n w : ℕ} (p : Equiv.Perm (Fin n)) :
    Prefix (Word.ofPerm p) w ↔
      w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j := by
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨hw, fun i j hij hj => by simpa only [Fin.lt_def, Word.ofPerm_apply] using hp _ _ hij hj⟩
  · rintro ⟨hw, hp⟩
    refine ⟨hw, fun i j hij hj => ?_⟩
    simpa only [Fin.lt_def, ← Word.ofPerm_apply] using
      hp ⟨i, by omega⟩ ⟨j, by omega⟩ hij hj

private abbrev H (n w : ℕ) := {p : Word n // Good p ∧ Prefix p w}

private def LowInc {n : ℕ} (p : Word n) (k : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < n → p i < k → p j < k → p i < p j

private abbrev Core (l m w : ℕ) :=
  {p : Word (l + 1 + m) // Good p ∧ p (l + m) = l ∧ LowInc p l ∧ Prefix p w}

private abbrev U (l m w : ℕ) :=
  {p : Word (l + 1 + m) //
    Good p ∧ p (l + m) = l ∧ LowInc p l ∧ (0 < l → p 0 ≠ 0) ∧ Prefix p w}

private abbrev Exact (k l : ℕ) :=
  {p : Word k // Good p ∧ Prefix p l ∧ ¬ Prefix p (l + 1)}

private theorem card_H (n w : ℕ) :
    Nat.card (H n w) = Nat.card {p : Equiv.Perm (Fin n) //
      AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
      w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j} := by
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Word.equiv n)
  intro p
  exact ((avoids4_iff p).and ((avoids6_iff p).and (prefix_iff p).symm)).trans and_assoc.symm

private theorem card_U (l m w : ℕ) :
    Nat.card (U l m w) = Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
      AvoidsPattern p ![2, 1, 4, 3] ∧ AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
      (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
      (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
      (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
      w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} := by
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Word.equiv _)
  intro p
  symm
  change (Good (Word.ofPerm p) ∧ Word.ofPerm p (l + m) = l ∧
    LowInc (Word.ofPerm p) l ∧ (0 < l → Word.ofPerm p 0 ≠ 0) ∧
    Prefix (Word.ofPerm p) w) ↔ _
  rw [Good, and_assoc, ← avoids4_iff, ← avoids6_iff, prefix_iff]
  apply Iff.and Iff.rfl
  apply Iff.and Iff.rfl
  refine Iff.and ?_ (Iff.and ?_ (Iff.and ?_ Iff.rfl))
  · constructor
    · intro h i hi
      rw [← Word.ofPerm_apply, hi]
      exact h
    · intro h
      simpa only [← Word.ofPerm_apply] using h ⟨l + m, by omega⟩ rfl
  · constructor
    · intro h i j hij hi hj
      simpa only [Fin.lt_def, Word.ofPerm_apply] using h i.val j.val hij j.isLt
        (by simpa only [Word.ofPerm_apply]) (by simpa only [Word.ofPerm_apply])
    · intro h i j hij hj hi hj'
      let a : Fin (l + 1 + m) := ⟨i, by omega⟩
      let b : Fin (l + 1 + m) := ⟨j, hj⟩
      simpa only [Fin.lt_def, ← Word.ofPerm_apply] using
        h a b hij (by simpa only [← Word.ofPerm_apply]) (by simpa only [← Word.ofPerm_apply])
  · constructor
    · intro h hl i hi
      rw [← Word.ofPerm_apply, hi]
      exact h hl
    · intro h hl
      simpa only [← Word.ofPerm_apply] using h hl ⟨0, by omega⟩ rfl

private theorem good_of_subword {a b : ℕ} {p : Word a} {q : Word b} (hq : Good q)
    (f : ℕ → ℕ) (hf : ∀ i j, i < j → j < a → f i < f j) (hb : ∀ i, i < a → f i < b)
    (hv : ∀ i j, i < a → j < a → (p i < p j ↔ q (f i) < q (f j))) : Good p := by
  constructor
  · rintro ⟨i, j, k, t, hij, hjk, hkt, ht, hji, hit, htk⟩
    exact hq.1 ⟨f i, f j, f k, f t, hf i j hij (by omega), hf j k hjk (by omega), hf k t hkt (by omega), hb t ht,
      (hv j i (by omega) (by omega)).mp hji, (hv i t (by omega) ht).mp hit,
      (hv t k ht (by omega)).mp htk⟩
  · rintro ⟨i, j, k, t, u, v, hij, hjk, hkt, htu, huv, hv', hjt, htv, hvi, hik, hku⟩
    exact hq.2 ⟨f i, f j, f k, f t, f u, f v, hf i j hij (by omega), hf j k hjk (by omega), hf k t hkt (by omega), hf t u htu (by omega), hf u v huv (hv'),
      hb v hv', (hv j t (by omega) (by omega)).mp hjt, (hv t v (by omega) hv').mp htv,
      (hv v i hv' (by omega)).mp hvi, (hv i k (by omega) (by omega)).mp hik,
      (hv k u (by omega) (by omega)).mp hku⟩

private def Word.ofFun {n : ℕ} (f : ℕ → ℕ)
    (hb : ∀ i, i < n → f i < n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j) : Word n where
  val i := if i < n then f i else 0
  bound i h := by simpa only [if_pos h] using hb i h
  inj := by
    intro i j h₁ h₂ h
    exact hi i j h₁ h₂ (by simpa only [if_pos h₁, if_pos h₂] using h)
  outside i h := if_neg (by omega)

private theorem Word.ofFun_apply {n : ℕ} {f : ℕ → ℕ} {hb hi} {i : ℕ} (h : i < n) :
    Word.ofFun (n := n) f hb hi i = f i := if_pos h

private def lowSet {n : ℕ} (p : Word n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i.val < k

@[simp] private theorem mem_lowSet {n k : ℕ} {p : Word n} {i : Fin n} :
    i ∈ lowSet p k ↔ p i.val < k := by simp [lowSet]

private noncomputable def lowSetEquiv {n k : ℕ} (p : Word n) (hk : k ≤ n) :
    {i : Fin n // i ∈ lowSet p k} ≃ Fin k where
  toFun i := ⟨p i.val.val, mem_lowSet.mp i.property⟩
  invFun v := ⟨p.toPerm.symm ⟨v.val, by omega⟩, mem_lowSet.mpr (by
    rw [← Word.toPerm_apply, Equiv.apply_symm_apply]
    exact v.isLt)⟩
  left_inv i := by
    apply Subtype.ext
    apply p.toPerm.injective
    simp only [Equiv.apply_symm_apply]
    rfl
  right_inv v := by
    apply Fin.ext
    change p (p.toPerm.symm ⟨v.val, by omega⟩).val = v.val
    rw [← Word.toPerm_apply, Equiv.apply_symm_apply]

private theorem lowSet_card {n k : ℕ} (p : Word n) (hk : k ≤ n) :
    (lowSet p k).card = k := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (lowSetEquiv p hk)).trans (Fintype.card_fin k)

private noncomputable def lowEmb {n k : ℕ} (p : Word n) (hk : k ≤ n) :
    Fin k ↪o Fin n := (lowSet p k).orderEmbOfFin (lowSet_card p hk)

private noncomputable def lowPos {n k : ℕ} (p : Word n) (hk : k ≤ n) (s : ℕ) : ℕ :=
  if hs : s < k then (lowEmb p hk ⟨s, hs⟩).val else 0

private theorem lowPos_apply {n k : ℕ} {p : Word n} {hk : k ≤ n} {s : ℕ} (hs : s < k) :
    lowPos p hk s = (lowEmb p hk ⟨s, hs⟩).val := dif_pos hs

private theorem lowPos_bound {n k : ℕ} {p : Word n} {hk : k ≤ n} {s : ℕ} (hs : s < k) :
    lowPos p hk s < n := by rw [lowPos_apply hs]; exact Fin.isLt _

private theorem lowPos_low {n k : ℕ} {p : Word n} {hk : k ≤ n} {s : ℕ} (hs : s < k) :
    p (lowPos p hk s) < k := by
  rw [lowPos_apply hs]
  exact mem_lowSet.mp (Finset.orderEmbOfFin_mem _ _ _)

private theorem lowPos_lt_iff {n k : ℕ} {p : Word n} {hk : k ≤ n} {s t : ℕ}
    (hs : s < k) (ht : t < k) : lowPos p hk s < lowPos p hk t ↔ s < t := by
  rw [lowPos_apply hs, lowPos_apply ht]
  exact (lowEmb p hk).lt_iff_lt

private theorem lowPos_surj {n k : ℕ} {p : Word n} (hk : k ≤ n)
    {i : ℕ} (hi : i < n) (hv : p i < k) : ∃ s, s < k ∧ lowPos p hk s = i := by
  have hm : (⟨i, hi⟩ : Fin n) ∈ lowSet p k := mem_lowSet.mpr hv
  obtain ⟨s, hs⟩ := ((lowSet p k).orderIsoOfFin (lowSet_card p hk)).surjective ⟨⟨i, hi⟩, hm⟩
  exact ⟨s.val, s.isLt, (lowPos_apply s.isLt).trans (congrArg (fun x => x.val.val) hs)⟩

private noncomputable def low {n k : ℕ} (p : Word n) (hk : k ≤ n) : Word k :=
  Word.ofFun (fun s => p (lowPos p hk s)) (fun _ hs => lowPos_low hs)
    (by
      intro i j hi hj he
      have hh := p.inj (lowPos_bound hi) (lowPos_bound hj) he
      rcases lt_trichotomy i j with ht | rfl | ht
      · exact absurd hh (ne_of_lt ((lowPos_lt_iff hi hj).mpr ht))
      · rfl
      · exact absurd hh.symm (ne_of_lt ((lowPos_lt_iff hj hi).mpr ht)))

private theorem low_apply {n k : ℕ} {p : Word n} {hk : k ≤ n} {s : ℕ} (hs : s < k) :
    low p hk s = p (lowPos p hk s) := Word.ofFun_apply hs

private theorem good_low {n k : ℕ} {p : Word n} (hk : k ≤ n) (hp : Good p) :
    Good (low p hk) :=
  good_of_subword hp (lowPos p hk) (fun _ _ hij hj => (lowPos_lt_iff (by omega) hj).mpr hij)
    (fun _ => lowPos_bound) (fun _ _ hi hj => by rw [low_apply hi, low_apply hj])

private theorem lowPos_lt_last {n k : ℕ} {p : Word (n + 1)} {hk : k ≤ n + 1}
    (hp : p n = k) {s : ℕ} (hs : s < k) : lowPos p hk s < n := by
  have h₁ : lowPos p hk s < n + 1 := lowPos_bound hs
  have h₂ : p (lowPos p hk s) < k := lowPos_low hs
  by_contra! h
  have : lowPos p hk s = n := by omega
  rw [this, hp] at h₂
  omega

/-- If all entries from a given low position up to the last position are low,
the remaining low positions are consecutive. -/
private theorem lowPos_tail {k m : ℕ} {p : Word (k + m + 1)} {hk : k ≤ k + m + 1}
    (hp : p (k + m) = k) {s : ℕ} (hs : s < k)
    (htail : ∀ i, lowPos p hk s ≤ i → i < k + m → p i < k) :
    lowPos p hk s = m + s := by
  generalize he : k - s = t
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    by_cases hlast : s + 1 = k
    · have hpos := lowPos_lt_last (hk := hk) hp hs
      have hi : lowPos p hk s ≤ k + m - 1 := by omega
      obtain ⟨j, hj, hjpos⟩ := lowPos_surj (p := p) hk (i := k + m - 1) (by omega)
        (htail _ hi (by omega))
      by_contra! hne
      have hlt : lowPos p hk s < lowPos p hk j := by omega
      have := (lowPos_lt_iff (p := p) (hk := hk) hs hj).mp hlt
      omega
    · have hs' : s + 1 < k := by omega
      have hnext := (lowPos_lt_iff (p := p) (hk := hk) hs hs').mpr (by omega)
      have hnextlt := lowPos_lt_last (hk := hk) hp hs'
      have hn := ih hs' (fun i hi hit => htail i (by omega) hit) (by omega)
      obtain ⟨j, hj, hjpos⟩ := lowPos_surj (p := p) hk (i := lowPos p hk s + 1) (by omega)
        (htail _ (by omega) (by omega))
      have hsj : s < j := (lowPos_lt_iff (p := p) (hk := hk) hs hj).mp (by omega)
      have hstep : lowPos p hk j = lowPos p hk (s + 1) := by
        rcases lt_or_ge (s + 1) j with h | h
        · have := (lowPos_lt_iff (p := p) (hk := hk) hs' hj).mpr h
          omega
        · have : j = s + 1 := by omega
          rw [this]
      omega

/-- A low inversion followed by a high entry and the pivot is a 2143. -/
private theorem tail_low_positions {k l m : ℕ} {p : Word (k + m + 1)}
    {hk : k ≤ k + m + 1} (h₄ : ¬ Bad4 p) (hp : p (k + m) = k)
    (hl : Prefix (low p hk) l) (hl' : ¬ Prefix (low p hk) (l + 1)) :
    ∀ s, l ≤ s → s < k → lowPos p hk s = m + s := by
  have hlk := hl.1
  by_cases h : l < k
  · have hinv : ∃ a, a < l ∧ p (lowPos p hk l) < p (lowPos p hk a) := by
      by_contra! hno
      apply hl'
      refine ⟨by omega, fun a b hab hb => ?_⟩
      rcases lt_or_ge b l with hb' | hb'
      · exact hl.2 a b hab hb'
      · have hb'' : b = l := by omega
        subst b
        rw [low_apply (by omega), low_apply h]
        have hne : p (lowPos p hk a) ≠ p (lowPos p hk l) := by
          intro heq
          have hh := p.inj (lowPos_bound (by omega : a < k)) (lowPos_bound h) heq
          exact (ne_of_lt ((lowPos_lt_iff (by omega : a < k) h).mpr hab)) hh
        have := hno a hab
        omega
    obtain ⟨a, ha, hainv⟩ := hinv
    have htail : ∀ i, lowPos p hk l ≤ i → i < k + m → p i < k := by
      intro i hi hin
      by_contra! hhigh
      have hlval : p (lowPos p hk l) < k := lowPos_low h
      have hval : p (lowPos p hk a) < k := lowPos_low (by omega : a < k)
      have hap : lowPos p hk a < lowPos p hk l := (lowPos_lt_iff (by omega) h).mpr ha
      have hne : p i ≠ k := fun he => by
        have := p.inj (by omega : i < k + m + 1) (by omega : k + m < k + m + 1) (he.trans hp.symm)
        omega
      have hix : lowPos p hk l ≠ i := fun he => by rw [he] at hlval; omega
      apply h₄
      exact ⟨_, _, i, k + m, hap, by omega, hin, by omega, hainv,
        by rw [hp]; omega, by rw [hp]; omega⟩
    intro s hs hs'
    apply lowPos_tail hp hs'
    intro i hsi hi
    apply htail i _ hi
    rcases lt_or_eq_of_le hs with hs | rfl
    · have := (lowPos_lt_iff (p := p) (hk := hk) h hs').mpr hs
      omega
    · exact hsi
  · intro _ _ _
    omega


private noncomputable def Word.pos {n : ℕ} (p : Word n) (v : ℕ) : ℕ :=
  if hv : v < n then (p.toPerm.symm ⟨v, hv⟩).val else 0

private theorem Word.pos_bound {n : ℕ} (p : Word n) {v : ℕ} (hv : v < n) :
    p.pos v < n := by
  rw [Word.pos, dif_pos hv]
  exact Fin.isLt _

private theorem Word.apply_pos {n : ℕ} (p : Word n) {v : ℕ} (hv : v < n) :
    p (p.pos v) = v := by
  rw [Word.pos, dif_pos hv, ← Word.toPerm_apply, Equiv.apply_symm_apply]

private theorem Word.pos_apply {n : ℕ} (p : Word n) {i : ℕ} (hi : i < n) :
    p.pos (p i) = i := p.inj (p.pos_bound (p.bound i hi)) hi (p.apply_pos (p.bound i hi))

private def liftValue {k : ℕ} (q : Word k) (l v : ℕ) : ℕ :=
  if v < l then q v else v + (k - l)

private theorem liftValue_lt {k l v : ℕ} {q : Word k} (hl : l ≤ k) :
    liftValue q l v < k ↔ v < l := by
  by_cases hv : v < l
  · simp [liftValue, hv, q.bound _ (by omega : v < k)]
  · rw [liftValue, if_neg hv]
    omega

private theorem liftValue_order {k l a b : ℕ} {q : Word k} (hl : Prefix q l) :
    liftValue q l a < liftValue q l b ↔ a < b := by
  have h := hl.1
  by_cases ha : a < l <;> by_cases hb : b < l
  · simp only [liftValue, if_pos ha, if_pos hb]
    constructor
    · intro he
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hlt
      · omega
      · have := hl.2 b a hgt ha
        omega
    · exact fun hab => hl.2 a b hab hb
  · have := q.bound a (by omega : a < k)
    simp only [liftValue, if_pos ha, if_neg hb]
    omega
  · have := q.bound b (by omega : b < k)
    simp only [liftValue, if_neg ha, if_pos hb]
    omega
  · simp only [liftValue, if_neg ha, if_neg hb]
    omega

private theorem liftValue_inj {k l a b : ℕ} {q : Word k} (hl : Prefix q l)
    (h : liftValue q l a = liftValue q l b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (ne_of_lt ((liftValue_order hl).mpr hab) h).elim
  · exact hab
  · exact (ne_of_lt ((liftValue_order hl).mpr hab) h.symm).elim

private def corePos (k l m i : ℕ) : ℕ := if i < l + m then i else k + m

private theorem corePos_bound {k l m i : ℕ} (hl : l ≤ k) (_hi : i < l + 1 + m) :
    corePos k l m i < k + m + 1 := by unfold corePos; split <;> omega

private theorem corePos_mono {k l m i j : ℕ} (hl : l ≤ k) (hij : i < j)
    (hj : j < l + 1 + m) : corePos k l m i < corePos k l m j := by
  have hi : i < l + m := by omega
  unfold corePos
  rw [if_pos hi]
  split <;> omega

/-- Inflation replaces the retained low ranks by the initial low values and
then restores the remaining low values immediately before the pivot. -/
private def Glued {k l m : ℕ} (p : Word (k + m + 1)) (q : Word k)
    (r : Word (l + 1 + m)) : Prop :=
  (∀ i, i < l + m → p i = liftValue q l (r i)) ∧
  (∀ i, l + m ≤ i → i < k + m → p i = q (i - m)) ∧ p (k + m) = k

private noncomputable def glue {k l m : ℕ} {q : Word k}
    (hl : Prefix q l) {r : Word (l + 1 + m)} (hr : r (l + m) = l) : Word (k + m + 1) :=
  Word.ofFun
    (fun i => if i < l + m then liftValue q l (r i) else if i < k + m then q (i - m) else k)
    (by
      intro i hi
      split
      · rename_i h
        have hrv := r.bound i (by omega : i < l + 1 + m)
        have hlk := hl.1
        unfold liftValue
        split
        · exact Nat.lt_of_lt_of_le (q.bound _ (by omega)) (by omega)
        · omega
      · split
        · exact Nat.lt_of_lt_of_le (q.bound _ (by omega)) (by omega)
        · omega)
    (by
      intro i j hi hj he
      have hlk := hl.1
      -- The two blocks are disjoint, and neither contains the pivot.
      have pivot (t : ℕ) (ht : t < l + m) : liftValue q l (r t) ≠ k := by
        intro heq
        have hv : ¬ r t < l := by
          intro h
          have := (liftValue_lt (q := q) hlk).mpr h
          omega
        have hrt : r t = l := by simp only [liftValue, if_neg hv] at heq; omega
        have := r.inj (by omega : t < l + 1 + m) (by omega : l + m < l + 1 + m)
          (hrt.trans hr.symm)
        omega
      have cross (a b : ℕ) (ha : a < l + m) (hb : l + m ≤ b) (hb' : b < k + m) :
          liftValue q l (r a) ≠ q (b - m) := by
        intro heq
        have hqv := q.bound (b - m) (by omega)
        have hrl : r a < l := (liftValue_lt hlk).mp (by rwa [heq])
        rw [liftValue, if_pos hrl] at heq
        have := q.inj (by omega : r a < k) (by omega : b - m < k) heq
        omega
      by_cases hic : i < l + m <;> by_cases hjc : j < l + m
      · simp only [if_pos hic, if_pos hjc] at he
        exact r.inj (by omega) (by omega) (liftValue_inj hl he)
      · simp only [if_pos hic, if_neg hjc] at he
        split at he
        · exact (cross i j hic (by omega) (by assumption) he).elim
        · exact (pivot i hic he).elim
      · simp only [if_neg hic, if_pos hjc] at he
        split at he
        · exact (cross j i hjc (by omega) (by assumption) he.symm).elim
        · exact (pivot j hjc he.symm).elim
      · simp only [if_neg hic, if_neg hjc] at he
        by_cases hit : i < k + m <;> by_cases hjt : j < k + m
        · simp only [if_pos hit, if_pos hjt] at he
          have := q.inj (by omega : i - m < k) (by omega : j - m < k) he
          omega
        · have hb := q.bound (i - m) (by omega)
          simp only [if_pos hit, if_neg hjt] at he
          omega
        · have hb := q.bound (j - m) (by omega)
          simp only [if_neg hit, if_pos hjt] at he
          omega
        · omega)

private theorem glue_glued {k l m : ℕ} {q : Word k}
    (hl : Prefix q l) {r : Word (l + 1 + m)} (hr : r (l + m) = l) :
    Glued (glue hl hr) q r := by
  have hlk := hl.1
  refine ⟨fun i hi => ?_, fun i hi hi' => ?_, ?_⟩
  · rw [glue, Word.ofFun_apply (by omega), if_pos hi]
  · rw [glue, Word.ofFun_apply (by omega), if_neg (by omega), if_pos hi']
  · rw [glue, Word.ofFun_apply (by omega), if_neg (by omega), if_neg (by omega)]

private theorem Glued.values {k l m : ℕ} {p : Word (k + m + 1)} {q : Word k}
    {r : Word (l + 1 + m)} (hg : Glued p q r) (hl : l ≤ k) (hr : r (l + m) = l)
    {i : ℕ} (hi : i < l + 1 + m) : p (corePos k l m i) = liftValue q l (r i) := by
  by_cases hic : i < l + m
  · simpa only [corePos, if_pos hic] using hg.1 i hic
  · have he : i = l + m := by omega
    subst i
    rw [corePos, if_neg (by omega), hg.2.2, hr, liftValue, if_neg (by omega)]
    omega

private theorem good_core {k l m : ℕ} {p : Word (k + m + 1)} {q : Word k}
    {r : Word (l + 1 + m)} (hg : Glued p q r) (hl : Prefix q l) (hr : r (l + m) = l)
    (hp : Good p) : Good r :=
  good_of_subword hp (corePos k l m) (fun _ _ => corePos_mono hl.1)
    (fun _ => corePos_bound hl.1)
    (fun _ _ hi hj => by rw [hg.values hl.1 hr hi, hg.values hl.1 hr hj, liftValue_order hl])

private theorem prefix_glued {k l m w : ℕ} {p : Word (k + m + 1)} {q : Word k}
    {r : Word (l + 1 + m)} (hg : Glued p q r) (hl : Prefix q l) (hr : r (l + m) = l)
    (hm : 0 < m) : Prefix p w ↔ Prefix r w := by
  have hlk := hl.1
  by_cases hw : w ≤ l + m
  · have hinc (i j : ℕ) (hij : i < j) (hj : j < w) : p i < p j ↔ r i < r j := by
      rw [hg.1 i (by omega), hg.1 j (by omega), liftValue_order hl]
    exact ⟨fun hp => ⟨by omega, fun i j hij hj => (hinc i j hij hj).mp (hp.2 i j hij hj)⟩,
      fun hp => ⟨by omega, fun i j hij hj => (hinc i j hij hj).mpr (hp.2 i j hij hj)⟩⟩
  · obtain ⟨i, hi, hiv⟩ := r.surj (l + 1) (by omega)
    have hne : i ≠ l + m := by
      intro he
      rw [he, hr] at hiv
      omega
    have hic : i < l + m := by omega
    have hpi : p i = k + 1 := by
      rw [hg.1 i hic, hiv, liftValue, if_neg (by omega)]
      omega
    have hpc : p (l + m) ≤ k := by
      rcases lt_or_eq_of_le hlk with h | h
      · rw [hg.2.1 (l + m) le_rfl (by omega)]
        have := q.bound (l + m - m) (by omega)
        omega
      · rw [h, hg.2.2]
    exact ⟨fun hp => by have := hp.2 i (l + m) hic (by omega); omega,
      fun hp => by have := hp.2 i (l + m) hic (by omega); omega⟩

private theorem low_glued {k l m : ℕ} {p : Word (k + m + 1)} {q : Word k}
    {r : Word (l + 1 + m)} (hg : Glued p q r) (hl : l ≤ k) (hr : r (l + m) = l)
    (hinc : LowInc r l) (hk : k ≤ k + m + 1) : low p hk = q := by
  have hc (s : ℕ) (hs : s < l) : r.pos s < l + m := by
    have hb := r.pos_bound (by omega : s < l + 1 + m)
    have hv := r.apply_pos (by omega : s < l + 1 + m)
    have hne : r.pos s ≠ l + m := fun he => by rw [he, hr] at hv; omega
    omega
  let f : Fin k → Fin (k + m + 1) := fun s =>
    if hs : s.val < l then ⟨r.pos s.val, by have := hc s.val hs; omega⟩
    else ⟨m + s.val, by omega⟩
  have hfvalue (s : Fin k) : p (f s).val = q s.val := by
    by_cases hs : s.val < l
    · simp only [f, dif_pos hs]
      rw [hg.1 _ (hc _ hs), r.apply_pos (by omega), liftValue, if_pos hs]
    · simp only [f, dif_neg hs]
      rw [hg.2.1 _ (by omega) (by omega), Nat.add_sub_cancel_left]
  have hmono : StrictMono f := by
    intro s t hst
    have hst' : s.val < t.val := hst
    by_cases hs : s.val < l <;> by_cases ht : t.val < l
    · simp only [f, dif_pos hs, dif_pos ht, Fin.lt_def]
      have hvs := r.apply_pos (by omega : s.val < l + 1 + m)
      have hvt := r.apply_pos (by omega : t.val < l + 1 + m)
      rcases lt_trichotomy (r.pos s.val) (r.pos t.val) with h | h | h
      · exact h
      · rw [h] at hvs
        omega
      · have := hinc _ _ h (by have := hc _ hs; omega) (by rwa [hvt]) (by rwa [hvs])
        omega
    · simp only [f, dif_pos hs, dif_neg ht, Fin.lt_def]
      have := hc s.val hs
      omega
    · omega
    · simp only [f, dif_neg hs, dif_neg ht, Fin.lt_def]
      omega
  have he : f = lowEmb p hk :=
    Finset.orderEmbOfFin_unique _ (fun s => mem_lowSet.mpr (by rw [hfvalue]; exact q.bound _ s.isLt)) hmono
  apply Word.ext
  intro s hs
  rw [low_apply hs, lowPos_apply hs, ← he]
  exact hfvalue ⟨s, hs⟩

private theorem low_pos_rank {n k : ℕ} {p : Word n} (hk : k ≤ n)
    {i : ℕ} (hi : i < n) (hv : p i < k) :
    lowPos p hk ((low p hk).pos (p i)) = i := by
  obtain ⟨s, hs, he⟩ := lowPos_surj hk hi hv
  have he' : low p hk s = p i := by rw [low_apply hs, he]
  rw [← he', (low p hk).pos_apply hs, he]

private theorem no_low_bad4 {n k : ℕ} {p : Word n} (hk : k ≤ n) (hq : ¬ Bad4 (low p hk))
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n)
    (hba : p b < p a) (had : p a < p d) (hdc : p d < p c) (hcl : p c < k) : False := by
  obtain ⟨a', ha', ha⟩ := lowPos_surj (p := p) hk (i := a) (by omega) (by omega)
  obtain ⟨b', hb', hb⟩ := lowPos_surj (p := p) hk (i := b) (by omega) (by omega)
  obtain ⟨c', hc', hc⟩ := lowPos_surj (p := p) hk (i := c) (by omega) hcl
  obtain ⟨d', hd', he⟩ := lowPos_surj hk hd (by omega : p d < k)
  apply hq
  refine ⟨a', b', c', d', (lowPos_lt_iff ha' hb').mp (by rwa [ha, hb]),
    (lowPos_lt_iff hb' hc').mp (by rwa [hb, hc]), (lowPos_lt_iff hc' hd').mp (by rwa [hc, he]),
    hd', ?_, ?_, ?_⟩
  · rwa [low_apply hb', low_apply ha', hb, ha]
  · rwa [low_apply ha', low_apply hd', ha, he]
  · rwa [low_apply hd', low_apply hc', he, hc]

private theorem no_low_bad6 {n k : ℕ} {p : Word n} (hk : k ≤ n) (hq : ¬ Bad6 (low p hk))
    {a b c d e f : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hef : e < f) (hf : f < n) (hbd : p b < p d) (hdf : p d < p f)
    (hfa : p f < p a) (hac : p a < p c) (hce : p c < p e) (hel : p e < k) : False := by
  obtain ⟨a', ha', ha⟩ := lowPos_surj (p := p) hk (i := a) (by omega) (by omega)
  obtain ⟨b', hb', hb⟩ := lowPos_surj (p := p) hk (i := b) (by omega) (by omega)
  obtain ⟨c', hc', hc⟩ := lowPos_surj (p := p) hk (i := c) (by omega) (by omega)
  obtain ⟨d', hd', hd⟩ := lowPos_surj (p := p) hk (i := d) (by omega) (by omega)
  obtain ⟨e', he', he⟩ := lowPos_surj (p := p) hk (i := e) (by omega) hel
  obtain ⟨f', hf', hfv⟩ := lowPos_surj hk hf (by omega : p f < k)
  apply hq
  refine ⟨a', b', c', d', e', f', (lowPos_lt_iff ha' hb').mp (by rwa [ha, hb]),
    (lowPos_lt_iff hb' hc').mp (by rwa [hb, hc]), (lowPos_lt_iff hc' hd').mp (by rwa [hc, hd]),
    (lowPos_lt_iff hd' he').mp (by rwa [hd, he]), (lowPos_lt_iff he' hf').mp (by rwa [he, hfv]),
    hf', ?_, ?_, ?_, ?_, ?_⟩
  · rwa [low_apply hb', low_apply hd', hb, hd]
  · rwa [low_apply hd', low_apply hf', hd, hfv]
  · rwa [low_apply hf', low_apply ha', hfv, ha]
  · rwa [low_apply ha', low_apply hc', ha, hc]
  · rwa [low_apply hc', low_apply he', hc, he]

private theorem good_glued {k l m : ℕ} {p : Word (k + m + 1)} {q : Word k}
    {r : Word (l + 1 + m)} (hg : Glued p q r) (hl : Prefix q l) (hr : r (l + m) = l)
    (hinc : LowInc r l) (hq : Good q) (hgr : Good r) : Good p := by
  have hlk := hl.1
  have hk : k ≤ k + m + 1 := by omega
  have hlow : Good (low p hk) := by rwa [low_glued hg hlk hr hinc hk]
  have htail (i : ℕ) (hi : l + m ≤ i) (hi' : i < k + m) : p i < k := by
    rw [hg.2.1 i hi hi']
    exact q.bound _ (by omega)
  have hc_lt (i j : ℕ) (hi : i < l + m) (hj : j < l + m) : p i < p j ↔ r i < r j := by
    rw [hg.1 i hi, hg.1 j hj, liftValue_order hl]
  have hc_low (i : ℕ) (hi : i < l + m) : p i < k ↔ r i < l := by
    rw [hg.1 i hi, liftValue_lt hlk]
  have hc_high (i : ℕ) (hi : i < l + m) : k < p i ↔ l < r i := by
    have h : liftValue q l l = k := by rw [liftValue, if_neg (by omega)]; omega
    rw [hg.1 i hi]
    conv_lhs => lhs; rw [← h]
    exact liftValue_order hl
  have hprefixLow (i j : ℕ) (hij : i < j) (hj : j < l + m)
      (hi' : p i < k) (hj' : p j < k) : p i < p j :=
    (hc_lt i j (by omega) hj).mpr (hinc i j hij (by omega)
      ((hc_low i (by omega)).mp hi') ((hc_low j hj).mp hj'))
  have hne (i : ℕ) (hi : i < k + m) : p i ≠ k := fun he => by
    have := p.inj (by omega : i < k + m + 1) (by omega : k + m < k + m + 1) (he.trans hg.2.2.symm)
    omega
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, hba, had, hdc⟩
    by_cases hdc' : d < l + m
    · exact hgr.1 ⟨a, b, c, d, hab, hbc, hcd, by omega,
        (hc_lt b a (by omega) (by omega)).mp hba,
        (hc_lt a d (by omega) hdc').mp had,
        (hc_lt d c hdc' (by omega)).mp hdc⟩
    by_cases hlast : d = k + m
    · subst d
      have hck : k < p c := by rwa [hg.2.2] at hdc
      have hak : p a < k := by rwa [hg.2.2] at had
      have hcc : c < l + m := by
        by_contra! h
        have := htail c h hcd
        omega
      exact hgr.1 ⟨a, b, c, l + m, hab, hbc, hcc, by omega,
        (hc_lt b a (by omega) (by omega)).mp hba,
        by rw [hr]; exact (hc_low a (by omega)).mp hak,
        by rw [hr]; exact (hc_high c hcc).mp hck⟩
    · -- If the occurrence uses the tail, a high third entry would force
      -- its first two entries into the increasing low part of the core.
      have hdl : p d < k := htail d (by omega) (by omega)
      by_cases hcl : p c < k
      · exact no_low_bad4 hk hlow.1 hab hbc hcd hd hba had hdc hcl
      · have hcc : c < l + m := by
          by_contra! h
          exact hcl (htail c h (by omega))
        have := hprefixLow a b hab (by omega) (by omega) (by omega)
        omega
  · rintro ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf, hbd, hdf, hfa, hac, hce⟩
    by_cases hfc : f < l + m
    · exact hgr.2 ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, by omega,
        (hc_lt b d (by omega) (by omega)).mp hbd, (hc_lt d f (by omega) hfc).mp hdf,
        (hc_lt f a hfc (by omega)).mp hfa, (hc_lt a c (by omega) (by omega)).mp hac,
        (hc_lt c e (by omega) (by omega)).mp hce⟩
    by_cases hec : e < l + m
    · -- The first entry must be high, so the pivot can serve as the
      -- final entry of the occurrence.
      have hdf' : p d < k := by
        by_cases hlast : f = k + m
        · rwa [hlast, hg.2.2] at hdf
        · have := htail f (by omega) (by omega)
          omega
      have hfa' : k < p a := by
        by_contra! h
        have hne' := hne a (by omega)
        have := hprefixLow a b hab (by omega) (by omega) (by omega)
        omega
      exact hgr.2 ⟨a, b, c, d, e, l + m, hab, hbc, hcd, hde, hec, by omega,
        (hc_lt b d (by omega) (by omega)).mp hbd, by rw [hr]; exact (hc_low d (by omega)).mp hdf',
        by rw [hr]; exact (hc_high a (by omega)).mp hfa',
        (hc_lt a c (by omega) (by omega)).mp hac, (hc_lt c e (by omega) hec).mp hce⟩
    · exact no_low_bad6 hk hlow.2 hab hbc hcd hde hef hf hbd hdf hfa hac hce
        (htail e (by omega) (by omega))

private noncomputable def lowerValue {k : ℕ} (q : Word k) (l v : ℕ) : ℕ :=
  if v < k then q.pos v else v - (k - l)

private theorem lowerValue_rank {k l m i : ℕ} {p : Word (k + m + 1)} {hk : k ≤ k + m + 1}
    (hl : l ≤ k) (hp : p (k + m) = k)
    (htail : ∀ s, l ≤ s → s < k → lowPos p hk s = m + s)
    (hi : i < l + 1 + m) (hv : p (corePos k l m i) < k) :
    (low p hk).pos (p (corePos k l m i)) < l := by
  let s := (low p hk).pos (p (corePos k l m i))
  have hs : s < k := (low p hk).pos_bound hv
  have hpos : lowPos p hk s = corePos k l m i := low_pos_rank hk (corePos_bound hl hi) hv
  by_contra! h
  change l ≤ s at h
  rw [htail s h hs, corePos] at hpos
  split at hpos <;> omega

private theorem lift_lower {k l v : ℕ} {q : Word k} (hl : l ≤ k)
    (hr : v < k → q.pos v < l) : liftValue q l (lowerValue q l v) = v := by
  by_cases hv : v < k
  · rw [lowerValue, if_pos hv, liftValue, if_pos (hr hv), q.apply_pos hv]
  · have h : ¬ v - (k - l) < l := by omega
    rw [lowerValue, if_neg hv, liftValue, if_neg h]
    omega

private noncomputable def contract {k l m : ℕ} (p : Word (k + m + 1)) (hk : k ≤ k + m + 1)
    (hl : l ≤ k) (hp : p (k + m) = k)
    (htail : ∀ s, l ≤ s → s < k → lowPos p hk s = m + s) : Word (l + 1 + m) :=
  Word.ofFun (fun i => lowerValue (low p hk) l (p (corePos k l m i)))
    (by
      intro i hi
      have hbound := p.bound _ (corePos_bound hl hi)
      unfold lowerValue
      split
      · have := lowerValue_rank hl hp htail hi (by assumption)
        omega
      · omega)
    (by
      intro i j hi hj he
      have hleft := lift_lower hl (lowerValue_rank hl hp htail hi)
      have hright := lift_lower hl (lowerValue_rank hl hp htail hj)
      rw [he, hright] at hleft
      have h := p.inj (corePos_bound hl hj) (corePos_bound hl hi) hleft
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (ne_of_lt (corePos_mono hl hij hj) h.symm).elim
      · exact hij
      · exact (ne_of_lt (corePos_mono hl hij hi) h).elim)

private theorem contract_apply {k l m i : ℕ} {p : Word (k + m + 1)} {hk : k ≤ k + m + 1}
    {hl : l ≤ k} {hp : p (k + m) = k}
    {htail : ∀ s, l ≤ s → s < k → lowPos p hk s = m + s} (hi : i < l + 1 + m) :
    contract p hk hl hp htail i = lowerValue (low p hk) l (p (corePos k l m i)) :=
  Word.ofFun_apply hi

private theorem contract_last {k l m : ℕ} {p : Word (k + m + 1)} {hk : k ≤ k + m + 1}
    {hl : l ≤ k} {hp : p (k + m) = k}
    {htail : ∀ s, l ≤ s → s < k → lowPos p hk s = m + s} :
    contract p hk hl hp htail (l + m) = l := by
  rw [contract_apply (by omega), corePos, if_neg (by omega), hp, lowerValue, if_neg (by omega)]
  omega

private theorem contract_glued {k l m : ℕ} {p : Word (k + m + 1)} {hk : k ≤ k + m + 1}
    {hl : l ≤ k} {hp : p (k + m) = k}
    (htail : ∀ s, l ≤ s → s < k → lowPos p hk s = m + s) :
    Glued p (low p hk) (contract p hk hl hp htail) := by
  refine ⟨fun i hi => ?_, fun i hi hi' => ?_, hp⟩
  · have hi' : i < l + 1 + m := by omega
    have hv := lift_lower hl (lowerValue_rank hl hp htail hi')
    rw [contract_apply hi']
    simpa only [corePos, if_pos hi] using hv.symm
  · rw [low_apply (by omega), htail (i - m) (by omega) (by omega)]
    congr 1
    omega

private theorem contract_lowInc {k l m : ℕ} {p : Word (k + m + 1)} {hk : k ≤ k + m + 1}
    {hl : l ≤ k} {hp : p (k + m) = k}
    (htail : ∀ s, l ≤ s → s < k → lowPos p hk s = m + s) :
    LowInc (contract p hk hl hp htail) l := by
  intro i j hij hj hi' hj'
  have hi : i < l + 1 + m := by omega
  have hgi := (contract_glued htail (hp := hp) (hl := hl)).values hl contract_last hi
  have hgj := (contract_glued htail (hp := hp) (hl := hl)).values hl contract_last hj
  have hpi : p (corePos k l m i) < k := by rw [hgi, liftValue_lt hl]; exact hi'
  have hpj : p (corePos k l m j) < k := by rw [hgj, liftValue_lt hl]; exact hj'
  rw [contract_apply hi, contract_apply hj, lowerValue, if_pos hpi, lowerValue, if_pos hpj]
  apply (lowPos_lt_iff ((low p hk).pos_bound hpi) ((low p hk).pos_bound hpj)).mp
  rw [low_pos_rank hk (corePos_bound hl hi) hpi, low_pos_rank hk (corePos_bound hl hj) hpj]
  exact corePos_mono hl hij hj

private theorem firstFailure_exists {n : ℕ} (p : Word n) : ∃ l, ¬ Prefix p (l + 1) :=
  ⟨n, fun h => by have := h.1; omega⟩

private noncomputable def initialRun {n : ℕ} (p : Word n) : ℕ := by
  classical
  exact Nat.find (firstFailure_exists p)

private theorem initialRun_spec {n : ℕ} (p : Word n) :
    Prefix p (initialRun p) ∧ ¬ Prefix p (initialRun p + 1) := by
  classical
  unfold initialRun
  refine ⟨?_, Nat.find_spec (firstFailure_exists p)⟩
  generalize he : Nat.find (firstFailure_exists p) = l
  rcases l with _ | l
  · exact ⟨Nat.zero_le _, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  · by_contra h
    have := Nat.find_min' (firstFailure_exists p) h
    omega

private theorem initialRun_unique {n a b : ℕ} {p : Word n}
    (ha : Prefix p a) (ha' : ¬ Prefix p (a + 1))
    (hb : Prefix p b) (hb' : ¬ Prefix p (b + 1)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (ha' (hb.mono (by omega))).elim
  · exact h
  · exact (hb' (ha.mono (by omega))).elim

private abbrev Last (n k w : ℕ) :=
  {p : Word (n + 1) // Good p ∧ Prefix p w ∧ p n = k}

private theorem card_byLast (n w : ℕ) :
    Nat.card (H (n + 1) w) = ∑ k : Fin (n + 1), Nat.card (Last n k.val w) := by
  let f (p : H (n + 1) w) : Fin (n + 1) := ⟨p.val n, p.val.bound _ (by omega)⟩
  let e (k : Fin (n + 1)) : {p : H (n + 1) w // f p = k} ≃ Last n k.val w :=
    { toFun := fun p => ⟨p.val.val, p.val.property.1, p.val.property.2,
        congrArg Fin.val p.property⟩
      invFun := fun p => ⟨⟨p.val, p.property.1, p.property.2.1⟩, Fin.ext p.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_sigma]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e))

private noncomputable def glueLast {k l m w : ℕ} (hm : 0 < m)
    (q : Exact k l) (r : Core l m w) : Last (k + m) k w :=
  let p := glue q.property.2.1 r.property.2.1
  let hg := glue_glued q.property.2.1 r.property.2.1
  ⟨p, good_glued hg q.property.2.1 r.property.2.1 r.property.2.2.1 q.property.1 r.property.1,
    (prefix_glued hg q.property.2.1 r.property.2.1 hm).mpr r.property.2.2.2, hg.2.2⟩

private theorem glueLast_glued {k l m w : ℕ} (hm : 0 < m) (q : Exact k l) (r : Core l m w) :
    Glued (glueLast hm q r).val q.val r.val :=
  glue_glued q.property.2.1 r.property.2.1

private noncomputable def glueFamily {k m w : ℕ} (hm : 0 < m)
    (x : Σ l : Fin (k + 1), Exact k l.val × Core l.val m w) : Last (k + m) k w :=
  glueLast hm x.2.1 x.2.2

private theorem glueFamily_inj {k m w : ℕ} (hm : 0 < m) :
    Function.Injective (glueFamily (k := k) (w := w) hm) := by
  rintro ⟨a, qa, ra⟩ ⟨b, qb, rb⟩ h
  have hp := congrArg Subtype.val h
  change (glueLast hm qa ra).val = (glueLast hm qb rb).val at hp
  have hga := glueLast_glued hm qa ra
  have hgb := glueLast_glued hm qb rb
  have hk : k ≤ k + m + 1 := by omega
  have hqa := low_glued hga qa.property.2.1.1 ra.property.2.1 ra.property.2.2.1 hk
  have hqb := low_glued hgb qb.property.2.1.1 rb.property.2.1 rb.property.2.2.1 hk
  have hq : qa.val = qb.val := hqa.symm.trans ((congrArg (fun p => low p hk) hp).trans hqb)
  have he : a = b := Fin.ext
    (initialRun_unique qa.property.2.1 qa.property.2.2
      (hq ▸ qb.property.2.1) (hq ▸ qb.property.2.2))
  subst b
  have hr : ra.val = rb.val := by
    apply Word.ext
    intro i hi
    apply liftValue_inj qa.property.2.1
    rw [← hga.values qa.property.2.1.1 ra.property.2.1 hi, hp, hq,
      ← hgb.values qb.property.2.1.1 rb.property.2.1 hi]
  exact congrArg (Sigma.mk a) (Prod.ext (Subtype.ext hq) (Subtype.ext hr))

private theorem glueFamily_surj {k m w : ℕ} (hm : 0 < m) :
    Function.Surjective (glueFamily (k := k) (w := w) hm) := by
  intro p
  let hk : k ≤ k + m + 1 := by omega
  let q := low p.val hk
  let l := initialRun q
  have hl : Prefix q l := (initialRun_spec q).1
  have hl' : ¬ Prefix q (l + 1) := (initialRun_spec q).2
  have hlk : l ≤ k := hl.1
  have hp := p.property.2.2
  have htail := tail_low_positions p.property.1.1 hp hl hl'
  let r := contract p.val hk hlk hp htail
  have hr : r (l + m) = l := contract_last
  have hgr : Glued p.val q r := contract_glued htail
  let qe : Exact k l := ⟨q, good_low hk p.property.1, hl, hl'⟩
  let re : Core l m w := ⟨r, good_core hgr hl hr p.property.1, hr,
    contract_lowInc htail, (prefix_glued hgr hl hr hm).mp p.property.2.1⟩
  refine ⟨⟨⟨l, by omega⟩, qe, re⟩, ?_⟩
  apply Subtype.ext
  apply Word.ext
  intro i hi
  change (glueLast hm qe re).val i = p.val i
  have hgl : Glued (glueLast hm qe re).val q r := glueLast_glued hm qe re
  by_cases hic : i < l + m
  · rw [hgl.1 i hic, hgr.1 i hic]
  · by_cases hit : i < k + m
    · rw [hgl.2.1 i (by omega) hit, hgr.2.1 i (by omega) hit]
    · have he : i = k + m := by omega
      rw [he, hgl.2.2, hgr.2.2]

private theorem card_last_glued {k m w : ℕ} (hm : 0 < m) :
    Nat.card (Last (k + m) k w) =
      ∑ l : Fin (k + 1), Nat.card (Exact k l.val) * Nat.card (Core l.val m w) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨glueFamily_inj hm, glueFamily_surj hm⟩)]
  rw [Nat.card_sigma]
  simp only [Nat.card_prod]

private theorem card_exact (k l : ℕ) :
    (Nat.card (Exact k l) : ℤ) = Nat.card (H k l) - Nat.card (H k (l + 1)) := by
  classical
  let e : H k l ≃ H k (l + 1) ⊕ Exact k l :=
    { toFun := fun p => if h : Prefix p.val (l + 1) then Sum.inl ⟨p.val, p.property.1, h⟩
        else Sum.inr ⟨p.val, p.property.1, p.property.2, h⟩
      invFun := fun s => s.elim
        (fun p => ⟨p.val, p.property.1, p.property.2.mono (by omega)⟩)
        (fun p => ⟨p.val, p.property.1, p.property.2.1⟩)
      left_inv := by
        intro p
        dsimp only
        split <;> rfl
      right_inv := by
        intro p
        cases p with
        | inl p => exact dif_pos p.property.2
        | inr p => exact dif_neg p.property.2.2 }
  have he := Nat.card_congr e
  rw [Nat.card_sum] at he
  omega

/-- The first j entries are consecutive minima and the remaining
entries are a shifted copy of the shorter permutation. -/
private def MinPrefix {n s : ℕ} (j : ℕ) (p : Word n) (q : Word s) : Prop :=
  (∀ i, i < j → p i = i) ∧ (∀ i, i < s → p (j + i) = j + q i)

private theorem MinPrefix.shifted {n s j : ℕ} {p : Word n} {q : Word s}
    (h : MinPrefix j p q) (hn : n = j + s) {i : ℕ} (hi : j ≤ i) (hi' : i < n) :
    p i = j + q (i - j) := by
  have he : j + (i - j) = i := by omega
  calc
    p i = p (j + (i - j)) := congrArg p he.symm
    _ = j + q (i - j) := h.2 (i - j) (by omega)

private theorem MinPrefix.large_eq {n s j : ℕ} {p p' : Word n} {q : Word s}
    (h : MinPrefix j p q) (h' : MinPrefix j p' q) (hn : n = j + s) : p = p' := by
  apply Word.ext
  intro i hi
  by_cases hj : i < j
  · rw [h.1 i hj, h'.1 i hj]
  · rw [h.shifted hn (by omega) hi, h'.shifted hn (by omega) hi]

private theorem MinPrefix.small_eq {n s j : ℕ} {p : Word n} {q q' : Word s}
    (h : MinPrefix j p q) (h' : MinPrefix j p q') : q = q' := by
  apply Word.ext
  intro i hi
  have he := (h.2 i hi).symm.trans (h'.2 i hi)
  omega

private def addMin {n s j : ℕ} (hn : n = j + s) (q : Word s) : Word n :=
  Word.ofFun (fun i => if i < j then i else j + q (i - j))
    (by
      intro i hi
      split
      · exact hi
      · have := q.bound (i - j) (by omega)
        omega)
    (by
      intro i t hi ht he
      by_cases hj : i < j <;> by_cases ht' : t < j
      · rwa [if_pos hj, if_pos ht'] at he
      · simp only [if_pos hj, if_neg ht'] at he
        omega
      · simp only [if_neg hj, if_pos ht'] at he
        omega
      · simp only [if_neg hj, if_neg ht'] at he
        have := q.inj (by omega : i - j < s) (by omega : t - j < s) (by omega)
        omega)

private theorem addMin_spec {n s j : ℕ} (hn : n = j + s) (q : Word s) :
    MinPrefix j (addMin hn q) q := by
  constructor
  · intro i hi
    rw [addMin, Word.ofFun_apply (by omega), if_pos hi]
  · intro i hi
    rw [addMin, Word.ofFun_apply (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

private theorem minPrefix_le {n j : ℕ} {p : Word n} (hj : j ≤ n)
    (hp : ∀ i, i < j → p i = i) {a : ℕ} (ha : j ≤ a) (ha' : a < n) : j ≤ p a := by
  by_contra! h
  have he := p.inj ha' (h.trans_le hj) (hp _ h).symm
  omega

private def dropMin {n s j : ℕ} (hn : n = j + s) (p : Word n)
    (hp : ∀ i, i < j → p i = i) : Word s :=
  Word.ofFun (fun t => p (j + t) - j)
    (by
      intro t ht
      have := p.bound (j + t) (by omega)
      omega)
    (by
      intro i t hi ht he
      have h₁ := minPrefix_le (by omega) hp (by omega : j ≤ j + i) (by omega)
      have h₂ := minPrefix_le (by omega) hp (by omega : j ≤ j + t) (by omega)
      have he' : j + i = j + t :=
        p.inj (by omega : j + i < n) (by omega : j + t < n) (by omega)
      omega)

private theorem dropMin_spec {n s j : ℕ} (hn : n = j + s) (p : Word n)
    (hp : ∀ i, i < j → p i = i) : MinPrefix j p (dropMin hn p hp) := by
  refine ⟨hp, fun i hi => ?_⟩
  have := minPrefix_le (by omega) hp (by omega : j ≤ j + i) (by omega)
  rw [dropMin, Word.ofFun_apply hi]
  omega

private theorem MinPrefix.lt_of_lt {n s j : ℕ} {p : Word n} {q : Word s}
    (h : MinPrefix j p q) (hn : n = j + s) {a b : ℕ} (ha : a < j) (hab : a < b)
    (hb : b < n) : p a < p b := by
  rw [h.1 a ha]
  by_cases hb' : b < j
  · rwa [h.1 b hb']
  · rw [h.shifted hn (by omega) hb]
    omega

private theorem MinPrefix.good_iff {n s j : ℕ} {p : Word n} {q : Word s}
    (h : MinPrefix j p q) (hn : n = j + s) : Good p ↔ Good q := by
  constructor
  · intro hp
    apply good_of_subword hp (j + ·) (fun _ _ hlt _ => Nat.add_lt_add_left hlt _)
      (fun _ _ => by omega)
    intro a b ha hb
    rw [h.2 a ha, h.2 b hb, Nat.add_lt_add_iff_left]
  · intro hq
    have hc (a b : ℕ) (ha : j ≤ a) (ha' : a < n) (hb : j ≤ b) (hb' : b < n) :
        p a < p b ↔ q (a - j) < q (b - j) := by
      rw [h.shifted hn ha ha', h.shifted hn hb hb', Nat.add_lt_add_iff_left]
    constructor
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, hba, had, hdc⟩
      have ha : j ≤ a := by
        by_contra! ha
        have := h.lt_of_lt hn ha hab (by omega)
        omega
      exact hq.1 ⟨a - j, b - j, c - j, d - j, by omega, by omega, by omega, by omega,
        (hc b a (by omega) (by omega) ha (by omega)).mp hba,
        (hc a d ha (by omega) (by omega) hd).mp had,
        (hc d c (by omega) hd (by omega) (by omega)).mp hdc⟩
    · rintro ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf, hbd, hdf, hfa, hac, hce⟩
      have ha : j ≤ a := by
        by_contra! ha
        have := h.lt_of_lt hn ha hab (by omega)
        omega
      exact hq.2 ⟨a - j, b - j, c - j, d - j, e - j, f - j, by omega, by omega, by omega,
        by omega, by omega, by omega,
        (hc b d (by omega) (by omega) (by omega) (by omega)).mp hbd,
        (hc d f (by omega) (by omega) (by omega) hf).mp hdf,
        (hc f a (by omega) hf ha (by omega)).mp hfa,
        (hc a c ha (by omega) (by omega) (by omega)).mp hac,
        (hc c e (by omega) (by omega) (by omega) (by omega)).mp hce⟩

private theorem MinPrefix.prefix_iff {n s j w : ℕ} {p : Word n} {q : Word s}
    (h : MinPrefix j p q) (hn : n = j + s) : Prefix p w ↔ Prefix q (w - j) := by
  constructor
  · rintro ⟨hw, hp⟩
    refine ⟨by omega, fun a b hab hb => ?_⟩
    have hl := hp (j + a) (j + b) (by omega) (by omega)
    rw [h.2 a (by omega), h.2 b (by omega)] at hl
    omega
  · rintro ⟨hw, hq⟩
    refine ⟨by omega, fun a b hab hb => ?_⟩
    by_cases ha : a < j
    · exact h.lt_of_lt hn ha hab (by omega)
    · rw [h.shifted hn (by omega) (by omega), h.shifted hn (i := b) (by omega) (by omega),
        Nat.add_lt_add_iff_left]
      exact hq _ _ (by omega) (by omega)

private theorem MinPrefix.low_iff {n s j l : ℕ} {p : Word n} {q : Word s}
    (h : MinPrefix j p q) (hn : n = j + s) (hj : j ≤ l) : LowInc p l ↔ LowInc q (l - j) := by
  constructor
  · intro hp a b hab hb ha' hb'
    have hpa := h.2 a (by omega)
    have hpb := h.2 b hb
    have hl := hp (j + a) (j + b) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro hq a b hab hb ha' hb'
    by_cases ha : a < j
    · exact h.lt_of_lt hn ha hab hb
    · have hpa := h.shifted hn (by omega : j ≤ a) (by omega)
      have hpb := h.shifted hn (by omega : j ≤ b) hb
      have hl := hq (a - j) (b - j) (by omega) (by omega) (by omega) (by omega)
      omega

private def Leading {n : ℕ} (p : Word n) (l j : ℕ) : Prop :=
  (∀ i, i < j → p i = i) ∧ (j < l → p j ≠ j)

private theorem leading_exists {n : ℕ} (p : Word n) (l : ℕ) : ∃ j, l ≤ j ∨ p j ≠ j :=
  ⟨l, Or.inl le_rfl⟩

private noncomputable def leadLength {n : ℕ} (p : Word n) (l : ℕ) : ℕ := by
  classical
  exact Nat.find (leading_exists p l)

private theorem leadLength_spec {n : ℕ} (p : Word n) (l : ℕ) :
    leadLength p l ≤ l ∧ Leading p l (leadLength p l) := by
  classical
  have h := leading_exists p l
  unfold leadLength
  refine ⟨Nat.find_min' h (Or.inl le_rfl), ?_, ?_⟩
  · intro i hi
    by_contra hne
    have := Nat.find_min' h (Or.inr hne)
    omega
  · intro hlt
    exact (Nat.find_spec h).resolve_left (by omega)

private theorem leading_unique {n l a b : ℕ} {p : Word n} (ha : a ≤ l) (hb : b ≤ l)
    (h₁ : Leading p l a) (h₂ : Leading p l b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (h₁.2 (by omega) (h₂.1 a h)).elim
  · exact h
  · exact (h₂.2 (by omega) (h₁.1 b h)).elim

private theorem MinPrefix.core_iff {l m j w : ℕ} {p : Word (l + 1 + m)}
    {q : Word (l - j + 1 + m)} (h : MinPrefix j p q) (hj : j ≤ l) :
    (Good p ∧ p (l + m) = l ∧ LowInc p l ∧ Prefix p w ∧ Leading p l j) ↔
    (Good q ∧ q (l - j + m) = l - j ∧ LowInc q (l - j) ∧
      (0 < l - j → q 0 ≠ 0) ∧ Prefix q (w - j)) := by
  have hn : l + 1 + m = j + (l - j + 1 + m) := by omega
  have hlast : p (l + m) = j + q (l - j + m) := by
    have he : j + (l - j + m) = l + m := by omega
    rw [← he]
    exact h.2 _ (by omega)
  have hfirst : p j = j + q 0 := by
    simpa only [Nat.add_zero] using h.2 0 (by omega)
  have h₁ := h.good_iff hn
  have h₂ := h.prefix_iff (w := w) hn
  have h₃ := h.low_iff hn hj
  constructor
  · rintro ⟨hp, hp', hp'', hw, hlead⟩
    exact ⟨h₁.mp hp, by omega, h₃.mp hp'', fun hlt he => hlead.2 (by omega) (by omega), h₂.mp hw⟩
  · rintro ⟨hq, hq', hq'', hs, hw⟩
    exact ⟨h₁.mpr hq, by omega, h₃.mpr hq'', h₂.mpr hw,
      h.1, fun hlt he => hs (by omega) (by omega)⟩

private noncomputable def leadingEquiv {l m j w : ℕ} (hj : j ≤ l) :
    {p : Core l m w // Leading p.val l j} ≃ U (l - j) m (w - j) := by
  have hn : l + 1 + m = j + (l - j + 1 + m) := by omega
  refine
    { toFun := fun p => ⟨dropMin hn p.val.val p.property.1,
        ((dropMin_spec hn p.val.val p.property.1).core_iff hj).mp
          ⟨p.val.property.1, p.val.property.2.1, p.val.property.2.2.1,
            p.val.property.2.2.2, p.property⟩⟩
      invFun := fun q =>
        let h := ((addMin_spec hn q.val).core_iff hj).mpr q.property
        ⟨⟨addMin hn q.val, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    exact (addMin_spec hn _).large_eq (dropMin_spec hn p.val.val p.property.1) hn
  · intro q
    apply Subtype.ext
    exact (dropMin_spec hn _ (addMin_spec hn q.val).1).small_eq (addMin_spec hn q.val)

private theorem card_core (l m w : ℕ) :
    Nat.card (Core l m w) = ∑ j : Fin (l + 1), Nat.card (U (l - j.val) m (w - j.val)) := by
  let f (p : Core l m w) : Fin (l + 1) :=
    ⟨leadLength p.val l, by have := (leadLength_spec p.val l).1; omega⟩
  let e (j : Fin (l + 1)) : {p : Core l m w // f p = j} ≃ U (l - j.val) m (w - j.val) :=
    (Equiv.subtypeEquivRight (fun p => by
      constructor
      · intro he
        have hval : leadLength p.val l = j.val := congrArg Fin.val he
        rw [← hval]
        exact (leadLength_spec p.val l).2
      · intro hp
        exact Fin.ext (leading_unique (leadLength_spec p.val l).1 (by omega)
          (leadLength_spec p.val l).2 hp))).trans (leadingEquiv (by omega))
  rw [← Nat.card_sigma]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e))

private def EndMax {n : ℕ} (p : Word (n + 1)) (q : Word n) : Prop :=
  p n = n ∧ ∀ i, i < n → p i = q i

private def appendMax {n : ℕ} (q : Word n) : Word (n + 1) :=
  Word.ofFun (fun i => if i < n then q i else n)
    (by
      intro i hi
      split
      · exact Nat.lt_succ_of_lt (q.bound _ (by assumption))
      · omega)
    (by
      intro i j hi hj he
      by_cases hi' : i < n <;> by_cases hj' : j < n
      · exact q.inj hi' hj' (by simpa only [if_pos hi', if_pos hj'] using he)
      · have := q.bound i hi'
        simp only [if_pos hi', if_neg hj'] at he
        omega
      · have := q.bound j hj'
        simp only [if_neg hi', if_pos hj'] at he
        omega
      · omega)

private theorem appendMax_spec {n : ℕ} (q : Word n) : EndMax (appendMax q) q :=
  ⟨by rw [appendMax, Word.ofFun_apply (by omega), if_neg (by omega)],
    fun i hi => by rw [appendMax, Word.ofFun_apply (by omega), if_pos hi]⟩

private def dropMax {n : ℕ} (p : Word (n + 1)) (hlast : p n = n) : Word n :=
  Word.ofFun p
    (by
      intro i hi
      have hb := p.bound i (by omega)
      by_contra! h
      have he : p i = p n := by omega
      have := p.inj (by omega : i < n + 1) (by omega : n < n + 1) he
      omega)
    (fun _ _ hi hj he => p.inj (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) he)

private theorem dropMax_spec {n : ℕ} (p : Word (n + 1)) (hlast : p n = n) :
    EndMax p (dropMax p hlast) :=
  ⟨hlast, fun _ hi => (Word.ofFun_apply hi).symm⟩

private theorem EndMax.good_iff {n : ℕ} {p : Word (n + 1)} {q : Word n}
    (h : EndMax p q) : Good p ↔ Good q := by
  constructor
  · intro hp
    apply good_of_subword hp id (fun _ _ => fun hlt _ => hlt) (fun _ _ => by dsimp; omega)
    intro a b ha hb
    dsimp
    rw [h.2 a ha, h.2 b hb]
  · intro hq
    constructor
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, hba, had, hdc⟩
      have hd' : d < n := by
        by_contra! hd'
        have he : d = n := by omega
        have := p.bound c (by omega)
        rw [he, h.1] at hdc
        omega
      exact hq.1 ⟨a, b, c, d, hab, hbc, hcd, hd',
        by rwa [← h.2 b (by omega), ← h.2 a (by omega)],
        by rwa [← h.2 a (by omega), ← h.2 d hd'],
        by rwa [← h.2 d hd', ← h.2 c (by omega)]⟩
    · rintro ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf, hbd, hdf, hfa, hac, hce⟩
      have hf' : f < n := by
        by_contra! hf'
        have he : f = n := by omega
        have := p.bound a (by omega)
        rw [he, h.1] at hfa
        omega
      exact hq.2 ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf',
        by rwa [← h.2 b (by omega), ← h.2 d (by omega)],
        by rwa [← h.2 d (by omega), ← h.2 f hf'],
        by rwa [← h.2 f hf', ← h.2 a (by omega)],
        by rwa [← h.2 a (by omega), ← h.2 c (by omega)],
        by rwa [← h.2 c (by omega), ← h.2 e (by omega)]⟩

private theorem EndMax.prefix_iff {n w : ℕ} {p : Word (n + 1)} {q : Word n}
    (h : EndMax p q) (hw : w ≠ n + 1) : Prefix p w ↔ Prefix q w := by
  constructor
  · rintro ⟨hw', hp⟩
    exact ⟨by omega, fun a b hab hb => by
      rw [← h.2 a (by omega), ← h.2 b (by omega)]
      exact hp a b hab hb⟩
  · rintro ⟨hw', hq⟩
    exact ⟨by omega, fun a b hab hb => by
      rw [h.2 a (by omega), h.2 b (by omega)]
      exact hq a b hab hb⟩

private def maxEquiv {n w : ℕ} (hw : w ≠ n + 1) :
    Last n n w ≃ H n w where
  toFun p :=
    let h := dropMax_spec p.val p.property.2.2
    ⟨dropMax p.val p.property.2.2, h.good_iff.mp p.property.1, (h.prefix_iff hw).mp p.property.2.1⟩
  invFun q :=
    let h := appendMax_spec q.val
    ⟨appendMax q.val, h.good_iff.mpr q.property.1, (h.prefix_iff hw).mpr q.property.2, h.1⟩
  left_inv p := by
    apply Subtype.ext
    apply Word.ext
    intro i hi
    change appendMax (dropMax p.val p.property.2.2) i = p.val i
    by_cases h : i < n
    · rw [(appendMax_spec _).2 i h, ← (dropMax_spec p.val p.property.2.2).2 i h]
    · have he : i = n := by omega
      rw [he, (appendMax_spec _).1, p.property.2.2]
  right_inv q := by
    apply Subtype.ext
    apply Word.ext
    intro i hi
    change dropMax (appendMax q.val) (appendMax_spec q.val).1 i = q.val i
    rw [← (dropMax_spec (appendMax q.val) (appendMax_spec q.val).1).2 i hi,
      (appendMax_spec q.val).2 i hi]

private def identity (n : ℕ) : Word n := Word.ofFun id (fun _ h => h) (fun _ _ _ _ h => h)

private theorem identity_apply {n i : ℕ} (hi : i < n) : identity n i = i := Word.ofFun_apply hi

private theorem identity_good (n : ℕ) : Good (identity n) := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, hba, _⟩
    rw [identity_apply (by omega), identity_apply (by omega)] at hba
    omega
  · rintro ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf, hbd, hdf, hfa, _⟩
    rw [identity_apply (by omega), identity_apply (by omega)] at hfa
    omega

private theorem identity_prefix (n : ℕ) : Prefix (identity n) n :=
  ⟨le_rfl, fun _ _ hab hb => by rwa [identity_apply (by omega), identity_apply hb]⟩

private theorem eq_identity {n : ℕ} {p : Word n} (hp : Prefix p n) : p = identity n := by
  have hm : StrictMono (p.toPerm : Fin n → Fin n) :=
    fun a b hab => hp.2 a.val b.val hab b.isLt
  have he : (p.toPerm : Fin n → Fin n) = id := (hm.range_inj strictMono_id).mp
    (p.toPerm.surjective.range_eq.trans Set.range_id.symm)
  exact Word.ext (fun i hi => by
    have hh := congrFun he (⟨i, hi⟩ : Fin n)
    exact (congrArg Fin.val hh).trans (identity_apply hi).symm)

private theorem card_max (n w : ℕ) :
    Nat.card (Last n n w) = if w = n + 1 then 1 else Nat.card (H n w) := by
  by_cases hw : w = n + 1
  · subst w
    rw [if_pos rfl, Nat.card_eq_one_iff_exists]
    refine ⟨⟨identity (n + 1), identity_good _, identity_prefix _, identity_apply (by omega)⟩, ?_⟩
    intro p
    exact Subtype.ext (eq_identity p.property.2.1)
  · rw [if_neg hw]
    exact Nat.card_congr (maxEquiv hw)

private theorem card_recurrence (n w : ℕ) :
    (Nat.card (H (n + 1) w) : ℤ) = (if w = n + 1 then 1 else (Nat.card (H n w) : ℤ)) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1),
        ((Nat.card (H k l) : ℤ) - Nat.card (H k (l + 1))) *
          ∑ j ∈ Finset.range (l + 1), (Nat.card (U (l - j) (n - k) (w - j)) : ℤ) := by
  rw [card_byLast, Fin.sum_univ_castSucc]
  push_cast
  change (∑ k : Fin n, (Nat.card (Last n k.val w) : ℤ)) + (Nat.card (Last n n w) : ℤ) = _
  rw [add_comm, card_max, Fin.sum_univ_eq_sum_range (fun k => (Nat.card (Last n k w) : ℤ))]
  have hmax : ((if w = n + 1 then 1 else Nat.card (H n w) : ℕ) : ℤ) =
      (if w = n + 1 then 1 else (Nat.card (H n w) : ℤ)) := by split <;> simp
  rw [hmax]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range.mp hk
  have hcard : Nat.card (Last n k w) =
      ∑ l : Fin (k + 1), Nat.card (Exact k l.val) * Nat.card (Core l.val (n - k) w) := by
    have he : k + (n - k) = n := by omega
    simpa only [he] using (card_last_glued (k := k) (m := n - k) (w := w) (by omega))
  rw [hcard]
  push_cast
  rw [Fin.sum_univ_eq_sum_range
    (fun l => (Nat.card (Exact k l) : ℤ) * (Nat.card (Core l (n - k) w) : ℤ))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [card_exact, card_core]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.card (U (l - j) (n - k) (w - j)) : ℤ))]

end A022558LastValue

open A022558LastValue in
theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H1 := by
  intro h u hh hu n w
  have hh' (a b : ℕ) : h a b = Nat.card (H a b) := by rw [card_H, hh]
  have hu' (a b c : ℕ) : u a b c = Nat.card (U a b c) := by rw [card_U, hu]
  simpa only [hh', hu'] using card_recurrence n w
