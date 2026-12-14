import OMAStatements.S_mo_88569
import Mathlib

open OMA.S_mo_88569

namespace OMA.P_mo_88569

lemma durfee_spec (f : Nat → Nat) (hf : Antitone f) (n : Nat) :
    let p := durfeeUpTo f n
    p ≤ n ∧ (∀ i < p, p ≤ f i) ∧ (p < n → f p ≤ p) := by
  induction n with
  | zero => simp [durfeeUpTo]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [durfeeUpTo]
    split
    next h =>
      exact ⟨le_rfl, fun i hi => h.trans (hf (by omega)), fun hi => False.elim (by omega)⟩
    next h =>
      obtain ⟨hle, hlo, hhi⟩ := ih
      refine ⟨by omega, hlo, fun _ => ?_⟩
      by_cases he : durfeeUpTo f n = n
      · rw [he]; omega
      · exact hhi (by omega)

lemma durfee_full (hf : IsPartition f n) :
    let p := durfeeUpTo f n
    p ≤ n ∧ (∀ i < p, p ≤ f i) ∧ f p ≤ p := by
  obtain ⟨hle, hlo, hhi⟩ := durfee_spec f (antitone_nat_of_succ_le hf.1) n
  refine ⟨hle, hlo, ?_⟩
  by_cases h : durfeeUpTo f n < n
  · exact hhi h
  · rw [hf.2 _ (by omega)]; omega

lemma durfee_unique {f : Nat → Nat} {p q : Nat} (hp : (∀ i < p, p ≤ f i) ∧ f p ≤ p)
    (hq : (∀ i < q, q ≤ f i) ∧ f q ≤ q) : q = p := by
  by_cases h : p < q
  · have := hq.1 p h
    omega
  by_cases h' : q < p
  · have := hp.1 q h'
    omega
  omega

lemma plus_partition (hf : IsPartition f n) (hpn : p ≤ n)
    (hp : (∀ i < p, p ≤ f i) ∧ f p ≤ p) : IsPartition (lamPlusParts f p) (n + 1) := by
  constructor
  · intro i
    have hmono : Antitone f := antitone_nat_of_succ_le hf.1
    have h₁ := hf.1 i
    have h₂ : f i ≤ f (i - 1) := hmono (by omega)
    by_cases h : i < p
    · have hi := hp.1 i h
      unfold lamPlusParts
      split_ifs <;> omega
    · unfold lamPlusParts
      split_ifs <;> simp_all <;> omega
  · intro i hi
    have hz := hf.2 (i - 1) (by omega)
    simp [lamPlusParts, show ¬ i < p by omega, show i ≠ p by omega, hz]

lemma plus_cell : InDiag (lamPlusParts f p) i j ↔
    (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
    (i = p ∧ j ≤ p) ∨ (p < i ∧ InDiag f (i - 1) j) := by
  unfold InDiag lamPlusParts
  split_ifs <;> omega

lemma plus_prefix (f : Nat → Nat) (p k : Nat) (h : k ≤ p) :
    sumUpTo (lamPlusParts f p) k = sumUpTo f k + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < p := by omega
    simp only [sumUpTo, ih (by omega), lamPlusParts, if_pos hk]
    omega

lemma plus_count (f : Nat → Nat) (p n : Nat) (h : p ≤ n) :
    sumUpTo (lamPlusParts f p) (n + 1) = sumUpTo f n + 2 * p + 1 := by
  induction n with
  | zero =>
    have : p = 0 := by omega
    subst p
    simp [sumUpTo, lamPlusParts]
  | succ n ih =>
    by_cases hn : p = n + 1
    · rw [← hn, sumUpTo, plus_prefix f p p le_rfl]
      simp [lamPlusParts]
      omega
    · have hlt : p < n + 1 := by omega
      change sumUpTo (lamPlusParts f p) (n + 1) + lamPlusParts f p (n + 1) =
        sumUpTo f n + f n + 2 * p + 1
      rw [ih (by omega)]
      simp only [lamPlusParts, if_neg (not_lt_of_ge hlt.le),
        if_neg (Ne.symm (ne_of_lt hlt)), Nat.add_sub_cancel]
      omega

lemma conj_bound (f : Nat → Nat) (n j : Nat) : conjParts f n j ≤ n := by
  induction n with
  | zero => simp [conjParts]
  | succ n ih => rw [conjParts]; split <;> omega

lemma conj_cell_bounded (f : Nat → Nat) (hf : Antitone f) (n i j : Nat) :
    i < conjParts f n j ↔ i < n ∧ j < f i := by
  induction n generalizing i with
  | zero => simp [conjParts]
  | succ n ih =>
    have hn := conj_bound f n j
    rw [conjParts]
    split
    next h =>
      have hprev : n ≤ conjParts f n j := by
        by_contra h'
        have hi : conjParts f n j < n := by omega
        have hf' := hf (show conjParts f n j ≤ n by omega)
        have := (ih _).mpr ⟨hi, h.trans_le hf'⟩
        omega
      have hh : i ≤ n → j < f i := fun hi => h.trans_le (hf hi)
      omega
    next h =>
      have he := ih i
      have hh : n ≤ i → f i ≤ f n := fun hi => hf hi
      omega

lemma conj_cell (hf : IsPartition f n) : InDiag (conjParts f n) j i ↔ InDiag f i j := by
  unfold InDiag
  rw [conj_cell_bounded f (antitone_nat_of_succ_le hf.1)]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  by_contra h
  rw [hf.2 i (by omega)] at hi
  omega

lemma conj_partition (hf : IsPartition f n) : IsPartition (conjParts f n) (f 0) := by
  constructor
  · intro j
    by_contra h
    have hc : InDiag (conjParts f n) (j + 1) (conjParts f n j) := by
      unfold InDiag
      omega
    have hd := (conj_cell hf).mp hc
    have he : InDiag f (conjParts f n j) j := by unfold InDiag at *; omega
    have hh := (conj_cell hf).mpr he
    exact (Nat.lt_irrefl _) hh
  · intro j hj
    by_contra h
    have hc : InDiag (conjParts f n) j 0 := by unfold InDiag; omega
    have hd := (conj_cell hf).mp hc
    unfold InDiag at hd
    omega

lemma plus_transpose (hf : IsPartition f n) (hpn : p ≤ n)
    (hp : (∀ i < p, p ≤ f i) ∧ f p ≤ p) (j : Nat) :
    lamPlusParts (conjParts f n) p j = conjParts (lamPlusParts f p) (n + 1) j := by
  have hmono := antitone_nat_of_succ_le hf.1
  have hcell (i : Nat) :
      InDiag (lamPlusParts (conjParts f n) p) j i ↔ InDiag (lamPlusParts f p) i j := by
    rw [plus_cell, plus_cell, conj_cell hf, conj_cell hf]
    unfold InDiag
    have hlo : i < p → p ≤ f i := hp.1 i
    have hlo' : 0 < i → i ≤ p → p ≤ f (i - 1) := fun _ _ => hp.1 _ (by omega)
    have hhi : p ≤ i - 1 → f (i - 1) ≤ p := fun h => (hmono h).trans hp.2
    have hhj : p ≤ i → f i ≤ p := fun h => (hmono h).trans hp.2
    rcases lt_trichotomy i p with hi | hi | hi <;>
      rcases lt_trichotomy j p with hj | hj | hj <;> omega
  have he (i : Nat) := (hcell i).trans (conj_cell (plus_partition hf hpn hp)).symm
  unfold InDiag at he
  have ha := he (lamPlusParts (conjParts f n) p j)
  have hb := he (conjParts (lamPlusParts f p) (n + 1) j)
  omega

lemma inner_bounds (f : Nat → Nat) (i : Nat) :
    f i ≤ lamInnerParts f i ∧ lamInnerParts f i ≤ f i + 1 ∧
    (0 < i → f i ≤ f (i - 1) → lamInnerParts f i ≤ f (i - 1)) := by
  unfold lamInnerParts
  split_ifs <;> simp_all <;> omega

lemma sum_gap (hfg : SubDiag f g) (h : a ≤ b) (hk : sumUpTo f a + k ≤ sumUpTo g a) :
    sumUpTo f b + k ≤ sumUpTo g b := by
  induction b with
  | zero => simpa [show a = 0 by omega] using hk
  | succ b ih =>
    by_cases he : a = b + 1
    · simpa [he] using hk
    · have h₁ := ih (by omega)
      have h₂ := hfg b
      simp only [sumUpTo]
      omega

lemma single_box (hf : IsPartition f n) (hg : IsPartition g (n + 1)) (hfg : SubDiag f g)
    (hs : sumUpTo g (n + 1) = sumUpTo f n + 1) : SubDiag g (lamInnerParts f) := by
  have hs' : sumUpTo g (n + 1) = sumUpTo f (n + 1) + 1 := by
    simpa [sumUpTo, hf.2 n le_rfl] using hs
  have base (i : Nat) : sumUpTo f i ≤ sumUpTo g i :=
    by simpa using sum_gap (a := 0) (b := i) (k := 0) hfg (Nat.zero_le _) (by simp [sumUpTo])
  intro i
  by_cases hi : i < n + 1
  · have single : g i ≤ f i + 1 := by
      by_contra h
      have h₁ := base i
      have h₂ := sum_gap (a := i + 1) (b := n + 1) (k := 2) hfg (by omega) (by
        simp only [sumUpTo]; omega)
      omega
    unfold lamInnerParts
    split_ifs with hzero hdrop
    · simpa [hzero] using single
    · exact single
    · by_contra h
      have hprev := hg.1 (i - 1)
      rw [show i - 1 + 1 = i by omega] at hprev
      have h₁ := base (i - 1)
      have h₂ := sum_gap (a := i + 1) (b := n + 1) (k := 2) hfg (by omega) (by
        rw [sumUpTo, sumUpTo]
        have hf' : sumUpTo f i = sumUpTo f (i - 1) + f (i - 1) := by
          conv_lhs => rw [show i = i - 1 + 1 by omega, sumUpTo]
        have hg' : sumUpTo g i = sumUpTo g (i - 1) + g (i - 1) := by
          conv_lhs => rw [show i = i - 1 + 1 by omega, sumUpTo]
        omega)
      omega
  · rw [hg.2 i (by omega)]
    exact Nat.zero_le _

end OMA.P_mo_88569

open OMA.P_mo_88569

theorem OMA.solution : type_of% @OMA.S_mo_88569.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f n hf
    let p := durfeeUpTo f n
    obtain ⟨hpn, hlo, hhi⟩ := durfee_full hf
    change p ≤ n at hpn
    change (∀ i < p, p ≤ f i) at hlo
    change f p ≤ p at hhi
    have hplus := plus_partition hf hpn ⟨hlo, hhi⟩
    refine ⟨⟨hlo, hhi⟩, fun q hq => durfee_unique ⟨hlo, hhi⟩ hq, hplus,
      fun _ _ => plus_cell, ?_, plus_count f p n hpn⟩
    obtain ⟨_, hl, hh⟩ := durfee_full hplus
    symm
    apply durfee_unique ⟨hl, hh⟩
    constructor
    · intro i hi
      change i < p + 1 at hi
      by_cases h : i < p
      · simpa [lamPlusParts, h] using Nat.succ_le_succ (hlo i h)
      · have he : i = p := by omega
        rw [he, lamPlusParts, if_neg (Nat.lt_irrefl _), if_pos rfl]
    · change lamPlusParts f p (p + 1) ≤ p + 1
      simpa [lamPlusParts, show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega] using
        hhi.trans (Nat.le_succ p)
  · intro f n hf
    let p := durfeeUpTo f n
    obtain ⟨hpn, hlo, hhi⟩ := durfee_full hf
    change p ≤ n at hpn
    change (∀ i < p, p ≤ f i) at hlo
    change f p ≤ p at hhi
    have hc := conj_partition hf
    refine ⟨hc, fun _ _ => conj_cell hf, ?_, plus_transpose hf hpn ⟨hlo, hhi⟩⟩
    obtain ⟨_, hl, hh⟩ := durfee_full hc
    symm
    apply durfee_unique ⟨hl, hh⟩
    constructor
    · intro i hi
      change i < p at hi
      have hp : p - 1 < p := by omega
      have ht : InDiag (conjParts f n) i (p - 1) := (conj_cell hf).mpr (show i < f (p - 1) by
        have := hlo _ hp
        omega)
      unfold InDiag at ht
      omega
    · have ht : ¬ InDiag (conjParts f n) p p := fun h => (Nat.not_lt.mpr hhi) ((conj_cell hf).mp h)
      exact Nat.not_lt.mp ht
  · intro f n hf
    let p := durfeeUpTo f n
    obtain ⟨_, _, hhi⟩ := durfee_full hf
    change f p ≤ p at hhi
    have hin : SubDiag (lamInnerParts f) (lamPlusParts f p) := by
      intro i
      obtain ⟨_, hb, hc⟩ := inner_bounds f i
      have hm : f i ≤ f (i - 1) := antitone_nat_of_succ_le hf.1 (by omega)
      unfold lamPlusParts
      split_ifs <;> (first | subst i; omega | exact hb | exact hc (by omega) hm)
    refine ⟨⟨?_, ?_⟩, ⟨fun i => (inner_bounds f i).1.trans (hin i), ⟨p, ?_⟩⟩, hin, ?_⟩
    · intro i
      exact ((inner_bounds f (i + 1)).2.2 (by omega) (by simpa using hf.1 i)).trans (inner_bounds f i).1
    · intro i hi
      simp [lamInnerParts, show i ≠ 0 by omega, hf.2 i (by omega), hf.2 (i - 1) (by omega)]
    · change f p < lamPlusParts f p p
      simpa [lamPlusParts] using hhi
    · intro g hg hfg hs
      have h := single_box hf hg hfg.1 hs
      exact ⟨h, fun i => (h i).trans (hin i)⟩
  · refine ⟨?_, ⟨by decide, ?_⟩, by decide, ?_, ?_, ?_⟩
    · intro k hk
      have plus (i : Nat) : lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i := by
        rcases i with _ | _ | i <;> simp [lamPlusParts, singleRow, twoRow]
      have inner (i : Nat) : lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i := by
        rcases i with _ | _ | i <;> simp [lamInnerParts, singleRow, twoRow, show 0 < k by omega]
      refine ⟨by simp [durfeeUpTo, singleRow, hk], plus, inner, ⟨?_, ⟨1, ?_⟩⟩⟩
      · intro i
        rw [plus, inner]
        rcases i with _ | _ | i <;> simp [twoRow]
      · simp [plus, inner, twoRow]
    · intro i
      rcases i with _ | _ | _ | _ | i <;> simp [lamPlusParts, ex311, fourRow]
    · intro i
      rcases i with _ | _ | _ | _ | i <;> simp [lamPlusParts, ex331, fourRow]
    · intro i
      rcases i with _ | _ | _ | _ | i <;> simp [lamInnerParts, ex331, fourRow]
    · exact ⟨fun i => by rcases i with _ | _ | _ | _ | i <;> simp [lamInnerParts, lamPlusParts, ex331],
        ⟨1, by decide⟩⟩
