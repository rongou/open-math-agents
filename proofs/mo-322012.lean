import OMAStatements.S_mo_322012
import Mathlib

open OMA.S_mo_322012

namespace OMA.P_mo_322012

variable (S : NoetherianScheme)

lemma le_fi {n : Nat} (f : Fin n → S.Ideal) (K : S.Ideal) :
    S.le K (finInf S.inf S.top f) ↔ ∀ i, S.le K (f i) := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i, fun _ => S.le_top K⟩
  | succ n ih =>
    change S.le K (S.inf (finInf S.inf S.top (fun i => f i.castSucc)) (f (Fin.last n))) ↔ _
    constructor
    · intro h
      refine Fin.lastCases (S.le_trans h (S.inf_le_right _ _)) ?_
      exact (ih _).mp (S.le_trans h (S.inf_le_left _ _))
    · intro h
      exact S.le_inf ((ih _).mpr (fun i => h i.castSucc)) (h (Fin.last n))

lemma le_removed {n : Nat} (f : Fin n → S.Ideal) (K : S.Ideal) (k : Fin n) :
    S.le K (finInfWhere S.inf S.top (fun i => i ≠ k) f) ↔
    ∀ i, i ≠ k → S.le K (f i) := by
  unfold finInfWhere
  rw [le_fi]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i = k
    · simp [hi, S.le_top]
    · simpa [hi] using h i hi

lemma split_fi {n : Nat} (f : Fin n → S.Ideal) (k : Fin n) :
    finInf S.inf S.top f =
      S.inf (finInfWhere S.inf S.top (fun i => i ≠ k) f) (f k) := by
  apply S.le_antisymm
  · exact S.le_inf ((le_removed S _ _ _).mpr (fun i _ => (le_fi S _ _).mp (S.le_refl _) i))
      ((le_fi S _ _).mp (S.le_refl _) k)
  · apply (le_fi S _ _).mpr
    intro i
    by_cases h : i = k
    · subst i
      exact S.inf_le_right _ _
    · exact ((le_removed S _ _ _).mp (S.inf_le_left _ _)) i h

lemma ass_exists {I J : S.Ideal} (h : S.le I J) (hne : I ≠ J) :
    ∃ x, S.Ass I J x := by
  classical
  by_contra! hh
  exact hne ((S.ass_empty_iff_eq h).mp hh)

lemma primary_meet {I J : S.Ideal} {x : S.Pt}
    (hI : IsPrimary S I x) (hJ : IsPrimary S J x) : IsPrimary S (S.inf I J) x := by
  have hproper : S.inf I J ≠ S.top := by
    intro h
    have hi : I = S.top := S.le_antisymm (S.le_top _) (h ▸ S.inf_le_left I J)
    exact ((S.ass_empty_iff_eq (S.le_top I)).mpr hi x) ((hI x).mpr rfl)
  have only : ∀ z, S.Ass (S.inf I J) S.top z → z = x := by
    intro z hz
    rcases S.ass_inf_embed (S.le_top I) (S.le_top J) hz with hh | hh
    · exact (hI z).mp hh
    · exact (hJ z).mp hh
  obtain ⟨z, hz⟩ := ass_exists S (S.le_top _) hproper
  have hx : S.Ass (S.inf I J) S.top x := only z hz ▸ hz
  intro z'
  exact ⟨only z', fun h => h.symm ▸ hx⟩

def CanDecomp (I : S.Ideal) (n : Nat) : Prop :=
  ∃ f : Fin n → S.Ideal, ∃ p : Fin n → S.Pt,
    (∀ i, IsPrimary S (f i) (p i)) ∧ finInf S.inf S.top f = I

lemma dec_exists (I : S.Ideal) : ∃ n, CanDecomp S I n := by
  classical
  by_contra h
  obtain ⟨M, hm, hmax⟩ := S.acc_max (fun K => ¬ ∃ n, CanDecomp S K n) ⟨I, h⟩
  have good : ∀ K, S.le M K → M ≠ K → ∃ n, CanDecomp S K n := by
    intro K hk hne
    by_contra hb
    exact hne (hmax K hb hk).symm
  have Mne : M ≠ S.top := by
    intro he
    apply hm
    exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, he.symm⟩
  obtain ⟨x, hx⟩ := ass_exists S (S.le_top M) Mne
  by_cases hu : ∀ z, S.Ass M S.top z → z = x
  · apply hm
    refine ⟨1, fun _ => M, fun _ => x, fun _ z => ⟨hu z, fun e => e.symm ▸ hx⟩, ?_⟩
    apply S.le_antisymm (S.inf_le_right _ _) (S.le_inf (S.le_top _) (S.le_refl _))
  · push_neg at hu
    obtain ⟨y, hy, hyx⟩ := hu
    obtain ⟨K, hk, hkt, hkne, hkass⟩ := S.ass_witness_sub (S.le_top M) hx
    obtain ⟨L, hl, hlt, hlne, hlass⟩ := S.ass_witness_sub (S.le_top M) hy
    have hmeet : S.inf K L = M := by
      symm
      apply (S.ass_empty_iff_eq (S.le_inf hk hl)).mp
      intro z hz
      have hzx := (hkass z).mp (S.ass_mono_sub (S.le_inf hk hl) (S.inf_le_left K L) hz)
      have hzy := (hlass z).mp (S.ass_mono_sub (S.le_inf hk hl) (S.inf_le_right K L) hz)
      exact hyx (hzy.symm.trans hzx)
    obtain ⟨m, f, p, hp, hf⟩ := good K hk hkne
    obtain ⟨n, g, q, hq, hg⟩ := good L hl hlne
    apply hm
    refine ⟨m+n, Fin.append f g, Fin.append p q, ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa using hp i
      · simpa using hq i
    · rw [← hmeet, ← hf, ← hg]
      apply S.le_antisymm
      · apply S.le_inf <;> apply (le_fi S _ _).mpr
        · intro i
          simpa using (le_fi S _ _).mp (S.le_refl (finInf S.inf S.top (Fin.append f g))) (i.castAdd n)
        · intro i
          simpa using (le_fi S _ _).mp (S.le_refl (finInf S.inf S.top (Fin.append f g))) (i.natAdd m)
      · apply (le_fi S _ _).mpr
        refine Fin.addCases (fun i => ?_) (fun i => ?_)
        · simpa using (le_fi S _ _).mp (S.inf_le_left (finInf S.inf S.top f) (finInf S.inf S.top g)) i
        · simpa using (le_fi S _ _).mp (S.inf_le_right (finInf S.inf S.top f) (finInf S.inf S.top g)) i

lemma min_dec {n : Nat} (f : Fin n → S.Ideal) (p : Fin n → S.Pt)
    (hp : ∀ i, IsPrimary S (f i) (p i)) (hf : finInf S.inf S.top f = S.bot)
    (hmin : ∀ m, CanDecomp S S.bot m → n ≤ m) : Nonempty (MinimalPrimaryDecomp S) := by
  classical
  refine ⟨⟨n, f, p, hp, ?_, hf, ?_⟩⟩
  · cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      intro i j he
      by_contra hij
      let g : Fin n → S.Ideal := fun a =>
        if j.succAbove a = i then S.inf (f i) (f j) else f (j.succAbove a)
      let q : Fin n → S.Pt := fun a => p (j.succAbove a)
      have hg : ∀ a, IsPrimary S (g a) (q a) := by
        intro a
        dsimp [g, q]
        split
        · rename_i ha
          rw [ha]
          exact primary_meet S (hp i) (he.symm ▸ hp j)
        · exact hp _
      have hb : finInf S.inf S.top g = S.bot := by
        apply S.le_antisymm ?_ (S.bot_le _)
        rw [← hf]
        apply (le_fi S _ _).mpr
        have hall := (le_fi S g _).mp (S.le_refl _)
        intro a
        by_cases haj : a = j
        · subst a
          obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hij
          have hh := hall b
          simp [g, hb] at hh
          exact S.le_trans hh (S.inf_le_right _ _)
        · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq haj
          have hh := hall b
          by_cases hai : a = i
          · rw [hai] at hb ⊢
            simp [g, hb] at hh
            exact S.le_trans hh (S.inf_le_left _ _)
          · simpa [g, hb, hai] using hh
      exact (Nat.not_succ_le_self n) (hmin n ⟨g,q,hg,hb⟩)
  · cases n with
    | zero => exact fun k => Fin.elim0 k
    | succ n =>
      intro k he
      apply Nat.not_succ_le_self n (hmin n ?_)
      refine ⟨fun i => f (k.succAbove i), fun i => p (k.succAbove i), fun i => hp _, ?_⟩
      apply S.le_antisymm ?_ (S.bot_le _)
      rw [← he]
      apply (le_removed S _ _ _).mpr
      intro i hi
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
      simpa [ha] using (le_fi S (fun a => f (k.succAbove a)) _).mp (S.le_refl _) a

lemma ass_indexed {n : Nat} (f : Fin n → S.Ideal) (x : S.Pt) :
    S.Ass (finInf S.inf S.top f) S.top x → ∃ i, S.Ass (f i) S.top x := by
  induction n with
  | zero =>
    intro h
    exact False.elim (((S.ass_empty_iff_eq (S.le_top S.top)).mpr rfl x) h)
  | succ n ih =>
    intro h
    change S.Ass (S.inf (finInf S.inf S.top (fun i => f i.castSucc)) (f (Fin.last n))) S.top x at h
    rcases S.ass_inf_embed (S.le_top _) (S.le_top _) h with h | h
    · obtain ⟨i, hi⟩ := ih _ h
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, h⟩

lemma ass_removed (D : MinimalPrimaryDecomp S) (k : Fin D.n) :
    S.Ass S.bot (finInfWhere S.inf S.top (fun i => i ≠ k) D.ideals) (D.pts k) := by
  let K := finInfWhere S.inf S.top (fun i => i ≠ k) D.ideals
  have he : S.inf K (D.ideals k) = S.bot := (split_fi S D.ideals k).symm.trans D.inf_eq_bot
  obtain ⟨y, hy⟩ := ass_exists S (S.bot_le K) (D.irredundant k).symm
  have hh : S.Ass (S.inf K (D.ideals k)) K y := he.symm ▸ hy
  have hy' := S.ass_mono_sub (S.le_sup_right K (D.ideals k)) (S.le_top _) (S.ass_inf_sup hh)
  have eq := (D.primary k y).mp hy'
  exact eq ▸ hy

lemma ass_iff (D : MinimalPrimaryDecomp S) (x : S.Pt) :
    (∃ i : Fin D.n, D.pts i = x) ↔ S.Ass S.bot S.top x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact S.ass_mono_sub (S.bot_le _) (S.le_top _) (ass_removed S D i)
  · intro h
    obtain ⟨i, hi⟩ := ass_indexed S D.ideals x (D.inf_eq_bot.symm ▸ h)
    exact ⟨i, ((D.primary i x).mp hi).symm⟩

lemma on_open (D : MinimalPrimaryDecomp S) (U : S.Open) :
    IsMinimalPrimaryDecompOn S U D.ideals D.pts := by
  have eqtop : ∀ i, S.eqOn U (D.ideals i) S.top ↔ ¬ S.memOpen (D.pts i) U := by
    intro i
    rw [S.eqOn_iff_no_ass_in (S.le_top _)]
    constructor
    · intro h hi
      exact h _ hi ((D.primary i _).mpr rfl)
    · intro h x hx ha
      exact h ((D.primary i x).mp ha ▸ hx)
  refine ⟨eqtop, ?_, fun i j _ _ => D.pts_inj i j, ?_, ?_⟩
  · intro i hi
    exact ⟨not_not.mp (fun h => hi ((eqtop i).mpr h)), fun z _ => D.primary i z⟩
  · rw [D.inf_eq_bot]
    exact S.eqOn_refl _ _
  · intro k hk hr
    have hm : S.memOpen (D.pts k) U := not_not.mp (fun h => hk ((eqtop k).mpr h))
    exact (S.eqOn_iff_no_ass_in (S.bot_le _)).mp (S.eqOn_symm hr) _ hm (ass_removed S D k)

lemma loc_fi {n : Nat} (x : S.Pt) (f : Fin n → S.Ideal)
    (h : ∀ i, S.locEq x (f i) S.top) : S.locEq x (finInf S.inf S.top f) S.top := by
  induction n with
  | zero => exact S.locEq_refl _ _
  | succ n ih =>
    have hh := S.locEq_inf (ih _ (fun i => h i.castSucc)) (h (Fin.last n))
    have he : S.inf S.top S.top = S.top :=
      S.le_antisymm (S.inf_le_left _ _) (S.le_inf (S.le_refl _) (S.le_refl _))
    rw [he] at hh
    exact hh

lemma loc_component (x : S.Pt) (hx : IsIsolatedAss S x) (D : MinimalPrimaryDecomp S)
    (k : Fin D.n) (hk : D.pts k = x) : S.locEq x S.bot (D.ideals k) := by
  have hl : S.locEq x (finInfWhere S.inf S.top (fun i => i ≠ k) D.ideals) S.top := by
    unfold finInfWhere
    apply loc_fi
    intro i
    split
    · rename_i hi
      apply (S.locEq_iff_no_ass_gen (S.le_top _)).mpr
      intro y hy hs
      have hy' := (D.primary i y).mp hy
      have ha : S.Ass S.bot S.top y := (ass_iff S D y).mp ⟨i, hy'.symm⟩
      exact hi (D.pts_inj i k (hy'.symm.trans ((hx.2 y ha hs).trans hk.symm)))
    · exact S.locEq_refl _ _
  have hh := S.locEq_inf hl (S.locEq_refl x (D.ideals k))
  have htop : S.inf S.top (D.ideals k) = D.ideals k :=
    S.le_antisymm (S.inf_le_right _ _) (S.le_inf (S.le_top _) (S.le_refl _))
  rw [htop, ← split_fi, D.inf_eq_bot] at hh
  exact hh

lemma loc_primary_unique (x : S.Pt) {I J : S.Ideal}
    (hi : IsPrimary S I x) (hj : IsPrimary S J x) (h : S.locEq x I J) : I = J := by
  have eq_of_loc (A B : S.Ideal) (ha : IsPrimary S A x) (hle : S.le A B)
      (hl : S.locEq x A B) : A = B := by
    apply (S.ass_empty_iff_eq hle).mp
    intro y hy
    have he := (ha y).mp (S.ass_mono_sub hle (S.le_top B) hy)
    exact (S.locEq_iff_no_ass_gen hle).mp hl y hy (he.symm ▸ S.specializes_refl x)
  have eI : S.sup I I = I := S.le_antisymm (S.sup_le (S.le_refl _) (S.le_refl _)) (S.le_sup_left _ _)
  have eJ : S.sup J J = J := S.le_antisymm (S.sup_le (S.le_refl _) (S.le_refl _)) (S.le_sup_left _ _)
  have hI := S.locEq_sup (S.locEq_refl x I) h
  have hJ := S.locEq_sup (S.locEq_symm h) (S.locEq_refl x J)
  rw [eI] at hI
  rw [eJ] at hJ
  exact (eq_of_loc I _ hi (S.le_sup_left _ _) hI).trans
    (eq_of_loc J _ hj (S.le_sup_right _ _) hJ).symm

end OMA.P_mo_322012

open OMA.P_mo_322012

theorem OMA.solution : type_of% @OMA.S_mo_322012.main := by
  classical
  intro S
  have h := dec_exists S S.bot
  obtain ⟨f,p,hp,hf⟩ := Nat.find_spec h
  obtain ⟨D⟩ := min_dec S f p hp hf (fun m hm => Nat.find_min' h hm)
  refine ⟨⟨D, fun U _ => on_open S D U⟩, ass_iff S, ?_⟩
  intro x hx D1 D2 i1 i2 h1 h2
  exact loc_primary_unique S x (h1 ▸ D1.primary i1) (h2 ▸ D2.primary i2)
    (S.locEq_trans (S.locEq_symm (loc_component S x hx D1 i1 h1)) (loc_component S x hx D2 i2 h2))
