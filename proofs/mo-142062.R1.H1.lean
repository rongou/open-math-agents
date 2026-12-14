import OMAReductions.R_mo_142062_R1
import Mathlib

namespace OMA.P_mo_142062_R1_H1

open OMA.S_mo_142062

private lemma primrec_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : Primrec (fun a => (f a).foldr (fun b acc => p a b && acc) true) :=
    Primrec.list_foldr hf (Primrec.const true)
      (Primrec.to₂ <| Primrec.and.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine h.of_eq (fun a => ?_)
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.all_cons, ih]

private lemma primrec_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have h : Primrec (fun a => (f a).foldr (fun b acc => p a b || acc) false) :=
    Primrec.list_foldr hf (Primrec.const false)
      (Primrec.to₂ <| Primrec.or.comp
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  refine h.of_eq (fun a => ?_)
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.any_cons, ih]

private def wordsOfLen (k m : ℕ) : List (List ℕ) :=
  Nat.rec [[]] (fun _ ih => ih.flatMap (fun l => (List.range k).map (fun x => x :: l))) m

private lemma mem_wordsOfLen {k m : ℕ} {l : List ℕ} :
    l ∈ wordsOfLen k m ↔ l.length = m ∧ ∀ x ∈ l, x < k := by
  induction m generalizing l with
  | zero =>
    change l ∈ [[]] ↔ _
    simp only [List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ m ih =>
    change l ∈ (wordsOfLen k m).flatMap (fun t => (List.range k).map (fun x => x :: t)) ↔ _
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    rcases l with _ | ⟨x, t⟩
    · simp
    · constructor
      · rintro ⟨t', ht', x', hx', hcons⟩
        cases hcons
        obtain ⟨hlen, hlt⟩ := ih.mp ht'
        refine ⟨by simp [hlen], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx'
        · exact hlt y hy'
      · rintro ⟨hlen, hlt⟩
        refine ⟨t, ih.mpr ⟨by simpa using hlen, fun y hy => hlt y (List.mem_cons_of_mem x hy)⟩,
          x, hlt x List.mem_cons_self, rfl⟩

private lemma primrec_wordsOfLen : Primrec₂ wordsOfLen := by
  apply Primrec₂.uncurry.mp
  refine (Primrec.nat_rec'
    (h := fun (p : ℕ × ℕ) (nih : ℕ × List (List ℕ)) =>
      nih.2.flatMap (fun l => (List.range p.1).map (fun x => x :: l)))
    Primrec.snd (Primrec.const [[]]) ?_).of_eq (fun ⟨_, _⟩ => rfl)
  apply Primrec₂.uncurry.mp
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
  apply Primrec₂.uncurry.mp
  refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
  apply Primrec₂.uncurry.mp
  exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

private def applyGen (k : ℕ) (t : List ℕ) (i x : ℕ) : ℕ :=
  t.getD (i * k + x) 0

private lemma primrec_applyGen {α : Type} [Primcodable α]
    {hk : α → ℕ} {ht : α → List ℕ} {hi hx : α → ℕ}
    (pk : Primrec hk) (pt : Primrec ht) (pi : Primrec hi) (px : Primrec hx) :
    Primrec (fun a => applyGen (hk a) (ht a) (hi a) (hx a)) :=
  (Primrec.list_getD 0).comp pt (Primrec.nat_add.comp (Primrec.nat_mul.comp pi pk) px)

private def invGen (k : ℕ) (t : List ℕ) (i y : ℕ) : ℕ :=
  (List.range k).foldl (fun acc x => bif (applyGen k t i x == y) then x else acc) 0

private lemma primrec_invGen {α : Type} [Primcodable α]
    {hk : α → ℕ} {ht : α → List ℕ} {hi hy : α → ℕ}
    (pk : Primrec hk) (pt : Primrec ht) (pi : Primrec hi) (py : Primrec hy) :
    Primrec (fun a => invGen (hk a) (ht a) (hi a) (hy a)) := by
  dsimp only [invGen]
  refine Primrec.list_foldl
    (h := fun a (sx : ℕ × ℕ) => bif applyGen (hk a) (ht a) (hi a) sx.2 == hy a then sx.2 else sx.1)
    (Primrec.list_range.comp pk) (Primrec.const 0) ?_
  apply Primrec₂.uncurry.mp
  refine Primrec.cond
    (Primrec.beq.comp
      (primrec_applyGen (pk.comp Primrec.fst) (pt.comp Primrec.fst) (pi.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))
      (py.comp Primrec.fst))
    (Primrec.snd.comp Primrec.snd)
    (Primrec.fst.comp Primrec.snd)

private def stepLetter (k : ℕ) (t : List ℕ) (ab : ℕ × Bool) (x : ℕ) : ℕ :=
  bif ab.2 then applyGen k t ab.1 x else invGen k t ab.1 x

private def evalWord (k : ℕ) (t : List ℕ) (ew : List (ℕ × Bool)) (x : ℕ) : ℕ :=
  ew.foldr (stepLetter k t) x

private lemma primrec_evalWord {α : Type} [Primcodable α]
    {hk : α → ℕ} {ht : α → List ℕ} {hew : α → List (ℕ × Bool)} {hx : α → ℕ}
    (pk : Primrec hk) (pt : Primrec ht) (pew : Primrec hew) (px : Primrec hx) :
    Primrec (fun a => evalWord (hk a) (ht a) (hew a) (hx a)) := by
  dsimp only [evalWord]
  refine Primrec.list_foldr
    (h := fun a (bx : (ℕ × Bool) × ℕ) => stepLetter (hk a) (ht a) bx.1 bx.2)
    pew px ?_
  apply Primrec₂.uncurry.mp
  dsimp only [Function.uncurry, stepLetter]
  have p_ab : Primrec (fun q : α × ((ℕ × Bool) × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
  have p_acc : Primrec (fun q : α × ((ℕ × Bool) × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.cond (Primrec.snd.comp p_ab)
    (primrec_applyGen (pk.comp Primrec.fst) (pt.comp Primrec.fst) (Primrec.fst.comp p_ab) p_acc)
    (primrec_invGen (pk.comp Primrec.fst) (pt.comp Primrec.fst) (Primrec.fst.comp p_ab) p_acc)

private def isPermTableB (n k : ℕ) (t : List ℕ) : Bool :=
  (List.range n).all (fun i =>
    (List.range k).all (fun y =>
      (List.range k).any (fun x => applyGen k t i x == y)))

private lemma primrec_isPermTableB {α : Type} [Primcodable α]
    {hn hk : α → ℕ} {ht : α → List ℕ}
    (pn : Primrec hn) (pk : Primrec hk) (pt : Primrec ht) :
    Primrec (fun a => isPermTableB (hn a) (hk a) (ht a)) := by
  dsimp only [isPermTableB]
  refine primrec_list_all (Primrec.list_range.comp pn) (Primrec₂.uncurry.mp ?_)
  refine primrec_list_all (Primrec.list_range.comp (pk.comp Primrec.fst)) (Primrec₂.uncurry.mp ?_)
  refine primrec_list_any
    (Primrec.list_range.comp (pk.comp (Primrec.fst.comp Primrec.fst))) (Primrec₂.uncurry.mp ?_)
  exact Primrec.beq.comp
    (primrec_applyGen
      (pk.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (pt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd)
    (Primrec.snd.comp Primrec.fst)

private def isIdWordB (k : ℕ) (t : List ℕ) (ew : List (ℕ × Bool)) : Bool :=
  (List.range k).all (fun x => evalWord k t ew x == x)

private lemma primrec_isIdWordB {α : Type} [Primcodable α]
    {hk : α → ℕ} {ht : α → List ℕ} {hew : α → List (ℕ × Bool)}
    (pk : Primrec hk) (pt : Primrec ht) (pew : Primrec hew) :
    Primrec (fun a => isIdWordB (hk a) (ht a) (hew a)) := by
  dsimp only [isIdWordB]
  refine primrec_list_all (Primrec.list_range.comp pk) (Primrec₂.uncurry.mp ?_)
  exact Primrec.beq.comp
    (primrec_evalWord (pk.comp Primrec.fst) (pt.comp Primrec.fst) (pew.comp Primrec.fst)
      Primrec.snd)
    Primrec.snd

private def testFn (B : ℕ) (p : ℕ × List (ℕ × Bool) × List (ℕ × Bool)) : Bool :=
  (List.range (B + 1)).all (fun k =>
    (wordsOfLen k (p.1 * k)).all (fun t =>
      (!(isPermTableB p.1 k t && isIdWordB k t p.2.1)) || isIdWordB k t p.2.2))

private lemma primrec_testFn : Primrec₂ testFn := by
  apply Primrec₂.uncurry.mp
  refine primrec_list_all
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) (Primrec₂.uncurry.mp ?_)
  have p_n1 : Primrec (fun q : (ℕ × (ℕ × List (ℕ × Bool) × List (ℕ × Bool))) × ℕ => q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  refine primrec_list_all
    (primrec_wordsOfLen.comp Primrec.snd (Primrec.nat_mul.comp p_n1 Primrec.snd))
    (Primrec₂.uncurry.mp ?_)
  have p_n : Primrec
      (fun q : ((ℕ × (ℕ × List (ℕ × Bool) × List (ℕ × Bool))) × ℕ) × List ℕ => q.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have p_r : Primrec
      (fun q : ((ℕ × (ℕ × List (ℕ × Bool) × List (ℕ × Bool))) × ℕ) × List ℕ => q.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have p_w : Primrec
      (fun q : ((ℕ × (ℕ × List (ℕ × Bool) × List (ℕ × Bool))) × ℕ) × List ℕ => q.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have p_k : Primrec
      (fun q : ((ℕ × (ℕ × List (ℕ × Bool) × List (ℕ × Bool))) × ℕ) × List ℕ => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have p_t : Primrec
      (fun q : ((ℕ × (ℕ × List (ℕ × Bool) × List (ℕ × Bool))) × ℕ) × List ℕ => q.2) :=
    Primrec.snd
  exact Primrec.or.comp
    (Primrec.not.comp
      (Primrec.and.comp (primrec_isPermTableB p_n p_k p_t) (primrec_isIdWordB p_k p_t p_r)))
    (primrec_isIdWordB p_k p_t p_w)

private lemma foldl_false {l : List ℕ} {p : ℕ → Bool}
    (h : ∀ x ∈ l, p x = false) (d : ℕ) :
    l.foldl (fun acc x => bif p x then x else acc) d = d := by
  induction l generalizing d with
  | nil => rfl
  | cons b bs ih =>
    have hb : p b = false := h b List.mem_cons_self
    simp only [List.foldl_cons, hb, Bool.cond_false]
    exact ih (fun x hx => h x (List.mem_cons_of_mem b hx)) d

private lemma foldl_pick {l : List ℕ} {p : ℕ → Bool} {a : ℕ}
    (hmem : a ∈ l) (hpa : p a = true) (huniq : ∀ x ∈ l, p x = true → x = a) (d : ℕ) :
    l.foldl (fun acc x => bif p x then x else acc) d = a := by
  induction l generalizing d with
  | nil => cases hmem
  | cons b bs ih =>
    simp only [List.foldl_cons]
    by_cases hab : a ∈ bs
    · exact ih hab (fun x hx hpx => huniq x (List.mem_cons_of_mem b hx) hpx) _
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [hpa, Bool.cond_true]
        apply foldl_false _ a
        intro x hx
        cases hpx : p x
        · rfl
        · exact False.elim (hab (huniq x (List.mem_cons_of_mem a hx) hpx ▸ hx))
      · exact False.elim (hab hmem')

private lemma invGen_eq {n k : ℕ} {t : List ℕ} {g : Fin n → Equiv.Perm (Fin k)}
    (hmatch : ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val = (g i x).val)
    (i : Fin n) (y : Fin k) :
    invGen k t i.val y.val = ((g i)⁻¹ y).val := by
  dsimp only [invGen]
  let a : Fin k := (g i)⁻¹ y
  apply foldl_pick (List.mem_range.mpr a.isLt)
  · rw [beq_iff_eq, hmatch i a]
    have hga : g i a = y := by
      dsimp only [a]
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    exact congrArg Fin.val hga
  · intro x hx hpx
    rw [List.mem_range] at hx
    rw [beq_iff_eq] at hpx
    have hval : (g i ⟨x, hx⟩).val = y.val := by rw [← hmatch i ⟨x, hx⟩, hpx]
    have hgx : g i ⟨x, hx⟩ = y := Fin.ext hval
    have hxa : (⟨x, hx⟩ : Fin k) = a := by
      dsimp only [a]
      rw [← hgx, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    exact congrArg Fin.val hxa

private lemma evalWord_eq {n k : ℕ} {t : List ℕ} {g : Fin n → Equiv.Perm (Fin k)}
    (hmatch : ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val = (g i x).val)
    (u : List (Fin n × Bool)) (x : Fin k) :
    evalWord k t (encodeWord u) x.val = (FreeGroup.lift g (FreeGroup.mk u) x).val := by
  induction u with
  | nil =>
    simp [evalWord, encodeWord, FreeGroup.lift_mk]
  | cons ab us ih =>
    rcases ab with ⟨i, b⟩
    have hlift : FreeGroup.lift g (FreeGroup.mk ((i, b) :: us)) =
        (cond b (g i) (g i)⁻¹) * FreeGroup.lift g (FreeGroup.mk us) := by
      simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons]
    simp only [encodeWord, List.map_cons, evalWord, List.foldr_cons]
    change stepLetter k t (i.val, b) (evalWord k t (encodeWord us) x.val) = _
    rw [ih, hlift, Equiv.Perm.mul_apply]
    let y : Fin k := FreeGroup.lift g (FreeGroup.mk us) x
    cases b
    · exact invGen_eq hmatch i y
    · exact hmatch i y

private lemma isIdWordB_iff {n k : ℕ} {t : List ℕ} {g : Fin n → Equiv.Perm (Fin k)}
    (hmatch : ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val = (g i x).val)
    (u : List (Fin n × Bool)) :
    isIdWordB k t (encodeWord u) = true ↔ FreeGroup.lift g (FreeGroup.mk u) = 1 := by
  simp only [isIdWordB, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    ext x
    have hx := h x.val x.isLt
    rw [evalWord_eq hmatch u x] at hx
    exact hx
  · intro h x hx
    have hev := evalWord_eq hmatch u ⟨x, hx⟩
    rw [h] at hev
    exact hev

private lemma exists_table_of_hom {n k : ℕ} (φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k)) :
    ∃ (t : List ℕ) (g : Fin n → Equiv.Perm (Fin k)),
      FreeGroup.lift g = φ ∧
      t ∈ wordsOfLen k (n * k) ∧
      isPermTableB n k t = true ∧
      ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val = (g i x).val := by
  let g : Fin n → Equiv.Perm (Fin k) := fun i => φ (FreeGroup.of i)
  have hlift : FreeGroup.lift g = φ := by
    apply FreeGroup.ext_hom
    intro i
    simp [g]
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨[], g, hlift, ?_, ?_, fun _ x => x.elim0⟩
    · rw [mem_wordsOfLen]
      simp
    · simp [isPermTableB]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    let entry : Fin (n * k) → ℕ := fun p =>
      (g ⟨p.val / k, (Nat.div_lt_iff_lt_mul hk).mpr p.isLt⟩
        ⟨p.val % k, Nat.mod_lt p.val hk⟩).val
    let t : List ℕ := List.ofFn entry
    have hmem : t ∈ wordsOfLen k (n * k) := by
      rw [mem_wordsOfLen]
      refine ⟨List.length_ofFn, ?_⟩
      intro z hz
      rw [List.mem_ofFn] at hz
      rcases hz with ⟨p, rfl⟩
      exact (g _ _).isLt
    have hmatch : ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val = (g i x).val := by
      intro i x
      have hidx : i.val * k + x.val < n * k := by
        have hi1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k i.isLt
        rw [Nat.add_one_mul] at hi1
        omega
      have hlen : i.val * k + x.val < t.length := by simpa [t, List.length_ofFn] using hidx
      dsimp only [applyGen]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      dsimp only [t, entry]
      rw [List.getElem_ofFn]
      have hdiv : (i.val * k + x.val) / k = i.val := by
        have hcomm : i.val * k + x.val = x.val + k * i.val := by ring
        rw [hcomm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt x.isLt, zero_add]
      have hmod : (i.val * k + x.val) % k = x.val := by
        have hcomm : i.val * k + x.val = x.val + k * i.val := by ring
        rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      apply congrArg Fin.val
      have hi_eq : (⟨(i.val * k + x.val) / k, (Nat.div_lt_iff_lt_mul hk).mpr hidx⟩ : Fin n) = i :=
        Fin.ext hdiv
      have hx_eq : (⟨(i.val * k + x.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = x :=
        Fin.ext hmod
      rw [hi_eq, hx_eq]
    have hperm : isPermTableB n k t = true := by
      simp only [isPermTableB, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      intro i hi y hy
      let x : Fin k := (g ⟨i, hi⟩)⁻¹ ⟨y, hy⟩
      refine ⟨x.val, x.isLt, ?_⟩
      rw [hmatch ⟨i, hi⟩ x]
      have hgx : g ⟨i, hi⟩ x = ⟨y, hy⟩ := by
        dsimp only [x]
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      exact congrArg Fin.val hgx
    exact ⟨t, g, hlift, hmem, hperm, hmatch⟩

private lemma exists_hom_of_table {n k : ℕ} {t : List ℕ}
    (ht : t ∈ wordsOfLen k (n * k)) (hperm : isPermTableB n k t = true) :
    ∃ g : Fin n → Equiv.Perm (Fin k),
      ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val = (g i x).val := by
  obtain ⟨hlen, hlt⟩ := mem_wordsOfLen.mp ht
  simp only [isPermTableB, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hperm
  have hval_lt : ∀ (i : Fin n) (x : Fin k), applyGen k t i.val x.val < k := by
    intro i x
    have hidx : i.val * k + x.val < t.length := by
      rw [hlen]
      have hi1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k i.isLt
      rw [Nat.add_one_mul] at hi1
      omega
    have heq : applyGen k t i.val x.val = t[i.val * k + x.val] := by
      dsimp only [applyGen]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [heq]
    exact hlt _ (List.getElem_mem hidx)
  let f : Fin n → Fin k → Fin k := fun i x => ⟨applyGen k t i.val x.val, hval_lt i x⟩
  have hbij : ∀ i : Fin n, Function.Bijective (f i) := by
    intro i
    have hsurj : Function.Surjective (f i) := by
      intro y
      obtain ⟨x, hx, hxy⟩ := hperm i.val i.isLt y.val y.isLt
      exact ⟨⟨x, hx⟩, Fin.ext hxy⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨fun i => Equiv.ofBijective (f i) (hbij i), ?_⟩
  intro i x
  rfl

private theorem h1_proof : OMA.R_mo_142062_R1.H1 := by
  refine ⟨testFn, primrec_testFn.to_comp, ?_⟩
  intro B n r w
  simp only [testFn, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro hall k hk φ hr
    obtain ⟨t, g, hlift, ht, hperm, hmatch⟩ := exists_table_of_hom φ
    have hr_id : isIdWordB k t (encodeWord r) = true :=
      (isIdWordB_iff hmatch r).mpr (hlift.symm ▸ hr)
    have hres := hall k hk t ht
    rcases hres with (hnp | hnr) | hw_id
    · rw [hperm] at hnp; cases hnp
    · rw [hr_id] at hnr; cases hnr
    · rw [← hlift]
      exact (isIdWordB_iff hmatch w).mp hw_id
  · intro hall k hk t ht
    by_cases hperm : isPermTableB n k t = true
    · by_cases hr_id : isIdWordB k t (encodeWord r) = true
      · right
        obtain ⟨g, hmatch⟩ := exists_hom_of_table ht hperm
        have hr : FreeGroup.lift g (FreeGroup.mk r) = 1 := (isIdWordB_iff hmatch r).mp hr_id
        have hw : FreeGroup.lift g (FreeGroup.mk w) = 1 := hall k hk (FreeGroup.lift g) hr
        exact (isIdWordB_iff hmatch w).mpr hw
      · left; right; exact Bool.eq_false_iff.mpr hr_id
    · left; left; exact Bool.eq_false_iff.mpr hperm

end OMA.P_mo_142062_R1_H1

theorem OMA.solution : OMA.R_mo_142062_R1.H1 :=
  OMA.P_mo_142062_R1_H1.h1_proof
