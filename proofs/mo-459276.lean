import OMAStatements.S_mo_459276
import Mathlib

/-! Proof for Left to Solve problem mo-459276. Each vector x is F applied to its dense rank
vector d, with F strictly increasing; the row of x is the chosen orbit representative of d
together with the residues of the jumps of F modulo k!/(size of the level set). -/

namespace OMA.S_mo_459276.Pf

open Finset

theorem oe_refl {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (x : Fin k → ℕ) : orbitEq G x x :=
  ⟨1, G.one_mem, fun _ => rfl⟩

theorem oe_symm {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) {x y : Fin k → ℕ}
    (h : orbitEq G x y) : orbitEq G y x := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g⁻¹, G.inv_mem hg, fun i => ?_⟩
  rw [h]
  simp

theorem oe_trans {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) {x y z : Fin k → ℕ}
    (h1 : orbitEq G x y) (h2 : orbitEq G y z) : orbitEq G x z := by
  obtain ⟨g, hg, h1⟩ := h1
  obtain ⟨h, hh, h2⟩ := h2
  refine ⟨g * h, G.mul_mem hg hh, fun i => ?_⟩
  rw [h2, h1]
  rfl

def oSetoid {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) : Setoid (Fin k → ℕ) where
  r := orbitEq G
  iseqv := ⟨oe_refl G, oe_symm G, oe_trans G⟩

noncomputable def rep {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (d : Fin k → ℕ) : Fin k → ℕ :=
  Quotient.out (Quotient.mk (oSetoid G) d)

theorem rep_oe {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (d : Fin k → ℕ) :
    orbitEq G d (rep G d) :=
  oe_symm G (Quotient.mk_out (s := oSetoid G) d)

theorem rep_eq {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) {d e : Fin k → ℕ}
    (h : orbitEq G d e) : rep G d = rep G e :=
  congrArg Quotient.out (Quotient.sound (s := oSetoid G) h)

def pd {k : ℕ} (d : Fin k → ℕ) : ℕ := (univ.image d).card

abbrev IsDense {k : ℕ} (d : Fin k → ℕ) : Prop := univ.image d = range (pd d)

def cnt {k : ℕ} (d : Fin k → ℕ) (l : ℕ) : ℕ := (univ.filter fun i => l ≤ d i).card

def wt {k : ℕ} (d : Fin k → ℕ) (l : ℕ) : ℕ := k.factorial / cnt d l

def qx {p : ℕ} (q : Fin p → ℕ) (l : ℕ) : ℕ := if h : l < p then q ⟨l, h⟩ else 0

def Fsum (a : ℕ → ℕ) (t : ℕ) : ℕ := ∑ l ∈ range (t + 1), (a l + if l = 0 then 0 else 1)

def mkRow {k : ℕ} (d : Fin k → ℕ) (r : ℕ → ℕ) : OrbitBlock k where
  dim := pd d
  base i := ∑ l ∈ range (d i + 1), (r l + if l = 0 then 0 else 1)
  direction l i := if (l : ℕ) ≤ d i then wt d l else 0

theorem pd_le {k : ℕ} (d : Fin k → ℕ) : pd d ≤ k := by
  unfold pd
  calc (univ.image d).card ≤ (univ : Finset (Fin k)).card := card_image_le
    _ = k := by simp

theorem dense_lt {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) (i : Fin k) : d i < pd d := by
  have : d i ∈ univ.image d := mem_image_of_mem d (mem_univ i)
  rw [hd, mem_range] at this
  exact this

theorem dense_surj {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) {l : ℕ} (hl : l < pd d) :
    ∃ i, d i = l := by
  have : l ∈ univ.image d := by rw [hd, mem_range]; exact hl
  simpa using this

theorem cnt_pos {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) {l : ℕ} (hl : l < pd d) :
    0 < cnt d l := by
  obtain ⟨i, hi⟩ := dense_surj hd hl
  unfold cnt
  apply card_pos.mpr
  exact ⟨i, by simp [hi]⟩

theorem cnt_le {k : ℕ} (d : Fin k → ℕ) (l : ℕ) : cnt d l ≤ k := by
  unfold cnt
  calc (univ.filter fun i => l ≤ d i).card ≤ (univ : Finset (Fin k)).card := card_filter_le _ _
    _ = k := by simp

theorem cnt_dvd {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) {l : ℕ} (hl : l < pd d) :
    cnt d l ∣ k.factorial :=
  Nat.dvd_factorial (cnt_pos hd hl) (cnt_le d l)

theorem wt_pos {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) {l : ℕ} (hl : l < pd d) :
    0 < wt d l := by
  unfold wt
  exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) (cnt_dvd hd hl)) (cnt_pos hd hl)

theorem dir_sum {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) (r : ℕ → ℕ) (l : Fin (mkRow d r).dim) :
    ∑ t, (mkRow d r).direction l t = k.factorial := by
  have hl : (l : ℕ) < pd d := l.2
  calc ∑ t, (mkRow d r).direction l t
        = ∑ t ∈ univ.filter (fun t => (l : ℕ) ≤ d t), wt d l := by
          rw [Finset.sum_filter]; rfl
    _ = cnt d l * wt d l := by rw [Finset.sum_const, smul_eq_mul]; rfl
    _ = k.factorial := Nat.mul_div_cancel' (cnt_dvd hd hl)

/-- Counting lemma: the number of addresses of a block at mass m. -/
theorem count_block {k : ℕ} (r : OrbitBlock k)
    (hr : ∀ j, ∑ t, r.direction j t = k.factorial) (m : ℕ) :
    Nat.card {q : Fin r.dim → ℕ // ∑ t, r.decode q t = m} = r.sizeAt m := by
  have hsum : ∀ q : Fin r.dim → ℕ,
      ∑ t, r.decode q t = (∑ t, r.base t) + k.factorial * ∑ j, q j := by
    intro q
    unfold OrbitBlock.decode
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, hr j, mul_comm]
  have hf : 0 < k.factorial := Nat.factorial_pos k
  unfold OrbitBlock.sizeAt
  simp only []
  split_ifs with hc
  · obtain ⟨hb, hdvd⟩ := hc
    have e : {q : Fin r.dim → ℕ // ∑ t, r.decode q t = m} ≃
        {q : Fin r.dim → ℕ // ∑ j, q j = (m - ∑ t, r.base t) / k.factorial} := by
      apply Equiv.subtypeEquivRight
      intro q
      rw [hsum q]
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.mul_div_cancel_left _ hf]
      constructor
      · intro h
        have : k.factorial * ∑ j, q j = k.factorial * c := by omega
        exact Nat.eq_of_mul_eq_mul_left hf this
      · intro h
        rw [h]
        omega
    rw [Nat.card_congr e, ← Nat.card_congr (Sym.equivNatSumOfFintype (Fin r.dim) _),
      Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨q, hq⟩
    apply hc
    rw [hsum q] at hq
    exact ⟨by omega, ⟨∑ j, q j, by omega⟩⟩

theorem Fsum_succ (a : ℕ → ℕ) (t : ℕ) : Fsum a (t + 1) = Fsum a t + a (t + 1) + 1 := by
  unfold Fsum
  rw [Finset.sum_range_succ _ (t + 1), if_neg (Nat.add_one_ne_zero t)]
  omega

theorem Fsum_zero (a : ℕ → ℕ) : Fsum a 0 = a 0 := by simp [Fsum]

theorem Fsum_strictMono (a : ℕ → ℕ) : StrictMono (Fsum a) :=
  strictMono_nat_of_lt_succ fun t => by rw [Fsum_succ]; omega

theorem Fsum_congr {a b : ℕ → ℕ} {t : ℕ} (h : ∀ l ≤ t, a l = b l) : Fsum a t = Fsum b t := by
  unfold Fsum
  apply Finset.sum_congr rfl
  intro l hl
  rw [h l (by rw [mem_range] at hl; omega)]

theorem Fsum_inj {a b : ℕ → ℕ} {p : ℕ} (h : ∀ t < p, Fsum a t = Fsum b t) :
    ∀ t < p, a t = b t := by
  intro t ht
  cases t with
  | zero => have := h 0 ht; rwa [Fsum_zero, Fsum_zero] at this
  | succ t =>
    have h1 := h (t + 1) ht
    have h0 := h t (by omega)
    rw [Fsum_succ, Fsum_succ] at h1
    omega

theorem divmod_unique {r1 r2 q1 q2 w : ℕ} (h1 : r1 < w) (h2 : r2 < w)
    (h : r1 + q1 * w = r2 + q2 * w) : r1 = r2 ∧ q1 = q2 := by
  have hw : 0 < w := by omega
  have e1 : (r1 + q1 * w) / w = q1 := by
    rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h1, zero_add]
  have e2 : (r2 + q2 * w) / w = q2 := by
    rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h2, zero_add]
  have hq : q1 = q2 := by
    calc q1 = (r1 + q1 * w) / w := e1.symm
      _ = (r2 + q2 * w) / w := by rw [h]
      _ = q2 := e2
  subst hq
  exact ⟨by omega, rfl⟩

/-- Decoding a row built from a dense vector d. -/
theorem decode_mkRow {k : ℕ} {d : Fin k → ℕ} (hd : IsDense d) (r : ℕ → ℕ)
    (q : Fin (mkRow d r).dim → ℕ) (i : Fin k) :
    (mkRow d r).decode q i = Fsum (fun l => r l + qx q l * wt d l) (d i) := by
  have hi : d i < pd d := dense_lt hd i
  have e1 : ∑ j : Fin (mkRow d r).dim, q j * (mkRow d r).direction j i
      = ∑ l ∈ range (pd d), (qx q l * if l ≤ d i then wt d l else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have : qx q j = q j := by unfold qx; rw [dif_pos j.2]
    show q j * (if (j : ℕ) ≤ d i then wt d j else 0) = qx q j * (if (j : ℕ) ≤ d i then wt d j else 0)
    rw [this]
  have e2 : range (d i + 1) = (range (pd d)).filter (fun l => l ≤ d i) := by
    ext l
    simp only [mem_range, mem_filter]
    omega
  have h2 : ∑ j : Fin (mkRow d r).dim, q j * (mkRow d r).direction j i
      = ∑ l ∈ range (d i + 1), qx q l * wt d l := by
    rw [e1, e2, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp
  show (∑ l ∈ range (d i + 1), (r l + if l = 0 then 0 else 1))
      + ∑ j : Fin (mkRow d r).dim, q j * (mkRow d r).direction j i
      = Fsum (fun l => r l + qx q l * wt d l) (d i)
  rw [h2, Fsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Two dense vectors composed with strictly increasing Fsum maps agree. -/
theorem key_unique {k : ℕ} {d e : Fin k → ℕ} (a b : ℕ → ℕ) (hd : IsDense d) (he : IsDense e)
    (h : ∀ i, Fsum a (d i) = Fsum b (e i)) : d = e ∧ ∀ t < pd d, Fsum a t = Fsum b t := by
  have hF := Fsum_strictMono a
  have hG := Fsum_strictMono b
  have V1 : univ.image (fun i => Fsum a (d i)) = (range (pd d)).image (Fsum a) := by
    have : univ.image (fun i => Fsum a (d i)) = (univ.image d).image (Fsum a) :=
      (Finset.image_image (s := univ) (f := d) (g := Fsum a)).symm
    rw [this, hd]
  have V2 : univ.image (fun i => Fsum a (d i)) = (range (pd e)).image (Fsum b) := by
    have : univ.image (fun i => Fsum a (d i)) = (univ.image e).image (Fsum b) := by
      rw [Finset.image_image]
      exact congrArg (fun f => univ.image f) (funext h)
    rw [this, he]
  have c1 : (univ.image (fun i => Fsum a (d i))).card = pd d := by
    rw [V1, card_image_of_injective _ hF.injective, card_range]
  have c2 : (univ.image (fun i => Fsum a (d i))).card = pd e := by
    rw [V2, card_image_of_injective _ hG.injective, card_range]
  have hpe : pd e = pd d := c2.symm.trans c1
  have hval : ∀ t < pd d, Fsum a t = Fsum b t := by
    intro t ht
    have u1 := Finset.orderEmbOfFin_unique c1 (f := fun s : Fin (pd d) => Fsum a s)
      (fun s => by rw [V1]; exact mem_image_of_mem _ (mem_range.mpr s.2))
      (hF.comp Fin.val_strictMono)
    have u2 := Finset.orderEmbOfFin_unique c1 (f := fun s : Fin (pd d) => Fsum b s)
      (fun s => by rw [V2]; exact mem_image_of_mem _ (mem_range.mpr (lt_of_lt_of_eq s.2 hpe.symm)))
      (hG.comp Fin.val_strictMono)
    exact congrFun (u1.trans u2.symm) ⟨t, ht⟩
  refine ⟨funext fun i => ?_, hval⟩
  have h1 : e i < pd d := lt_of_lt_of_eq (dense_lt he i) hpe
  apply hF.injective
  rw [h i, hval _ h1]

/-- Every vector is an Fsum map applied to a dense vector. -/
theorem exists_dense {k : ℕ} (x : Fin k → ℕ) :
    ∃ (d : Fin k → ℕ) (a : ℕ → ℕ), IsDense d ∧ ∀ i, x i = Fsum a (d i) := by
  classical
  let V : Finset ℕ := univ.image x
  let e : Fin V.card ≃o ↥V := V.orderIsoOfFin rfl
  let y : Fin k → ↥V := fun i => ⟨x i, mem_image_of_mem x (mem_univ i)⟩
  let d : Fin k → ℕ := fun i => (e.symm (y i)).val
  let v : ℕ → ℕ := fun t => if h : t < V.card then (e ⟨t, h⟩).val else 0
  have hv (t : ℕ) (h : t < V.card) : v t = (e ⟨t, h⟩).val := by
    simp only [v, dif_pos h]
  have hdlt (i : Fin k) : d i < V.card := (e.symm (y i)).isLt
  have hvd (i : Fin k) : v (d i) = x i := by
    rw [hv (d i) (hdlt i)]
    change (e (e.symm (y i))).val = x i
    simp only [e.apply_symm_apply]
    rfl
  have him : univ.image d = range V.card := by
    ext t
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact hdlt i
    · intro ht
      have hmem : (e ⟨t, ht⟩).val ∈ univ.image x := (e ⟨t, ht⟩).property
      obtain ⟨i, _, hi⟩ := mem_image.mp hmem
      have hy : y i = e ⟨t, ht⟩ := Subtype.ext hi
      refine ⟨i, ?_⟩
      change (e.symm (y i)).val = t
      rw [hy, e.symm_apply_apply]
  have hd : IsDense d := by
    have hp : pd d = V.card := by
      unfold pd
      rw [him, card_range]
    change univ.image d = range (pd d)
    rw [hp, him]
  let a : ℕ → ℕ := fun t => match t with
    | 0 => v 0
    | n + 1 => v (n + 1) - v n - 1
  have ha : ∀ t, t < V.card → Fsum a t = v t := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [Fsum_zero]
    | succ t ih =>
      intro ht
      have ht' : t < V.card := by omega
      have hinc : v t < v (t + 1) := by
        rw [hv t ht', hv (t + 1) ht]
        exact e.strictMono (show (⟨t, ht'⟩ : Fin V.card) < ⟨t + 1, ht⟩ from by
          change t < t + 1
          omega)
      rw [Fsum_succ, ih ht']
      change v t + (v (t + 1) - v t - 1) + 1 = v (t + 1)
      omega
  refine ⟨d, a, hd, fun i => ?_⟩
  rw [ha (d i) (hdlt i), hvd i]

theorem dense_comp {k : ℕ} {d d' : Fin k → ℕ} (hd : IsDense d) (g : Equiv.Perm (Fin k))
    (h : ∀ i, d' i = d (g i)) : IsDense d' ∧ pd d' = pd d := by
  have him : univ.image d' = univ.image d := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨g i, (h i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨g.symm j, by rw [h]; simp⟩
  have hp : pd d' = pd d := by unfold pd; rw [him]
  refine ⟨?_, hp⟩
  unfold IsDense
  rw [hp, him]
  exact hd

noncomputable def DS {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range k).filter (fun d => IsDense d ∧ rep G d = d)

theorem mem_DS {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (d : Fin k → ℕ) :
    d ∈ DS G ↔ IsDense d ∧ rep G d = d := by
  unfold DS
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [mem_range]
    exact lt_of_lt_of_le (dense_lt h.1 i) (pd_le d)

abbrev Idx {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) : Type :=
  Σ d : ↥(DS G), ((l : Fin (pd d.1)) → Fin (wt d.1 l))

def rr {k : ℕ} {G : Subgroup (Equiv.Perm (Fin k))} (t : Idx G) (l : ℕ) : ℕ :=
  if h : l < pd t.1.1 then (t.2 ⟨l, h⟩ : ℕ) else 0

noncomputable def rowOf {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (t : Idx G) : OrbitBlock k :=
  mkRow t.1.1 (rr t)

theorem rr_fin {k : ℕ} {G : Subgroup (Equiv.Perm (Fin k))} (t : Idx G) (l : Fin (pd t.1.1)) :
    rr t l = t.2 l := by
  unfold rr
  rw [dif_pos l.2]

theorem qx_fin {p : ℕ} (q : Fin p → ℕ) (l : Fin p) : qx q l = q l := by
  unfold qx
  rw [dif_pos l.2]

theorem qx_lt {p : ℕ} (q : Fin p → ℕ) {l : ℕ} (h : l < p) : qx q l = q ⟨l, h⟩ := by
  unfold qx
  rw [dif_pos h]

theorem decode_rowOf {k : ℕ} {G : Subgroup (Equiv.Perm (Fin k))} (t : Idx G)
    (q : Fin (rowOf G t).dim → ℕ) (i : Fin k) :
    (rowOf G t).decode q i = Fsum (fun l => rr t l + qx q l * wt t.1.1 l) (t.1.1 i) :=
  decode_mkRow ((mem_DS G t.1.1).mp t.1.2).1 (rr t) q i

theorem exist_idx {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (x : Fin k → ℕ) :
    ∃ c : Σ t : Idx G, (Fin (rowOf G t).dim → ℕ), orbitEq G x ((rowOf G c.1).decode c.2) := by
  obtain ⟨d, a, hd, hx⟩ := exists_dense x
  obtain ⟨g, hg, hgd⟩ := rep_oe G d
  obtain ⟨hd', -⟩ := dense_comp hd g hgd
  have hrep : rep G (rep G d) = rep G d := (rep_eq G (rep_oe G d)).symm
  have hmem : rep G d ∈ DS G := (mem_DS G _).mpr ⟨hd', hrep⟩
  let t : Idx G := ⟨⟨rep G d, hmem⟩,
    fun l => ⟨a l % wt (rep G d) l, Nat.mod_lt _ (wt_pos hd' l.2)⟩⟩
  let q : Fin (rowOf G t).dim → ℕ := fun l => a l / wt (rep G d) l
  refine ⟨⟨t, q⟩, g, hg, fun i => ?_⟩
  show (rowOf G t).decode q i = x (g i)
  rw [decode_rowOf, hx (g i), ← hgd i]
  apply Fsum_congr
  intro l hl
  have hlt : l < pd (rep G d) := lt_of_le_of_lt hl (dense_lt hd' i)
  have e1 : rr t l = a l % wt (rep G d) l := rr_fin t ⟨l, hlt⟩
  have e2 : qx q l = a l / wt (rep G d) l := qx_fin q ⟨l, hlt⟩
  rw [e1, e2]
  exact Nat.mod_add_div' (a l) (wt (rep G d) l)

theorem uniq_idx {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (x : Fin k → ℕ)
    (c1 c2 : Σ t : Idx G, (Fin (rowOf G t).dim → ℕ))
    (h1 : orbitEq G x ((rowOf G c1.1).decode c1.2))
    (h2 : orbitEq G x ((rowOf G c2.1).decode c2.2)) : c1 = c2 := by
  obtain ⟨⟨⟨d1, hd1⟩, r1⟩, q1⟩ := c1
  obtain ⟨⟨⟨d2, hd2⟩, r2⟩, q2⟩ := c2
  have m1 := (mem_DS G d1).mp hd1
  have m2 := (mem_DS G d2).mp hd2
  obtain ⟨g, hg, hy⟩ := oe_trans G (oe_symm G h1) h2
  simp only [decode_rowOf] at hy
  obtain ⟨hde, -⟩ := dense_comp m1.1 g (d' := fun i => d1 (g i)) (fun i => rfl)
  obtain ⟨hdd, hF⟩ := key_unique _ _ m2.1 hde hy
  have hoe : orbitEq G d1 d2 := ⟨g, hg, fun i => congrFun hdd i⟩
  have hd12 : d1 = d2 := by rw [← m1.2, ← m2.2]; exact rep_eq G hoe
  subst hd12
  have ha := Fsum_inj hF
  have key : ∀ l : Fin (pd d1), (r1 l : ℕ) = r2 l ∧ q1 l = q2 l := by
    intro l
    have := ha l l.2
    rw [rr_fin, rr_fin, qx_lt q2 l.2, qx_lt q1 l.2] at this
    obtain ⟨e1, e2⟩ := divmod_unique (r2 l).2 (r1 l).2 this
    exact ⟨e1.symm, e2.symm⟩
  have hr : r1 = r2 := funext fun l => Fin.ext (key l).1
  subst hr
  have hq : q1 = q2 := funext fun l => (key l).2
  subst hq
  rfl

theorem exu_idx {k : ℕ} (G : Subgroup (Equiv.Perm (Fin k))) (x : Fin k → ℕ) :
    ∃! c : Σ t : Idx G, (Fin (rowOf G t).dim → ℕ), orbitEq G x ((rowOf G c.1).decode c.2) := by
  obtain ⟨c, hc⟩ := exist_idx G x
  exact ⟨c, hc, fun c' hc' => uniq_idx G x c' c hc' hc⟩

end OMA.S_mo_459276.Pf

open OMA.S_mo_459276 OMA.S_mo_459276.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_459276.main := by
  intro k G
  let e : Fin (Fintype.card (Idx G)) ≃ Idx G := (Fintype.equivFin (Idx G)).symm
  refine ⟨Fintype.card (Idx G), fun i => rowOf G (e i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact pd_le _
  · intro i j
    exact dir_sum ((mem_DS G _).mp (e i).1.2).1 _ j
  · intro x
    exact (Equiv.sigmaCongrLeft e (β := fun t => Fin (rowOf G t).dim → ℕ)).existsUnique_congr_right.mpr
      (exu_idx G x)
  · intro i m
    exact count_block _ (fun j => dir_sum ((mem_DS G _).mp (e i).1.2).1 _ j) m
