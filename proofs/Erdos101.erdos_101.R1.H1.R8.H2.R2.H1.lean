import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2

/-! Group four-point secants by ordered coordinate strips. Enumerating each secant
from a marked point keeps its marked strip fixed within the chosen family. -/
open Finset
open scoped Classical

namespace OMA.MarkedSlabs

/-- A line whose marked points repeat a cell is determined by two points from
that cell.  Among the surviving lines choose a largest ordered signature. -/
theorem extract {P L C : Type*} [DecidableEq P] [DecidableEq L] [Fintype C]
    [DecidableEq C] (S : Finset P) (B : Finset L) (pt : L → Fin 4 → P)
    (cell : P → C) (join : P → P → L) (b : ℕ)
    (hpt : ∀ l ∈ B, ∀ i, pt l i ∈ S)
    (hjoin : ∀ l ∈ B, ∀ i j, i ≠ j → join (pt l i) (pt l j) = l)
    (hsize : ∀ x ∈ S, (S.filter (fun y => cell x = cell y)).card ≤ b)
    (hdense : S.card * b < B.card) :
    ∃ (σ : Fin 4 → C) (D : Finset L), Function.Injective σ ∧ D ⊆ B ∧
      (∀ l ∈ D, ∀ i, cell (pt l i) = σ i) ∧
      B.card ≤ S.card * b + Fintype.card C ^ 4 * D.card := by
  classical
  let sig (l : L) (i : Fin 4) := cell (pt l i)
  let R := B.filter (fun l => Function.Injective (sig l))
  let bad := B.filter (fun l => ¬Function.Injective (sig l))
  let hits (x : P) := (S.filter (fun y => cell x = cell y)).image (join x)
  have hbad : bad ⊆ S.biUnion hits := by
    intro l hl
    obtain ⟨hl,hn⟩ := mem_filter.mp hl
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨i,j,he,hn⟩ := hn
    exact mem_biUnion.mpr ⟨pt l i, hpt l hl i, mem_image.mpr
      ⟨pt l j, mem_filter.mpr ⟨hpt l hl j, he⟩, hjoin l hl i j hn⟩⟩
  have lost : bad.card ≤ S.card * b := calc
    _ ≤ _ := card_le_card hbad
    _ ≤ ∑ x ∈ S, (hits x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, b := sum_le_sum fun x hx => card_image_le.trans (hsize x hx)
    _ = _ := by simp
  have hpart : R.card + bad.card = B.card := card_filter_add_card_filter_not _
  have hR : R.Nonempty := card_pos.mp (by omega)
  let T := R.image sig
  let D (v : Fin 4 → C) := R.filter (fun l => sig l = v)
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image T (fun v => (D v).card) (hR.image sig)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hσ
  refine ⟨sig l, D (sig l), (mem_filter.mp hl).2,
    (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · intro x hx i
    exact congrFun (mem_filter.mp hx).2 i
  · have bound : R.card ≤ Fintype.card C ^ 4 * (D (sig l)).card := calc
      _ = (R.filter fun x => sig x ∈ T).card := by
        rw [filter_eq_self.mpr fun x hx => mem_image_of_mem _ hx]
      _ = ∑ v ∈ T, (D v).card := (sum_card_fiberwise_eq_card_filter R T sig).symm
      _ ≤ ∑ _v ∈ T, (D (sig l)).card := sum_le_sum fun v hv => hmax v hv
      _ = T.card * (D (sig l)).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ T)
    omega

/- Divide the sorted list of distinct coordinate values into consecutive
blocks. An interval of b ranks accounts for at most b·h points. -/
theorem coordinate_cells {P X : Type*} [DecidableEq P] [LinearOrder X]
    (S : Finset P) (coord : P → X) (cap b K : ℕ) (hb : 0 < b)
    (hK : S.card < K*b)
    (hcap : ∀ x, (S.filter (fun p => coord p = x)).card ≤ cap) :
    ∃ cell : P → Fin K,
      (∀ p ∈ S, ∀ q ∈ S, cell p < cell q → coord p < coord q) ∧
      (∀ p ∈ S, (S.filter (fun q => cell p = cell q)).card ≤ b*cap) := by
  classical
  let V := S.image coord
  let rank (p : P) := if hp : coord p ∈ V then
    ((V.orderIsoOfFin rfl).symm ⟨coord p,hp⟩).val else 0
  have hpos : 0 < K := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hK)
  have hrank (p : P) : rank p < K*b := by
    dsimp [rank]
    split
    · exact lt_trans (lt_of_lt_of_le (Fin.isLt _) (card_image_le (f := coord) (s := S))) hK
    · exact lt_of_le_of_lt (Nat.zero_le _) hK
  let cell (p : P) : Fin K := ⟨rank p / b, (Nat.div_lt_iff_lt_mul hb).mpr (hrank p)⟩
  have hr (p : P) (hp : p ∈ S) :
      rank p = ((V.orderIsoOfFin rfl).symm ⟨coord p,mem_image_of_mem _ hp⟩).val :=
    dif_pos (mem_image_of_mem _ hp)
  refine ⟨cell, ?_, ?_⟩
  · intro p hp q hq he
    have hrlt : rank p < rank q := by
      by_contra! hn
      exact he.not_ge (Nat.div_le_div_right hn)
    rw [hr p hp,hr q hq] at hrlt
    exact (V.orderIsoOfFin rfl).symm.strictMono.lt_iff_lt.mp hrlt
  · intro p hp
    let u := rank p / b
    let A := S.filter (fun q => cell p = cell q)
    let T := Ico (u*b) ((u+1)*b)
    have ht (q : P) (hq : q ∈ A) : rank q ∈ T := by
      have h : u = rank q / b := congrArg Fin.val (mem_filter.mp hq).2
      exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hb).mp h.le,
        (Nat.div_lt_iff_lt_mul hb).mp (by omega)⟩
    have hf (v : ℕ) : (A.filter (fun q => rank q = v)).card ≤ cap := by
      by_cases h : (A.filter (fun q => rank q = v)).Nonempty
      · obtain ⟨x,hx⟩ := h
        obtain ⟨hx,hrx⟩ := mem_filter.mp hx
        have hxS := (mem_filter.mp hx).1
        apply (card_le_card ?_).trans (hcap (coord x))
        intro y hy
        obtain ⟨hy,hry⟩ := mem_filter.mp hy
        have hyS := (mem_filter.mp hy).1
        refine mem_filter.mpr ⟨hyS, ?_⟩
        have he := hry.trans hrx.symm
        rw [hr y hyS, hr x hxS] at he
        exact congrArg Subtype.val ((V.orderIsoOfFin rfl).symm.injective (Fin.ext he))
      · simp [not_nonempty_iff_eq_empty.mp h]
    change A.card ≤ b*cap
    calc
      _ = (A.filter fun q => rank q ∈ T).card := by rw [filter_eq_self.mpr ht]
      _ = ∑ v ∈ T, (A.filter fun q => rank q = v).card :=
        (sum_card_fiberwise_eq_card_filter A T rank).symm
      _ ≤ ∑ _v ∈ T, cap := sum_le_sum fun v _ => hf v
      _ = b*cap := by simp [T, Nat.add_mul]

end OMA.MarkedSlabs

namespace OMA.MarkedSlabs

open EuclideanGeometry Finset
open scoped Classical

/-- The vertical-fiber argument also appears in the merged R7.H2.R1 reduction. -/
lemma vertical_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (x : ℝ) :
    (S.filter (fun p => p 0 = x)).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z,hZ,hn⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p 0 = x)).card)
  apply hS (Z : Set ℝ²) (coe_subset.mpr (hZ.trans (filter_subset _ _))) Z.finite_toSet
    (by simpa using hn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hx := (mem_filter.mp (hZ hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp [hx]

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1


lemma graph_param (a b : ℝ²) (hxne : b 0 - a 0 ≠ 0) :
    ∃ e : ℝ × ℝ, ∀ p : ℝ², p ∈ line[ℝ,a,b] ↔ p 1 = e.1 * p 0 + e.2 := by
    let m : ℝ := (b 1 - a 1) / (b 0 - a 0)
    let k : ℝ := a 1 - m * a 0
    refine ⟨(m, k), fun p => ?_⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    simp only [AffineMap.lineMap_apply_module]
    conv_lhs => congr; ext t; rw [eq_comm]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, k, m]
      field_simp [hxne]
      ring
    · intro hp
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      apply coords_eq
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hxne]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hm_def : (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) = m * (p 0 - a 0) := by
          dsimp [m]
          ring
        have hp_eq : p 1 = m * (p 0 - a 0) + a 1 := by
          dsimp [k] at hp
          linarith
        field_simp [hxne]
        dsimp [m] at hp_eq
        field_simp [hxne] at hp_eq
        linarith

end OMA.MarkedSlabs

open OMA.MarkedSlabs EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H1 := by
  intro η hη
  obtain ⟨K,hK⟩ := exists_nat_gt (16 / η)
  have hcoef : (16 : ℝ) < (K : ℝ)*η := (div_lt_iff₀ hη).mp hK
  have hK' : 0 < K := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hcoef
  have hk : (0 : ℝ) < K := by exact_mod_cast hK'
  refine ⟨η / (2*(K:ℝ)^4), by positivity, K, ?_⟩
  intro S T B hN hTS hnc hB hlines
  have hL L (hl : L ∈ B) := (hlines L hl).1
  have enum (L) (hl : L ∈ B) : ∃ f : Fin 4 → ℝ², Function.Injective f ∧
      (∀ i, f i ∈ S ∧ f i ∈ L) ∧ f 0 ∈ T := by
    let U := S.filter (fun p => p ∈ L)
    let e : U ≃ Fin 4 := Finset.equivFinOfCardEq (OMA.R_Erdos101_erdos_101_R1.four_points (hL L hl))
    obtain ⟨p,hp,hm⟩ := (hlines L hl).2
    let u : U := ⟨p, mem_filter.mpr ⟨hTS hp,hm⟩⟩
    let v := (Equiv.swap 0 (e u)).trans e.symm
    refine ⟨fun i => (v i).val, Subtype.val_injective.comp v.injective,
      fun i => mem_filter.mp (v i).property, ?_⟩
    simpa [v,u] using hp
  let pt L := if h : L ∈ B then (enum L h).choose else 0
  have spec L (hl : L ∈ B) : Function.Injective (pt L) ∧
      (∀ i, pt L i ∈ S ∧ pt L i ∈ L) ∧ pt L 0 ∈ T := by
    simpa only [pt,dif_pos hl] using (enum L hl).choose_spec
  have hp L (hl : L ∈ B) := (spec L hl).2.1
  have hi L (hl : L ∈ B) := (spec L hl).1
  let n := S.card
  let b := n / K + 1
  have hn : 0 < n := hK'.trans_le hN
  have hb : 0 < b := Nat.succ_pos _
  have hupper : n < K*b := (Nat.div_lt_iff_lt_mul hK').mp (Nat.lt_succ_self _)
    |> fun h => by simpa [b,Nat.mul_comm] using h
  have hkb : K*b ≤ 2*n := by
    have h1 := Nat.div_mul_le_self n K
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K]
    omega
  obtain ⟨cell,hord,hsize⟩ := coordinate_cells S (fun p => p 0) 4 b K hb hupper (vertical_cap S hnc)
  have hbn : (4:ℝ)*b ≤ η*n/2 := by
    have hkb' : (K:ℝ)*b ≤ 2*(n:ℝ) := by exact_mod_cast hkb
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left (a := (K:ℝ)) _ hk
    nlinarith [mul_lt_mul_of_pos_right hcoef hn']
  have hlost : (n:ℝ)*(b*4) ≤ η*(n:ℝ)^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hd : S.card*(b*4) < B.card := by
    have hpos : (0:ℝ) < η*(n:ℝ)^2 := by positivity
    change η*(n:ℝ)^2 ≤ _ at hB
    exact_mod_cast (show (n:ℝ)*(b*4) < B.card by linarith)
  obtain ⟨σ,D,hinj,hD,hs,ht⟩ := extract S B pt cell (fun p q => line[ℝ,p,q]) (b*4)
    (fun L hl i => (hp L hl i).1)
    (fun L hl i j hij => OMA.R_Erdos101_erdos_101_R1.line_through (hL L hl)
      (hp L hl i).2 (hp L hl j).2 ((hi L hl).ne hij)) hsize hd

  let π := Tuple.sort σ
  have mono : StrictMono (σ ∘ π) := (Tuple.monotone_sort σ).strictMono_of_injective
    (hinj.comp π.injective)
  let W (i : Fin 4) := D.image (fun L => pt L (π i))
  have order : ∀ i k, i < k → ∀ p ∈ W i, ∀ q ∈ W k, p 0 < q 0 := by
    intro i k hik p hpi q hqk
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hpi
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hqk
    exact hord _ (hp L (hD hl) _).1 _ (hp M (hD hm) _).1
      (by rw [hs L hl, hs M hm]; exact mono hik)
  have param (L) (hl : L ∈ D) : ∃ e : ℝ × ℝ, ∀ p : ℝ², p ∈ L ↔ p 1 = e.1*p 0+e.2 := by
    let a := pt L (π 0)
    let c := pt L (π 1)
    have hx : a 0 < c 0 := order 0 1 (by decide) _ (mem_image_of_mem _ hl) _ (mem_image_of_mem _ hl)
    have he := OMA.R_Erdos101_erdos_101_R1.line_through (hL L (hD hl))
      (hp L (hD hl) (π 0)).2 (hp L (hD hl) (π 1)).2
      ((hi L (hD hl)).ne (π.injective.ne (by decide : (0 : Fin 4) ≠ 1)))
    rw [← he]
    exact graph_param a c (sub_ne_zero.mpr hx.ne')
  let code L := if h : L ∈ D then (param L h).choose else 0
  have hc L (hl : L ∈ D) p : p ∈ L ↔ p 1 = (code L).1*p 0+(code L).2 := by
    simpa only [code,dif_pos hl] using (param L hl).choose_spec p
  refine ⟨W, π.symm 0, D.image code, ?_, ?_, order, ?_, ?_⟩
  · intro i p h
    obtain ⟨L,hl,rfl⟩ := mem_image.mp h
    exact (hp L (hD hl) _).1
  · intro p h
    obtain ⟨L,hl,rfl⟩ := mem_image.mp h
    simpa using (spec L (hD hl)).2.2
  · rw [card_image_of_injOn]
    · simp only [Fintype.card_fin] at ht
      have hh : (B.card:ℝ) ≤ (n:ℝ)*(b*4)+(K:ℝ)^4*D.card := by exact_mod_cast ht
      change η*(n:ℝ)^2 ≤ _ at hB
      change η / (2*(K:ℝ)^4) * (n:ℝ)^2 ≤ _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · intro L hl M hm he
      ext p
      rw [hc L hl, hc M hm, he]
  · intro e he i
    obtain ⟨L,hl,rfl⟩ := mem_image.mp he
    exact ⟨_, mem_image_of_mem _ hl, (hc L hl _).mp (hp L (hD hl) (π i)).2⟩
