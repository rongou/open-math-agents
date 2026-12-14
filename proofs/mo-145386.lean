import OMAStatements.S_mo_145386
import Mathlib

section
open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal
namespace Astra145386

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := Sym2 (Fin n)

theorem cylinder (n : ℕ) (p : unitInterval) (s : Finset (Edge n)) :
    SimpleGraph.binomialRandom (Fin n) p {G | ∀ e ∈ s, e ∈ G.edgeSet} ≤
    (unitInterval.toNNReal p : ℝ≥0∞)^s.card := by
  classical
  rw [SimpleGraph.binomialRandom_apply]
  let μ (e : Edge n) : Measure Prop := unitInterval.toNNReal p • .dirac (¬ e.IsDiag) +
    unitInterval.toNNReal (unitInterval.symm p) • .dirac False
  let b (_ : Edge n) : Set Prop := {True}
  have hs : (fun G : Graph n => fun e => e ∈ G.edgeSet) '' {G | ∀ e ∈ s, e ∈ G.edgeSet} ⊆
      Set.pi (s : Set (Edge n)) b := by
    rintro _ ⟨G,hG,rfl⟩ e he
    exact propext ⟨fun _ => trivial,fun _ => hG e he⟩
  have hle (e : Edge n) : μ e (b e) ≤ (unitInterval.toNNReal p : ℝ≥0∞) := by
    by_cases he : e.IsDiag <;> simp [μ,b,he,Measure.add_apply,Measure.smul_apply]
  calc
    _ ≤ Measure.infinitePi μ (Set.pi (s : Set (Edge n)) b) := measure_mono hs
    _ = ∏ e ∈ s, μ e (b e) := Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)
    _ ≤ ∏ _e ∈ s, (unitInterval.toNNReal p : ℝ≥0∞) := Finset.prod_le_prod' (fun i _ => hle i)
    _ = _ := by simp

def many {n : ℕ} (E : Finset (Edge n)) (k : ℕ) : Set (Graph n) :=
  ⋃ s ∈ E.powersetCard k, {G | ∀ e ∈ s, e ∈ G.edgeSet}

theorem many_bound {n : ℕ} (p : unitInterval) (E : Finset (Edge n)) (k : ℕ) :
    SimpleGraph.binomialRandom (Fin n) p (many E k) ≤ E.card.choose k * (unitInterval.toNNReal p : ℝ≥0∞)^k := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  calc
    _ ≤ ∑ s ∈ E.powersetCard k, μ {G | ∀ e ∈ s, e ∈ G.edgeSet} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ E.powersetCard k, (unitInterval.toNNReal p : ℝ≥0∞)^k := by
      apply Finset.sum_le_sum
      intro s hs
      simpa [Finset.mem_powersetCard.mp hs |>.2] using cylinder n p s
    _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul]

theorem family_bound {n : ℕ} (p : unitInterval) {ι : Type*} [Fintype ι] (E : ι → Finset (Edge n))
    (m k : ℕ) : SimpleGraph.binomialRandom (Fin n) p (⋃ i : ι, if (E i).card ≤ m then many (E i) k else ∅) ≤
    Fintype.card ι * (m.choose k : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞)^k := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  calc
    _ ≤ ∑ i : ι, μ (if (E i).card ≤ m then many (E i) k else ∅) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, (m.choose k : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞)^k := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hm
      · exact (many_bound p (E i) k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose k hm)) (by positivity))
      · simp
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end Astra145386
end

section
open MeasureTheory unitInterval
open scoped ENNReal
namespace Astra145386

def rootFour (n : ℕ) := n.sqrt.sqrt

theorem le_rootFour_iff (k n : ℕ) : k ≤ rootFour n ↔ k^4 ≤ n := by
  rw [rootFour,Nat.le_sqrt',Nat.le_sqrt',←pow_mul]

theorem choices_small (n b : ℕ) (hn : 4*1024^4 ≤ n) (hb : b^4 ≤ n) :
    (2:ℝ)^n * n^n * ((n*b).choose (4*n) : ℝ) * (1024 / n : ℝ)^(4*n) ≤ (1/2 : ℝ)^n := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (4:ℝ)*1024^4 ≤ n := by exact_mod_cast hn
  have hb1 : (b:ℝ)^4 ≤ n := by exact_mod_cast hb
  have hfNat : n^(3*n) ≤ (4*n).factorial := by
    have h := @Nat.factorial_mul_pow_le_factorial n (3*n)
    calc
      _ ≤ (n+1)^(3*n) := Nat.pow_le_pow_left (by omega) _
      _ ≤ n.factorial * (n+1)^(3*n) := Nat.le_mul_of_pos_left _ n.factorial_pos
      _ ≤ _ := by simpa only [show n+3*n=4*n by omega] using h
  have hf : (n:ℝ)^(3*n) ≤ (4*n).factorial := by exact_mod_cast hfNat
  have hc : ((n*b).choose (4*n) : ℝ) ≤ ((n:ℝ)*b)^(4*n)/n^(3*n) :=
    (Nat.choose_le_pow_div (α:=ℝ) (4*n) (n*b)).trans (by
       push_cast
       exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf)
  have hbase : 2 * (1024:ℝ)^4 * (b:ℝ)^4 / (n:ℝ)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2*(1024:ℝ)^4*n := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hn0.le]
  calc
    _ ≤ (2:ℝ)^n * n^n * (((n:ℝ)*b)^(4*n)/n^(3*n)) * (1024 / n : ℝ)^(4*n) := by gcongr
    _ = (2 * (1024:ℝ)^4 * (b:ℝ)^4 / (n:ℝ)^2)^n := by
      simp only [div_pow,mul_pow,pow_mul]
      field_simp [hn0.ne']
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase n

theorem union_mask_bound {n : ℕ} (p : unitInterval) (hp : (p:ℝ) = 1024 / (n:ℝ))
    (hn : 4*1024^4 ≤ n) (E : Finset (Fin n) × (Fin n → Fin n) → Finset (Edge n)) :
    SimpleGraph.binomialRandom (Fin n) p
      (⋃ i, if (E i).card ≤ n*rootFour n then many (E i) (4*n) else ∅) ≤ ENNReal.ofReal ((1/2 : ℝ)^n) := by
  refine (family_bound p E (n*rootFour n) (4*n)).trans ?_
  have hc := choices_small n (rootFour n) hn ((le_rootFour_iff _ _).mp le_rfl)
  have ht := ENNReal.ofReal_le_ofReal hc
  simpa [Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,Fintype.card_fin,
    ENNReal.ofReal_mul, ENNReal.ofReal_pow, ←hp, ENNReal.ofReal_pow p.2.1,
    ENNReal.ofReal_eq_coe_nnreal p.2.1, unitInterval.toNNReal, NNReal.mk, mul_assoc] using ht

end Astra145386
end

section
open OMA.S_mo_145386 SimpleGraph Classical
namespace Astra145386
noncomputable section
variable {n : ℕ}

def reach (G : SimpleGraph (Fin n)) : ℕ → Fin n → Finset (Fin n)
  | 0,x => {x}
  | r+1,x => (insert x (G.neighborFinset x)).biUnion (reach G r)

def degreeBound (G : SimpleGraph (Fin n)) (D : ℕ) : Prop := ∀ x,G.degree x≤D

theorem reach_self (G : SimpleGraph (Fin n)) (r : ℕ) (x : Fin n) : x∈reach G r x := by
  induction r with
  | zero => simp [reach]
  | succ r ih => exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_insert_self ..,ih⟩

theorem in_reach {G : SimpleGraph (Fin n)} (r : ℕ) {x y : Fin n} (w : G.Walk x y) (hw : w.length≤r) :
    y∈reach G r x := by
  induction r generalizing x y with
  | zero =>
    cases w with
    | nil => exact reach_self .. 
    | cons h w => simp at hw
  | succ r ih =>
    cases w with
    | nil => exact reach_self ..
    | @cons x z y hx w =>
      refine Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_of_mem ((G.mem_neighborFinset x z).mpr hx),ih w ?_⟩
      simp at hw; omega

theorem reach_card {G : SimpleGraph (Fin n)} {D : ℕ} (h : degreeBound G D) (r : ℕ) (x : Fin n) :
    (reach G r x).card≤(D+1)^r := by
  induction r generalizing x with
  | zero => simp [reach]
  | succ r ih =>
    have hle : (insert x (G.neighborFinset x)).card≤D+1 :=
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ (h x))
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun y _=>ih y)).trans
      (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hle)

theorem component_reach {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent) (x y : A.supp) {r : ℕ}
    (h : (G.induce A.supp).dist x y≤r) : y.val∈reach G r x.val := by
  obtain ⟨w,hw⟩:=A.connected_toSimpleGraph.exists_walk_length_eq_dist x y
  exact in_reach r (w.map A.toSimpleGraph_hom) ((w.length_map A.toSimpleGraph_hom).le.trans (hw.le.trans h))

def fiber (s : Finset (Fin n)) (f : Fin n→Fin n) (y : Fin n) := s.filter (fun x=>f x=y)

def allowed (H : SimpleGraph (Fin n)) (s : Finset (Fin n)) (f : Fin n→Fin n) (R : ℕ) : Finset (Sym2 (Fin n)) :=
  s.biUnion (fun x=>((reach H R (f x)).biUnion (fiber s f)).image (fun z=>s(x,z)))

theorem allowed_card {H : SimpleGraph (Fin n)} {D : ℕ} (hH : degreeBound H D) (s : Finset (Fin n))
    (f : Fin n→Fin n) {M : ℕ} (hM : ∀ y,(fiber s f y).card≤M) (R : ℕ) :
    (allowed H s f R).card≤n * ((D+1)^R*M) := by
  have hh (x : Fin n) : ((reach H R (f x)).biUnion (fiber s f)).card≤(D+1)^R*M :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun y _=>hM y)).trans (Nat.mul_le_mul_right _ (reach_card hH R (f x)))
  apply (Finset.card_biUnion_le_card_mul s _ _ (fun x _=>Finset.card_image_le.trans (hh x))).trans
  exact Nat.mul_le_mul_right _ (by simpa using s.card_le_univ)

def extendMap {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    (f : A.supp→B.supp) (x : Fin n) : Fin n := if h : x∈A.supp then (f ⟨x,h⟩).val else x

theorem ext_at {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    (f : A.supp→B.supp) (x : A.supp) : extendMap f x.val=(f x).val := by simp [extendMap,x.property]

theorem fiber_radius {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    {C L : ℝ} {f : A.supp→B.supp} (hC : 1≤C) (hb : HasDistanceBounds A B C L f) {x y : A.supp}
    (h : f x=f y) : (G.induce A.supp).dist x y≤⌈C*L⌉₊ := by
  have hlo:=(hb x y).1
  rw [h,SimpleGraph.dist_self,Nat.cast_zero] at hlo
  have hd : ((G.induce A.supp).dist x y : ℝ)/C≤L := by
    rw [div_eq_mul_inv]; rwa [one_div,mul_comm,sub_nonpos] at hlo
  have hreal:= (div_le_iff₀ (by linarith : 0<C)).mp hd
  exact Nat.cast_le.mp ((hreal.trans_eq (mul_comm L C)).trans (Nat.le_ceil _))

theorem fiber_bound {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    {C L : ℝ} {f : A.supp→B.supp} {D : ℕ} (hG : degreeBound G D) (hC : 1≤C)
    (hb : HasDistanceBounds A B C L f) (z : Fin n) :
    (fiber A.supp.toFinset (extendMap f) z).card≤(D+1)^⌈C*L⌉₊ := by
  let F:=fiber A.supp.toFinset (extendMap f) z
  by_cases h : F.Nonempty
  · obtain ⟨x,hx⟩:=h
    have hx':=Finset.mem_filter.mp hx
    let u : A.supp:=⟨x,Set.mem_toFinset.mp hx'.1⟩
    apply (Finset.card_le_card (t:=reach G ⌈C*L⌉₊ x) ?_).trans (reach_card hG _ _)
    intro y hy
    have hy':=Finset.mem_filter.mp hy
    let v : A.supp:=⟨y,Set.mem_toFinset.mp hy'.1⟩
    have he : f u=f v := Subtype.ext ((ext_at f u).symm.trans (hx'.2.trans (hy'.2.symm.trans (ext_at f v))))
    exact component_reach A u v (fiber_radius hC hb he)
  · change F.card≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact Nat.zero_le _

theorem edge_allowed {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    {C L : ℝ} {f : A.supp→B.supp} (hb : HasDistanceBounds A B C L f) {x y : Fin n}
    (hx : x∈A.supp) (he : G.Adj x y) : s(x,y)∈allowed H A.supp.toFinset (extendMap f) ⌈C+L⌉₊ := by
  let u : A.supp:=⟨x,hx⟩
  let v : A.supp:=⟨y,A.mem_supp_of_adj_mem_supp hx he⟩
  have hD : (G.induce A.supp).dist u v=1 := SimpleGraph.dist_eq_one_iff_adj.mpr he
  have hhi:=(hb u v).2
  rw [hD,Nat.cast_one,mul_one] at hhi
  have hb' := component_reach B (f u) (f v) (Nat.cast_le.mp (hhi.trans (Nat.le_ceil _)))
  refine Finset.mem_biUnion.mpr ⟨x,Set.mem_toFinset.mpr hx,Finset.mem_image.mpr ⟨y,?_,rfl⟩⟩
  refine Finset.mem_biUnion.mpr ⟨(f v).val,?_,Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr v.property,ext_at f v⟩⟩
  change (f v).val∈reach H ⌈C+L⌉₊ (extendMap f u.val)
  rw [ext_at]; exact hb'
end
end Astra145386
end

section
open OMA.S_mo_145386 SimpleGraph Classical
namespace Astra145386
noncomputable section
variable {n : ℕ}

def sliceEdges (G : SimpleGraph (Fin n)) (s t : Finset (Fin n)) :=
  G.edgeSet.toFinite.toFinset ∩ (s ×ˢ t).image (fun ab => s(ab.1,ab.2))

theorem slice_unpack {G : SimpleGraph (Fin n)} {s t : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e∈sliceEdges G s t) : ∃ x∈s,∃ y∈t, G.Adj x y ∧ e=s(x,y) := by
  obtain ⟨he,hm⟩:=Finset.mem_inter.mp h
  obtain ⟨⟨x,y⟩,hxy,rfl⟩:=Finset.mem_image.mp hm
  have hg : s(x,y)∈G.edgeSet := (Set.Finite.mem_toFinset G.edgeSet.toFinite).mp he
  exact ⟨x,(Finset.mem_product.mp hxy).1,y,(Finset.mem_product.mp hxy).2,hg,rfl⟩

def quarterDense (G : SimpleGraph (Fin n)) :=
  ∀ s t : Finset (Fin n),s.card=n/4 → t.card=n/4 → Disjoint s t → 4*n≤(sliceEdges G s t).card

def saturated (G : SimpleGraph (Fin n)) (u : Finset (Fin n)) :=
  ∀ x∈u,∀ y,G.Adj x y → y∈u

theorem saturated_union {G : SimpleGraph (Fin n)} {u v : Finset (Fin n)}
    (hu : saturated G u) (hv : saturated G v) : saturated G (u∪v) := by
  intro x hx y he
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (fun h=>hu x h y he) (fun h=>hv x h y he))

theorem component_saturated {G : SimpleGraph (Fin n)} (A : G.ConnectedComponent) : saturated G A.supp.toFinset :=
  fun _ hx _ h => Set.mem_toFinset.mpr (A.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hx) h)

theorem no_saturated_cut {G : SimpleGraph (Fin n)} (hn : 4≤n) (hg : quarterDense G)
    (u : Finset (Fin n)) (hu : saturated G u) (h1 : n/4≤u.card) (h2 : u.card≤n-n/4) : False := by
  obtain ⟨s,hs,hsc⟩:=Finset.exists_subset_card_eq h1
  obtain ⟨t,ht,htc⟩:=Finset.exists_subset_card_eq (s:=uᶜ) (show n/4≤uᶜ.card by
    rw [Finset.card_compl,Fintype.card_fin]; omega)
  have hd:=hg s t hsc htc (Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (ht hy)) (hs hx))
  have hh : (sliceEdges G s t).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e,he⟩:=hh
  obtain ⟨x,hx,y,hy,hxy,_⟩:=slice_unpack he
  exact Finset.mem_compl.mp (ht hy) (hu x (hs hx) y hxy)

theorem largest_half {G : SimpleGraph (Fin n)} (hn : 4≤n) (hg : quarterDense G) (A : G.ConnectedComponent)
    (hA : IsUniqueLargest A) : 2*(n/4)≤A.supp.toFinset.card := by
  by_contra! hsmall
  have hall (B : G.ConnectedComponent) : B.supp.toFinset.card<2*(n/4) := by
    by_cases h : B=A
    · simpa [h] using hsmall
    · exact lt_trans (by simpa only [←Set.ncard_eq_toFinset_card'] using hA B h) hsmall
  let pool:=(Finset.univ : Finset (Finset (Fin n))).filter (fun u => saturated G u ∧ u.card≤n-n/4)
  have hpool : pool.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [saturated]⟩⟩
  obtain ⟨u,hu,hmax⟩:=pool.exists_max_image Finset.card hpool
  have H:= (Finset.mem_filter.mp hu).2
  apply no_saturated_cut hn hg u H.1 _ H.2
  by_contra! h
  obtain ⟨x,_,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:=u) (t:=Finset.univ) (by simpa using (show u.card<n by omega))
  let B:=G.connectedComponentMk x
  let v:=B.supp.toFinset
  have hv : x∈v := Set.mem_toFinset.mpr rfl
  have hsum := Finset.card_union_le u v
  have hb : v.card<2*(n/4):=hall B
  have huv : u∪v∈pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _,saturated_union H.1 (component_saturated B),by omega⟩
  have hlt:=Finset.card_lt_card (show u ⊂ u∪v from Finset.ssubset_iff_of_subset (Finset.subset_union_left ..) |>.mpr
    ⟨x,Finset.mem_union_right _ hv,hx⟩)
  exact (hmax _ huv).not_gt hlt

theorem quarter_edge_witness {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    (hn : 4≤n) (hg : quarterDense G) (hA : IsUniqueLargest A)
    {C L : ℝ} {f : A.supp→B.supp} (hb : HasDistanceBounds A B C L f) :
    ∃ E' ⊆ allowed H A.supp.toFinset (extendMap f) ⌈C+L⌉₊,
      E'.card=4*n ∧ ∀ e∈E',e∈G.edgeSet := by
  have hl:=largest_half hn hg A hA
  obtain ⟨s,hsub,hs⟩:=Finset.exists_subset_card_eq (s:=A.supp.toFinset) (show n/4≤A.supp.toFinset.card by omega)
  obtain ⟨t,hsub',ht⟩:=Finset.exists_subset_card_eq (s:=A.supp.toFinset\s)
    (show n/4≤(A.supp.toFinset\s).card by rw [Finset.card_sdiff_of_subset hsub,hs]; omega)
  have hdis : Disjoint s t := Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp (hsub' hy)).2 hx)
  obtain ⟨E',hE,hcard⟩:=Finset.exists_subset_card_eq (hg s t hs ht hdis)
  refine ⟨E',?_,hcard,?_⟩
  · intro e he
    obtain ⟨x,hx,y,_,hxy,rfl⟩:=slice_unpack (hE he)
    exact edge_allowed hb (Set.mem_toFinset.mp (hsub hx)) hxy
  · intro e he
    exact (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp (hE he)).1

theorem comparison_card {G H : SimpleGraph (Fin n)} {A : G.ConnectedComponent} {B : H.ConnectedComponent}
    {D : ℕ} (hG : degreeBound G D) (hH : degreeBound H D) {C L : ℝ} (hC : 1≤C) {f : A.supp→B.supp}
    (hb : HasDistanceBounds A B C L f) :
    (allowed H A.supp.toFinset (extendMap f) ⌈C+L⌉₊).card≤n*(D+1)^(⌈C*L⌉₊+⌈C+L⌉₊) := by
  simpa [pow_add,mul_comm] using allowed_card hH _ _ (fiber_bound hG hC hb) ⌈C+L⌉₊

end
end Astra145386
end

section
open MeasureTheory Filter OMA.S_mo_145386 Classical
open scoped ENNReal
namespace Astra145386
noncomputable section

def degreeGood {n : ℕ} (R : ℕ) (G : Graph n) : Prop := ∀ x : Fin n, (G.degree x+1)^(4*R) ≤ n

theorem degree_control {n R : ℕ} (hn : 0<n) {G H : Graph n} (hG : degreeGood R G) (hH : degreeGood R H) :
    ∃ d : ℕ, degreeBound G d ∧ degreeBound H d ∧ (d+1)^(4*R) ≤ n := by
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,by simp⟩
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_max_image (fun z => G.degree z) ne
  obtain ⟨y,_,hy⟩ := Finset.univ.exists_max_image (fun z => H.degree z) ne
  refine ⟨max (G.degree x) (H.degree y), fun z => (hx z (by simp)).trans (le_max_left _ _),
    fun z => (hy z (by simp)).trans (le_max_right _ _),?_⟩
  rcases le_total (G.degree x) (H.degree y) with h | h
  · simpa [max_eq_right h] using hH y
  · simpa [max_eq_left h] using hG x

def candidate {n : ℕ} (C L : ℝ) (H : Graph n) : Set (Graph n) :=
  ⋃ i : Finset (Fin n) × (Fin n → Fin n), if (allowed H i.1 i.2 ⌈C+L⌉₊).card ≤ n*rootFour n
    then many (allowed H i.1 i.2 ⌈C+L⌉₊) (4*n) else ∅

theorem good_comparison {n : ℕ} (hn : 4 ≤ n) {G H : Graph n} {C L : ℝ} (hc : 1 ≤ C)
    (hg : quarterDense G) (dG : degreeGood (⌈C*L⌉₊+⌈C+L⌉₊) G)
    (dH : degreeGood (⌈C*L⌉₊+⌈C+L⌉₊) H)
    (he : (G,H) ∈ giantComparisonEvent n C L) : G ∈ candidate C L H := by
  obtain ⟨A,B,hA,_,f,_,hf,_⟩ := he
  obtain ⟨d,hd,hh,hr⟩ := degree_control (by omega) dG dH
  let r := ⌈C*L⌉₊+⌈C+L⌉₊
  have root : (d+1)^r ≤ rootFour n := (le_rootFour_iff _ _).mpr (by
    rw [←pow_mul,Nat.mul_comm r 4]
    exact hr)
  have Hcard := (comparison_card hd hh hc hf).trans (Nat.mul_le_mul_left n root)
  obtain ⟨E,hsub,hsize,hEdges⟩ := quarter_edge_witness hn hg hA hf
  apply Set.mem_iUnion.mpr
  refine ⟨(A.supp.toFinset,extendMap f),?_⟩
  change G ∈ if (allowed H A.supp.toFinset (extendMap f) ⌈C+L⌉₊).card ≤ n*rootFour n then _ else _
  rw [if_pos Hcard]
  exact Set.mem_iUnion.mpr ⟨E,Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub,hsize⟩,hEdges⟩⟩

theorem comparison_bound {n : ℕ} (hn : 4*1024^4 ≤ n) {C L : ℝ} (hc : 1 ≤ C)
    (p : unitInterval) (hp : (p:ℝ)=1024/(n:ℝ)) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let R := ⌈C*L⌉₊+⌈C+L⌉₊
    (μ.prod μ) (giantComparisonEvent n C L) ≤
      μ {G | ¬ quarterDense G} + μ {G | ¬degreeGood R G} + μ {G | ¬degreeGood R G} + ENNReal.ofReal ((1/2:ℝ)^n) := by
  intro μ R
  letI : MeasurableSingletonClass (Graph n) := ⟨fun G => by
    have h := (SimpleGraph.measurable_edgeSet (V := Fin n)) (measurableSet_singleton G.edgeSet)
    have e : SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Edge n))) = {G} := by
      ext G'
      exact SimpleGraph.edgeSet_injective.eq_iff
    exact e ▸ h⟩
  let A := {G : Graph n | ¬quarterDense G}
  let B := {G : Graph n | ¬degreeGood R G}
  let V := {p' : Graph n × Graph n | p'.1 ∈ candidate C L p'.2}
  have hs : giantComparisonEvent n C L ⊆ ((A ×ˢ Set.univ) ∪ (B ×ˢ Set.univ)) ∪ (Set.univ ×ˢ B) ∪ V := by
    rintro ⟨G,H⟩ he
    by_cases h1 : quarterDense G
    · by_cases h2 : degreeGood R G
      · by_cases h3 : degreeGood R H
        · exact Or.inr (good_comparison (by omega) hc h1 h2 h3 he)
        · exact Or.inl (Or.inr ⟨trivial,h3⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h2,trivial⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨h1,trivial⟩))
  have hm : (μ.prod μ) V ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    rw [Measure.prod_apply_symm (Set.toFinite V).measurableSet]
    calc
      _ ≤ ∫⁻ (_y : Graph n), ENNReal.ofReal ((1/2:ℝ)^n) ∂μ := by
        apply lintegral_mono
        intro H
        exact union_mask_bound p hp hn (fun i => allowed H i.1 i.2 ⌈C+L⌉₊)
      _ = _ := by simp [μ]
  calc
    _ ≤ _ := measure_mono hs
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) hm)
    _ ≤ _ := by
      have hpair := measure_union_le (μ := μ.prod μ) (A ×ˢ (Set.univ : Set (Graph n))) (B ×ˢ (Set.univ : Set (Graph n)))
      simp only [Measure.prod_prod,measure_univ,mul_one,one_mul] at hpair ⊢
      gcongr

end
end Astra145386
end

section
open MeasureTheory Filter SimpleGraph
open scoped ENNReal
namespace AstraRandom145386
noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edge (n : ℕ) := Sym2 (Fin n)
def efs {n} (G : Graph n) : Finset (Edge n) := G.edgeSet.toFinite.toFinset
@[simp] lemma coe_efs {n} (G : Graph n) : (efs G : Set (Edge n))=G.edgeSet := Set.Finite.coe_toFinset _
@[simp] lemma mem_efs {n} {G : Graph n} {e : Edge n} : e∈efs G ↔ e∈G.edgeSet := Set.Finite.mem_toFinset _
def ground (n : ℕ) := efs (⊤ : Graph n)
def law (n : ℕ) (p : unitInterval) := binomialRandom (Fin n) p

lemma efs_sub {n} (G : Graph n) : efs G⊆ground n := by
  classical
  intro e he; apply mem_efs.mpr; exact (edgeSet_mono (show G ≤ ⊤ from le_top)) (mem_efs.mp he)

lemma efs_image (n : ℕ) : Finset.univ.image (@efs n) = (ground n).powerset := by
  classical
  ext s
  rw [Finset.mem_image,Finset.mem_powerset]
  constructor
  · rintro ⟨G,_,rfl⟩; exact efs_sub G
  · intro hs
    refine ⟨SimpleGraph.fromEdgeSet (s : Set (Edge n)),Finset.mem_univ _,?_⟩
    apply Finset.coe_injective
    rw [coe_efs,SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,(⊤ : Graph n).not_isDiag_of_mem_edgeSet (mem_efs.mp (hs hh))⟩⟩

lemma law_atom {n} (p : unitInterval) (G : Graph n) :
    (law n p).real {G} = (p:ℝ)^(efs G).card * (1-(p:ℝ))^((ground n \ efs G).card) := by
  classical
  have he : G.edgeSet.ncard=(efs G).card := by
    rw [←Set.ncard_coe_finset,coe_efs]
  rw [law,Measure.real_def,binomialRandom_singleton,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.coe_toReal,unitInterval.coe_toNNReal,
    unitInterval.coe_toNNReal,unitInterval.coe_symm_eq,he,Finset.card_sdiff_of_subset (efs_sub G)]
  have hground : (ground n).card=n.choose 2 := by
    rw [ground,←Set.ncard_coe_finset,coe_efs,edgeSet_top,←Nat.card_coe_set_eq,Fintype.card_eq_nat_card.symm,Sym2.card_diagSet_compl]
    simp
  rw [hground]; simp

theorem weighted_edges {n} (p : unitInterval) (u v : Edge n→ℝ) :
    (∑ G : Graph n, (law n p).real {G} * (∏ e∈efs G, u e) * (∏ e∈ground n \ efs G, v e)) =
      ∏e∈ground n,((p:ℝ)*u e+(1-(p:ℝ))*v e) := by
  classical
  let val := fun s : Finset (Edge n) => (∏e∈s, (p:ℝ)*u e) * (∏e∈ground n \ s,(1-(p:ℝ))*v e)
  calc
    _ = ∑G : Graph n, val (efs G) := by
      apply Finset.sum_congr rfl; intro G _
      simp only [val,law_atom,Finset.prod_mul_distrib,Finset.prod_const]
      ring
    _ = ∑s∈(ground n).powerset, val s := by
      rw [←efs_image,Finset.sum_image]
      intro A _ B _ he; exact edgeSet_inj.mp (by simpa only [coe_efs] using congrArg (fun s : Finset (Edge n) => (s : Set (Edge n))) he)
    _ = _ := (Finset.prod_add _ _ _).symm

lemma edge_moment {n} (p : unitInterval) (S : Finset (Edge n)) (hs : S⊆ground n) (z : ℝ) :
    (∑G : Graph n, (law n p).real {G} * z^((efs G ∩ S).card)) = ((p:ℝ)*z+(1-p))^S.card := by
  classical
  let u := fun e => if e∈S then z else 1
  have hp (a : Finset (Edge n)) : (∏e∈a, u e)=z^(a∩S).card := by
    rw [←Finset.prod_const]
    simp [u,←Finset.prod_filter,Finset.filter_mem_eq_inter]
  have h := weighted_edges p u (fun _=>1)
  simp only [Finset.prod_const_one,mul_one,hp] at h
  rw [h]
  rw [←Finset.prod_const]
  have hr (e : Edge n) : (p:ℝ)*u e+(1-(p:ℝ))=if e∈S then (p:ℝ)*z+(1-p) else 1 := by
    by_cases he : e∈S <;> simp [u,he]
  simp only [hr,←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]

end
end AstraRandom145386
end

section
open MeasureTheory Filter SimpleGraph
namespace AstraRandom145386
noncomputable section

def crossMask {n} (s t : Finset (Fin n)) : Finset (Edge n) :=
  (s ×ˢ t).image fun p => s(p.1,p.2)
lemma crossMask_card {n} {s t : Finset (Fin n)} (h : Disjoint s t) :
    (crossMask s t).card = s.card*t.card := by
  classical
  rw [crossMask, Finset.card_image_of_injOn, Finset.card_product]
  intro a ha b hb he
  obtain he|he := Sym2.mk_eq_mk_iff.mp he
  · exact he
  · exfalso
    exact Finset.disjoint_left.mp h (Finset.mem_product.mp ha).1
      (by rw [he]; exact (Finset.mem_product.mp hb).2)
lemma crossMask_sub {n} {s t : Finset (Fin n)} (h : Disjoint s t) : crossMask s t⊆ground n := by
  classical
  intro e he
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
  have hn : a≠b := by rintro rfl; exact Finset.disjoint_left.mp h (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab).2
  apply mem_efs.mpr
  exact hn

instance lawProbability (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (law n p) := by unfold law; infer_instance

instance graphSingleton (n : ℕ) : MeasurableSingletonClass (Graph n) where
  measurableSet_singleton G := by
    have he : ({G}:Set (Graph n)) = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H; simp [SimpleGraph.edgeSet_inj]
    rw [he]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)

theorem finite_markov {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Set α) (f : α→ℝ) (c : ℝ)
    (hf : ∀x, 0≤f x) (hs : ∀x∈S,c≤f x) :
    μ.real S*c ≤ ∑x, μ.real {x}*f x := by
  classical
  let T := S.toFinite.toFinset
  have hT : (T : Set α)=S := Set.Finite.coe_toFinset _
  calc
    _ = ∑x∈T, μ.real {x}*c := by rw [←Finset.sum_mul,sum_measureReal_singleton,hT]
    _ ≤ ∑x∈T, μ.real {x}*f x := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hs _ (by rwa [←hT])) measureReal_nonneg)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => mul_nonneg measureReal_nonneg (hf _))

def cutProp {n} (G : Graph n) : Prop := ∀ s t : Finset (Fin n),
  s.card=n/4 → t.card=n/4 → Disjoint s t → 4*n ≤ (efs G∩crossMask s t).card

lemma cut_bound_single {n : ℕ} (hn : 1024≤n) (p : unitInterval) (hp : (p:ℝ)=1024/(n:ℝ))
    (s t : Finset (Fin n)) (hs : s.card=n/4) (ht : t.card=n/4) (hd : Disjoint s t) :
    (law n p).real {G | (efs G∩crossMask s t).card < 4*n} ≤ Real.exp (-12*(n:ℝ)) := by
  classical
  let S := crossMask s t
  let bad := {G : Graph n | (efs G ∩ S).card < 4*n}
  have hM := edge_moment p S (crossMask_sub hd) (1/2)
  have hP := finite_markov (law n p) bad (fun G => (1/2:ℝ)^((efs G∩S).card)) ((1/2:ℝ)^(4*n))
    (fun G=>by positivity) (fun G hG => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hG))
  rw [hM] at hP
  have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hsize : (n:ℝ)/5 ≤ (n/4 : ℕ) := by
    have hnat : n ≤ 5*(n/4) := by omega
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show n ≤ n/4*5 by omega))
  have hlarge : (n:ℝ)^2/25 ≤ (S.card:ℝ) := by
    rw [show S.card=s.card*t.card from crossMask_card hd, hs, ht, Nat.cast_mul]
    have hh := mul_self_le_mul_self (show 0≤(n:ℝ)/5 by positivity) hsize
    nlinarith
  have hbase : 0≤(p:ℝ)*(1/2)+(1-p) := by nlinarith [p.2.2,p.2.1]
  have exp_bound : ((p:ℝ)*(1/2)+(1-p))^S.card ≤ Real.exp (-16*(n:ℝ)) := by
    have h1 : (p:ℝ)*(1/2)+(1-p) ≤ Real.exp (-(p:ℝ)/2) := by linarith [Real.add_one_le_exp (-(p:ℝ)/2)]
    calc
      _ ≤ (Real.exp (-(p:ℝ)/2))^S.card := pow_le_pow_left₀ hbase h1 _
      _ = Real.exp ((S.card:ℝ)*(-(p:ℝ)/2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [hp]; field_simp
        nlinarith
  have hp2 : (2:ℝ)^(4*n)≤Real.exp (4*(n:ℝ)) := by
    calc
      _ ≤ (Real.exp 1)^(4*n) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have hrec : (law n p).real bad ≤ Real.exp (-16*(n:ℝ)) * 2^(4*n) := by
    have hx := hP.trans exp_bound
    simpa only [one_div,inv_pow,div_inv_eq_mul] using (le_div_iff₀ (by positivity : 0<(1/2:ℝ)^(4*n))).mpr hx
  calc
    _ ≤ Real.exp (-16*(n:ℝ)) * 2^(4*n) := hrec
    _ ≤ Real.exp (-16*(n:ℝ)) * Real.exp (4*(n:ℝ)) := by gcongr
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end
end AstraRandom145386
end

section
open MeasureTheory Filter SimpleGraph
namespace AstraRandom145386
noncomputable section

theorem cut_bad_bound {n : ℕ} (hn : 1024≤n) (p : unitInterval) (hp : (p:ℝ)=1024/n) :
    (law n p).real {G | ¬cutProp G} ≤ Real.exp (-10*(n:ℝ)) := by
  classical
  let bad := fun a : Finset (Fin n)×Finset (Fin n) =>
    {G : Graph n | a.1.card=n/4 ∧ a.2.card=n/4 ∧ Disjoint a.1 a.2 ∧ (efs G∩crossMask a.1 a.2).card<4*n}
  have hu : {G | ¬cutProp G}=⋃a,bad a := by
    ext G
    simp [bad,cutProp]
  have hmu (a : Finset (Fin n)×Finset (Fin n)) : (law n p).real (bad a) ≤ Real.exp (-12*(n:ℝ)) := by
    by_cases h : a.1.card=n/4 ∧ a.2.card=n/4 ∧ Disjoint a.1 a.2
    · simpa [bad,h.1,h.2.1,h.2.2] using cut_bound_single hn p hp a.1 a.2 h.1 h.2.1 h.2.2
    · have he : bad a=∅ := by ext G; simp [bad]; tauto
      rw [he,measureReal_empty]; exact (Real.exp_pos _).le
  rw [hu]
  calc
    _ ≤ ∑a, (law n p).real (bad a) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : Finset (Fin n)×Finset (Fin n), Real.exp (-12*(n:ℝ)) :=
      Finset.sum_le_sum (fun a _ => hmu a)
    _ = ((2:ℝ)^n)^2 * Real.exp (-12*(n:ℝ)) := by simp [Fintype.card_prod,pow_two]
    _ ≤ (Real.exp (n:ℝ))^2 * Real.exp (-12*(n:ℝ)) := by
      have h : (2:ℝ)^n ≤ Real.exp n := by
        calc
          _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
          _ = _ := by rw [←Real.exp_nat_mul]; simp
      gcongr
    _ = _ := by rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; ring

def starMask {n} (v : Fin n) : Finset (Edge n) := (Finset.univ.erase v).image fun w => s(v,w)
lemma starMask_sub {n} (v : Fin n) : starMask v⊆ground n := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
  apply mem_efs.mpr
  exact (Finset.mem_erase.mp hw).1.symm
lemma starMask_card {n} (v : Fin n) : (starMask v).card≤n := by
  exact Finset.card_image_le.trans ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))

def deg {n} (G : Graph n) (v : Fin n) := (efs G∩starMask v).card
lemma deg_eq {n} (G : Graph n) (v : Fin n) [DecidableRel G.Adj] : deg G v=G.degree v := by
  classical
  have h : efs G∩starMask v = (G.neighborFinset v).image (fun w => s(v,w)) := by
    ext e; constructor
    · intro he
      obtain ⟨heG,heS⟩ := Finset.mem_inter.mp he
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp heS
      exact Finset.mem_image.mpr ⟨w,by simpa using (mem_efs.mp heG),rfl⟩
    · intro he
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
      have hAdj := G.mem_neighborFinset _ _ |>.mp hw
      exact Finset.mem_inter.mpr ⟨mem_efs.mpr hAdj,Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨hAdj.ne.symm,Finset.mem_univ _⟩,rfl⟩⟩
  rw [deg,h,Finset.card_image_of_injective]
  · exact G.card_neighborFinset_eq_degree v
  · intro a b hab
    rcases Sym2.eq_iff.mp hab with hh|hh
    · exact hh.2
    · exact hh.2.trans hh.1

lemma degree_mgf {n : ℕ} (hn : 0<n) (p : unitInterval) (hp : (p:ℝ)=1024/n) (v : Fin n) :
    (∑G : Graph n,(law n p).real {G}*(2:ℝ)^(deg G v)) ≤ Real.exp 1024 := by
  rw [show (∑G : Graph n,(law n p).real {G}*(2:ℝ)^(deg G v)) =
    ((p:ℝ)*2+(1-p))^(starMask v).card from edge_moment p _ (starMask_sub v) 2]
  have h1 : (p:ℝ)*2+(1-p)≤Real.exp p := by linarith [Real.add_one_le_exp (p:ℝ)]
  have hcard : ((starMask v).card:ℝ)≤n := by exact_mod_cast starMask_card v
  calc
    _ ≤ (Real.exp p)^(starMask v).card := pow_le_pow_left₀ (by linarith [p.2.1]) h1 _
    _ = Real.exp ((starMask v).card*(p:ℝ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hcard p.2.1
      rw [hp] at h
      rw [hp]
      rwa [mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ)≠0)] at h

lemma exponential_domination (k : ℕ) : ∃N : ℕ,∀ d≥N, ((d:ℝ)+1)^k≤(2:ℝ)^d := by
  have H := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1/2)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  refine ⟨N,fun d hd => ?_⟩
  have h := hN (d+1) (by omega)
  simp only [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_pow,abs_of_nonneg (by positivity : 0≤(d:ℝ)+1),
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),pow_succ] at h
  rw [abs_of_nonneg (by positivity)] at h
  linarith

theorem degree_failure_bound (R : ℕ) : ∀ᶠ n : ℕ in atTop, ∀p : unitInterval, (p:ℝ)=1024/n →
    (law n p).real {G | ¬(∀v : Fin n, (deg G v+1)^(4*R)≤n)} ≤ Real.exp 1024 / (n:ℝ)^2 := by
  classical
  obtain ⟨N,hN⟩ := exponential_domination ((4*R)*3)
  apply eventually_atTop.mpr
  refine ⟨max 1 ((N+1)^(4*R)),fun n hn p hp => ?_⟩
  have hn' : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  let bad := fun v : Fin n => {G : Graph n | n<(deg G v+1)^(4*R)}
  have hu : {G : Graph n | ¬(∀v, (deg G v+1)^(4*R)≤n)} = ⋃v,bad v := by ext G; simp [bad]
  have one (v : Fin n) : (law n p).real (bad v) ≤ Real.exp 1024 / (n:ℝ)^3 := by
    have hweight (G : Graph n) (hg : G∈bad v) : (n:ℝ)^3≤(2:ℝ)^(deg G v) := by
      have hg' : n<(deg G v+1)^(4*R) := hg
      have hd : N≤deg G v := by
        by_contra! hh
        have e := Nat.pow_le_pow_left (show deg G v+1≤N+1 by omega) (4*R)
        omega
      calc
        _ ≤ (((deg G v:ℕ):ℝ)+1)^(4*R*3) := by
          rw [pow_mul]
          exact_mod_cast Nat.pow_le_pow_left hg'.le 3
        _ ≤ _ := hN _ hd
    have h := finite_markov (law n p) (bad v) (fun G => (2:ℝ)^(deg G v)) ((n:ℝ)^3)
        (fun _=>by positivity) hweight
    exact (le_div_iff₀ (by positivity)).mpr (h.trans (degree_mgf hn' p hp v))
  rw [hu]
  calc
    _ ≤ ∑v, (law n p).real (bad v) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : Fin n, Real.exp 1024/(n:ℝ)^3 := Finset.sum_le_sum (fun v _ => one v)
    _ = _ := by simp; field_simp

theorem degree_failure_small (R : ℕ) : ∀ᶠ n : ℕ in atTop, ∀p : unitInterval, (p:ℝ)=1024/n →
    (law n p).real {G | ¬(∀v : Fin n, (deg G v+1)^(4*R)≤n)} ≤ 1/8 := by
  obtain ⟨M,hM⟩:=exists_nat_ge (8*Real.exp 1024)
  filter_upwards [degree_failure_bound R,eventually_ge_atTop (max 1 M)] with n h hn
  intro p hp
  apply (h p hp).trans
  have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hbig : 8*Real.exp 1024≤(n:ℝ) := hM.trans (by exact_mod_cast (show M≤n by omega))
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) hpos.le]

end
end AstraRandom145386
end

section
open MeasureTheory Filter OMA.S_mo_145386
open scoped ENNReal
namespace Astra145386

theorem zero_probability (C L : ℝ) (hc : 1 ≤ C) :
    Tendsto (giantComparisonProbability 1024 C L) atTop (nhds 0) := by
  classical
  let R := ⌈C*L⌉₊+⌈C+L⌉₊
  let u (n : ℕ) := Real.exp (-10*(n:ℝ))
  let v (n : ℕ) := Real.exp 1024/(n:ℝ)^2
  let w (n : ℕ) := (1/2:ℝ)^n
  have hu : Tendsto u atTop (nhds 0) := Real.tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : (-10:ℝ)<0))
  have hv : Tendsto v atTop (nhds 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hw : Tendsto w atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimit : Tendsto (fun n => ENNReal.ofReal (u n) + ENNReal.ofReal (v n) +
      ENNReal.ofReal (v n) + ENNReal.ofReal (w n)) atTop (nhds 0) := by
    simpa using (((ENNReal.tendsto_ofReal hu).add (ENNReal.tendsto_ofReal hv)).add
      (ENNReal.tendsto_ofReal hv)).add (ENNReal.tendsto_ofReal hw)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit (Eventually.of_forall fun _ => bot_le)
  filter_upwards [AstraRandom145386.degree_failure_bound R,eventually_ge_atTop (4*1024^4)] with n hd hn
  have hn1 : 0 < n := by omega
  have hbig : 1024 ≤ n := by omega
  have hvalid : 0<n ∧ (0:ℝ)≤1024 ∧ (1024:ℝ)≤n := ⟨hn1,by norm_num,by exact_mod_cast hbig⟩
  let p : unitInterval := ⟨1024/(n:ℝ), div_nonneg (by norm_num) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hn1)).mpr hvalid.2.2⟩
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have hdeg : μ.real {G | ¬degreeGood R G} ≤ v n := by
    have h := hd p rfl
    simp only [AstraRandom145386.deg_eq, AstraRandom145386.law] at h
    convert h using 3 <;> try rfl
  have hcut : μ.real {G | ¬quarterDense G} ≤ u n := AstraRandom145386.cut_bad_bound hbig p rfl
  have hc' : μ {G | ¬quarterDense G} ≤ ENNReal.ofReal (u n) := (ofReal_measureReal).symm.trans_le
    (ENNReal.ofReal_le_ofReal hcut)
  have hd' : μ {G | ¬degreeGood R G} ≤ ENNReal.ofReal (v n) := (ofReal_measureReal).symm.trans_le
    (ENNReal.ofReal_le_ofReal hdeg)
  rw [giantComparisonProbability,dif_pos hvalid]
  exact (comparison_bound hn hc p rfl).trans (add_le_add (add_le_add (add_le_add hc' hd') hd') (le_refl _))

end Astra145386

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145386.main) := by
  intro h
  obtain ⟨C,L,hC,_,hlim⟩ := h 1024 (by norm_num)
  exact zero_ne_one (tendsto_nhds_unique (Astra145386.zero_probability C L hC) hlim)
end
