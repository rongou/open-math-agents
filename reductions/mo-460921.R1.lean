import OMAStatements.S_mo_460921
import Mathlib

/-!
Domination is a transversal problem for closed neighborhoods. The alteration
bound below uses any subfamily representing the inclusion-minimal rows and
any fractional transversal. Independent rounding is implemented by reducing
a multilinear objective one coordinate at a time.
-/
-- Credit: @Deldor14; the alteration bound is the classical probabilistic set-cover argument.
namespace OMA.R_mo_460921_R1
open Finset SimpleGraph OMA.S_mo_460921
open scoped BigOperators Classical
variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def cost (F : Finset (Finset V)) (x : V → ℝ) :=
  (∑ v, x v) + ∑ B∈F, ∏ v∈B, (1-x v)

private lemma interpolate (F : Finset (Finset V)) (x : V → ℝ) (a : V) :
    cost F x = (1-x a)*cost F (Function.update x a 0) + x a*cost F (Function.update x a 1) := by
  classical
  let z := Function.update x a 0
  let o := Function.update x a 1
  have side (B : Finset V) (v) : v∈B.erase a → z v=x v ∧ o v=x v := by
    intro h;simp [z,o,Function.update_of_ne (ne_of_mem_erase h)]
  have sumPart : ∑ v, x v = (1-x a)*(∑ v, z v) + x a*(∑ v, o v) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro v _
    by_cases h : v=a
    · subst v;simp [z,o]
    · simp [z,o,Function.update_of_ne h];ring
  have row (B : Finset V) : (∏ v∈B, (1-x v)) =
      (1-x a)*(∏ v∈B, (1-z v)) + x a*(∏ v∈B, (1-o v)) := by
    by_cases mem : a∈B
    · rw [←mul_prod_erase B (fun v => 1-x v) mem,←mul_prod_erase B (fun v => 1-z v) mem,
          ←mul_prod_erase B (fun v => 1-o v) mem]
      have ez : (∏ v∈B.erase a, (1-z v))=∏ v∈B.erase a,(1-x v) :=
        prod_congr rfl (fun v h => by rw [(side B v h).1])
      simp [ez,z,o]
    · have h (v) (hv : v∈B) : v≠a := fun eq => mem (eq ▸ hv)
      have ez : (∏ v∈B, (1-z v))=∏ v∈B,(1-x v) := prod_congr rfl (fun v hv => by simp [z,Function.update_of_ne (h v hv)])
      have eo : (∏ v∈B, (1-o v))=∏ v∈B,(1-x v) := prod_congr rfl (fun v hv => by simp [o,Function.update_of_ne (h v hv)])
      rw [ez,eo];ring
  change _ = (1-x a)*cost F z + x a*cost F o
  unfold cost
  rw [mul_add,mul_add,sumPart,show (∑ B∈F, ∏ v∈B, (1-x v)) =
    (1-x a)*(∑ B∈F, ∏ v∈B, (1-z v)) + x a*(∑ B∈F, ∏ v∈B, (1-o v)) by
      rw [mul_sum,mul_sum,←sum_add_distrib];exact sum_congr rfl (fun B _ => row B)]
  ring

private lemma round_coords (F : Finset (Finset V)) (s : Finset V) (x : V → ℝ)
    (bounds : ∀ v, 0≤x v ∧ x v≤1) :
    ∃ q : V → ℝ, (∀ v∈s, q v=0 ∨ q v=1) ∧ (∀ v∉s, q v=x v) ∧ cost F q ≤ cost F x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x,by simp,by simp,le_rfl⟩
  | @insert a s ha ih =>
    have step : ∃ t : ℝ, (t=0 ∨ t=1) ∧ cost F (Function.update x a t) ≤ cost F x := by
      let z := cost F (Function.update x a 0)
      let o := cost F (Function.update x a 1)
      have eq : cost F x=(1-x a)*z+x a*o := interpolate F x a
      rcases le_total z o with h|h
      · exact ⟨0,Or.inl rfl,by change z ≤ _;rw [eq];nlinarith [mul_nonneg (bounds a).1 (sub_nonneg.mpr h)]⟩
      · exact ⟨1,Or.inr rfl,by change o ≤ _;rw [eq];nlinarith [mul_nonneg (sub_nonneg.mpr (bounds a).2) (sub_nonneg.mpr h)]⟩
    obtain ⟨t,ht,le⟩ := step
    obtain ⟨q,hq,out,better⟩ := ih (Function.update x a t) (by
      intro v;by_cases eq : v=a
      · subst v;rw [Function.update_self];rcases ht with rfl|rfl <;> norm_num
      · rw [Function.update_of_ne eq];exact bounds v)
    refine ⟨q,?_,?_,better.trans le⟩
    · intro v hv;rcases mem_insert.mp hv with rfl|h
      · simpa only [out v ha,Function.update_self] using ht
      · exact hq v h
    · intro v hv;rw [out v (fun h => hv (mem_insert_of_mem h)),Function.update_of_ne (show v≠a from fun eq => hv (mem_insert.mpr (Or.inl eq)))]

private noncomputable def closedRow (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  insert v (G.neighborFinset v)

private def Represents (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V)) :=
  (∀ B∈F, B.Nonempty) ∧ ∀ v, ∃ B∈F, B⊆closedRow G v

private lemma hit_dominates (G : SimpleGraph V) [DecidableRel G.Adj] {F : Finset (Finset V)}
    (rep : Represents G F) (S : Finset V) (hit : ∀ B∈F, ∃ x∈B, x∈S) : IsDominating G S := by
  intro v;obtain ⟨B,hB,sub⟩ := rep.2 v;obtain ⟨x,hx,hs⟩ := hit B hB
  rcases mem_insert.mp (sub hx) with rfl|adj
  · exact Or.inl hs
  · exact Or.inr ⟨x,hs,((G.mem_neighborFinset v x).mp adj).symm⟩

private lemma alteration (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V))
    (rep : Represents G F) (p : V → ℝ) (bounds : ∀ v, 0≤p v ∧ p v≤1) :
    ∃ S, IsDominating G S ∧ (S.card : ℝ) ≤ cost F p := by
  classical
  obtain ⟨q,all,_,better⟩ := round_coords F univ p bounds
  let T := univ.filter (fun v => q v=1)
  let missed := F.filter (Disjoint T)
  let fix (B : Finset V) := if h : B.Nonempty then {h.choose} else (∅ : Finset V)
  let S := T ∪ missed.biUnion fix
  have dom : IsDominating G S := by
    apply hit_dominates G rep S
    intro B hB
    by_cases off : Disjoint T B
    · let h := rep.1 B hB
      exact ⟨h.choose,h.choose_spec,mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,off⟩,by simp [fix,h]⟩)⟩
    · obtain ⟨v,hv,vb⟩ := Finset.not_disjoint_iff.mp off
      exact ⟨v,vb,mem_union_left _ hv⟩
  have size : S.card ≤ T.card+missed.card := by
    have repair := card_biUnion_le (s:=missed) (t:=fix)
    have one : ∀ B∈missed, (fix B).card ≤ 1 := by intro B _;unfold fix;split <;> simp
    exact (card_union_le ..).trans (Nat.add_le_add_left (repair.trans (by simpa using sum_le_sum one)) _)
  have sizeT : (T.card : ℝ) = ∑ v, q v := by
    change ((univ.filter _).card : ℝ)=_
    rw [←sum_boole]
    apply sum_congr rfl;intro v hv;rcases all v hv with h|h <;> simp [h]
  have sizeM : (missed.card : ℝ) = ∑ B∈F, ∏ v∈B, (1-q v) := by
    change ((F.filter _).card : ℝ)=_
    rw [←sum_boole]
    apply sum_congr rfl;intro B hB
    by_cases dis : Disjoint T B
    · rw [if_pos dis]
      symm;apply prod_eq_one;intro v hv
      rcases all v (mem_univ _) with z|o
      · simp [z]
      · exact False.elim (Finset.disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _,o⟩) hv)
    · rw [if_neg dis];symm
      obtain ⟨v,vt,vb⟩ := Finset.not_disjoint_iff.mp dis
      exact prod_eq_zero vb (by simp [(mem_filter.mp vt).2])
  refine ⟨S,dom,le_trans ?_ better⟩
  change (S.card : ℝ) ≤ (∑ v,q v)+_
  rw [←sizeT,←sizeM];exact_mod_cast size

/-- For any fractional transversal of weight W, inclusion-minimal rows
can be represented just once in the logarithmic rounding bound. -/
theorem fractional_bound (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V))
    (rep : Represents G F) (w : V → ℝ) (pos : ∀ v, 0≤w v)
    (feasible : ∀ B∈F, 1 ≤ ∑ v∈B,w v) (W : ℝ) (weight : (∑ v,w v)=W)
    (hw : 0<W) (wm : W≤F.card) :
    ∃ S, IsDominating G S ∧ (S.card : ℝ) ≤ W*(1+Real.log (F.card/W)) := by
  classical
  let t := Real.log (F.card/W)
  have ratio : (1:ℝ) ≤ F.card/W := (le_div_iff₀ hw).mpr (by simpa using wm)
  have tp : 0≤t := Real.log_nonneg ratio
  let p (v : V) := 1-Real.exp (-(t*w v))
  have pb v : 0≤p v ∧ p v≤1 := by
    have non := mul_nonneg tp (pos v)
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr non)),sub_le_self _ (Real.exp_pos _).le⟩
  obtain ⟨S,dom,bound⟩ := alteration G F rep p pb
  have sumP : ∑ v,p v ≤ t*W := by
    rw [←weight,mul_sum]
    exact sum_le_sum (fun v _ => by dsimp [p];linarith [Real.add_one_le_exp (-(t*w v))])
  have row (B) (hb : B∈F) : (∏ v∈B, (1-p v)) ≤ Real.exp (-t) := by
    simp only [p,sub_sub_cancel]
    rw [←Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [sum_neg_distrib,←mul_sum]
    nlinarith [mul_nonneg tp (sub_nonneg.mpr (feasible B hb))]
  have sumB := sum_le_sum row
  have mpos : 0<(F.card : ℝ) := hw.trans_le wm
  have ex : Real.exp (-t)=W/F.card := by
    rw [Real.exp_neg,Real.exp_log (lt_of_lt_of_le zero_lt_one ratio),inv_div]
  refine ⟨S,dom,bound.trans ?_⟩
  unfold cost
  calc
    _ ≤ t*W+(F.card:ℝ)*Real.exp (-t) := add_le_add sumP (by simpa using sumB)
    _ = _ := by rw [ex]; change t*W+_ = W*(1+t);field_simp;ring

private noncomputable def target (k n : ℕ) : ℝ :=
  (Real.log k - (10 : ℝ)^10) * n / (k+1)

-- A closed neighborhood is an admissible set of representatives for itself.
private lemma canonical_rows (G : SimpleGraph V) [DecidableRel G.Adj] :
    Represents G (univ.image (closedRow G)) := by
  refine ⟨?_,fun v => ⟨closedRow G v,mem_image.mpr ⟨v,mem_univ _,rfl⟩,Subset.rfl⟩⟩
  rintro B q;obtain ⟨v,_,rfl⟩ := mem_image.mp q
  exact ⟨v,mem_insert_self _ _⟩

/-- A representative family of m closed neighborhoods, each of size at
least d, suffices with weight n/d. This includes coinciding closed
neighborhoods and removal of rows containing another representative. -/
theorem compressed_rows (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V))
    (rep : Represents G F) (d : ℕ) (hd : 0<d) (rows : ∀ B∈F, d≤B.card)
    (n : ℕ) (size : Fintype.card V=n) (hn : 0<n) :
    ∃ S, IsDominating G S ∧ (S.card:ℝ) ≤
      if (F.card:ℝ) ≤ n/d then (F.card:ℝ) else ((n:ℝ)/d)*(1+Real.log (F.card/((n:ℝ)/d))) := by
  classical
  split_ifs with few
  · obtain ⟨S,dom,bd⟩ := alteration G F rep (fun _ => 0) (by simp)
    exact ⟨S,dom,by simpa [cost] using bd⟩
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  apply fractional_bound G F rep (fun _ => (1:ℝ)/d) (fun _ => by positivity) _ _ _ (by positivity) (le_of_not_ge few)
  · intro B hb
    simp only [sum_const,nsmul_eq_mul]
    rw [mul_one_div];apply (le_div_iff₀ pos).mpr;simpa using (show (d:ℝ) ≤ B.card by exact_mod_cast rows B hb)
  · simp [size,div_eq_mul_inv]

private def Copies (G : SimpleGraph V) (r : ℕ) : SimpleGraph (Fin r × V) where
  Adj x y := x.1=y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2⟩

private lemma copy_degree (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (i : Fin r) (v : V)
    [Fintype ((Copies G r).neighborSet (i,v))] : (Copies G r).degree (i,v) = G.degree v := by
  classical
  rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
  refine @Fintype.card_congr _ _ _ _ ?_
  exact { toFun := fun x => ⟨x.val.2,x.property.2⟩
          invFun := fun x => ⟨(i,x.val),rfl,x.property⟩
          left_inv := fun x => Subtype.ext (Prod.ext x.property.1 rfl)
          right_inv := fun _ => rfl }

private lemma copy_min (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (r : ℕ) [NeZero r] :
    @minDegree _ (Copies G r) _ (Classical.decRel _) = G.minDegree := by
  classical
  let H := Copies G r
  have deg (i : Fin r) (v : V) : H.degree (i,v)=G.degree v := by
    exact copy_degree G r i v
  obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
  apply le_antisymm
  · exact (H.minDegree_le_degree (0,v)).trans (by rw [deg,hv])
  · apply H.le_minDegree_of_forall_le_degree; rintro ⟨i,x⟩;rw [deg];exact G.minDegree_le_degree x

private lemma relabel (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℝ)
    (bound : ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj], H.minDegree=G.minDegree →
      ∃ S, IsDominating H S ∧ (S.card : ℝ)≤b) :
    ∃ S, IsDominating G S ∧ (S.card : ℝ)≤b := by
  classical
  let iso := SimpleGraph.Iso.map (Fintype.equivFin V) G
  obtain ⟨T,dom,bd⟩ := bound _ iso.minDegree_eq.symm
  let S := T.map iso.symm.toEquiv.toEmbedding
  refine ⟨S,?_,by simpa [S] using bd⟩
  intro v
  rcases dom (iso v) with inT|⟨u,hu,adj⟩
  · exact Or.inl (mem_map.mpr ⟨iso v,inT,iso.symm_apply_apply v⟩)
  · exact Or.inr ⟨iso.symm u,mem_map.mpr ⟨u,hu,rfl⟩,by simpa using iso.symm.map_rel_iff.mpr adj⟩

private lemma remove_constant (k : ℕ) (b C : ℝ)
    (all : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.minDegree=k →
      ∃ S, IsDominating G S ∧ (S.card : ℝ) ≤ b*n+C)
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : G.minDegree=k) :
    ∃ S, IsDominating G S ∧ (S.card : ℝ) ≤ b*n := by
  classical
  cases n with
  | zero => exact ⟨∅,by intro v;exact v.elim0,by simp⟩
  | succ n =>
    let sizes := univ.filter (IsDominating G)
    have nonempty : sizes.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,fun _ => Or.inl (mem_univ _)⟩⟩
    obtain ⟨D,hd,minimal⟩ := exists_min_image sizes Finset.card nonempty
    refine ⟨D,(mem_filter.mp hd).2,?_⟩
    by_contra! less
    have gap : 0 < (D.card:ℝ)-b*(n+1) := by push_cast at less;linarith
    obtain ⟨r,hr⟩ := exists_nat_gt (max (C/((D.card:ℝ)-b*(n+1))) 0)
    have rp : 0<r := by exact_mod_cast (lt_of_le_of_lt (le_max_right ..) hr)
    letI : NeZero r := ⟨rp.ne'⟩
    let H := Copies G r
    obtain ⟨S,dom,bd⟩ := relabel H (b*(Fintype.card (Fin r × Fin (n+1)))+C) (by
      intro H' inst same
      apply all _ H'
      exact same.trans ((copy_min G r).trans d))
    let slice (i : Fin r) := univ.filter (fun v : Fin (n+1) => (i,v) ∈ S)
    have slice_dom (i) : IsDominating G (slice i) := by
      intro v;rcases dom (i,v) with h|⟨⟨j,u⟩,hu,adj⟩
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
      · change j=i ∧ G.Adj u v at adj
        obtain ⟨rfl,adj'⟩ := adj
        exact Or.inr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,adj'⟩
    have card_slice (i) : (slice i).card = (S.filter (fun z => z.1=i)).card := by
      apply card_bij (fun v _ => (i,v))
      · intro v hv;exact mem_filter.mpr ⟨(mem_filter.mp hv).2,rfl⟩
      · intro _ _ _ _ eq;exact congrArg Prod.snd eq
      · rintro ⟨j,v⟩ hv;obtain ⟨hv',rfl⟩ := mem_filter.mp hv;exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv'⟩,rfl⟩
    have cnt : r*D.card ≤ S.card := by
      have total := sum_le_sum (s:=univ) (fun (i : Fin r) _ => minimal (slice i) (mem_filter.mpr ⟨mem_univ _,slice_dom i⟩))
      simpa only [card_slice,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
        sum_card_fiberwise_eq_card_filter,mem_univ,filter_true_of_mem,filter_true] using total
    have cnt' : (r:ℝ)*D.card≤S.card := by exact_mod_cast cnt
    have high := (div_lt_iff₀ gap).mp ((le_max_left ..).trans_lt hr)
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at bd
    nlinarith

private def trim (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬(x=a ∧ y=b ∨ x=b ∧ y=a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by tauto⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

private lemma trim_neighbors (H : SimpleGraph V) [DecidableRel H.Adj] {a b : V}
    (ne : a≠b) (v : V) [DecidableRel (trim H a b).Adj] :
    (trim H a b).neighborFinset v =
    if v=a then (H.neighborFinset v).erase b else if v=b then (H.neighborFinset v).erase a
    else H.neighborFinset v := by
  ext x
  rw [mem_neighborFinset]
  change H.Adj v x ∧ _ ↔ _
  split_ifs with va vb <;> simp only [mem_erase,mem_neighborFinset] <;> grind

private lemma sparse_subgraph (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (d : G.minDegree=k) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H≤G ∧ H.minDegree=k ∧
      ∀ a b, H.Adj a b → H.degree a=k ∨ H.degree b=k := by
  classical
  let allowed (H : SimpleGraph V) := H≤G ∧ ∀ v, k≤H.degree v
  let graphs := univ.filter allowed
  have g : G∈graphs := mem_filter.mpr ⟨mem_univ _,le_rfl,fun v => by rw [←d];convert! G.minDegree_le_degree v using 1;congr 1 <;> apply Subsingleton.elim⟩
  obtain ⟨H,mem,minimal⟩ := exists_min_image graphs (fun H => H.edgeFinset.card) ⟨G,g⟩
  obtain ⟨hg,floor⟩ := (mem_filter.mp mem).2
  have deg : H.minDegree=k := by
    rcases isEmpty_or_nonempty V with empty|inh
    · simpa [minDegree] using d
    · apply le_antisymm _ (H.le_minDegree_of_forall_le_degree k floor)
      obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
      exact (H.minDegree_le_degree v).trans ((H.degree_le_of_le hg).trans (hv.symm.trans d).le)
  refine ⟨H,_,hg,deg,?_⟩
  intro a b ab
  by_contra! high
  let J := trim H a b
  have jh : J ≤ H := fun _ _ h => h.1
  have ja : ∀ v, k ≤ J.degree v := by
    intro v
    rw [←card_neighborFinset_eq_degree,trim_neighbors H ab.ne v]
    split_ifs with h eq
    · subst v;rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr ab),card_neighborFinset_eq_degree]
      have := floor a;omega
    · subst v;rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr ab.symm),card_neighborFinset_eq_degree]
      have := floor b;omega
    · exact floor v
  have strict : J < H := lt_of_le_not_ge jh (fun back => (back ab).2 (Or.inl ⟨rfl,rfl⟩))
  exact (not_lt_of_ge (minimal J (mem_filter.mpr ⟨mem_univ _,jh.trans hg,ja⟩)))
    (card_lt_card (edgeFinset_strict_mono strict))

private def Survives {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :=
  ∀ F, Represents G F → target k n < F.card ∧
    ∀ w : Fin n → ℝ, (∀ v, 0≤w v) → (∀ B∈F, 1 ≤ ∑ v∈B,w v) →
      let W := ∑ v,w v
      0<W → W≤F.card → target k n < W*(1+Real.log (F.card/W))

private lemma solution_or_survives {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∃ S, IsDominating G S ∧ (S.card:ℝ)≤target k n) ∨ Survives G k := by
  classical
  by_cases done : ∃ S, IsDominating G S ∧ (S.card:ℝ)≤target k n
  · exact Or.inl done
  right
  intro F rep
  constructor
  · by_contra! h
    obtain ⟨S,dom,bd⟩ := alteration G F rep (fun _ => 0) (by simp)
    exact done ⟨S,dom,(by simpa [cost] using bd : (S.card:ℝ)≤F.card).trans h⟩
  · intro w nonneg feasible W Wpos Wle
    by_contra! h
    obtain ⟨S,dom,bd⟩ := fractional_bound G F rep w nonneg feasible _ rfl Wpos Wle
    exact done ⟨S,dom,bd.trans h⟩

private lemma drop_error (h : type_of% @OMA.S_mo_460921.main) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.minDegree=k → ∃ S, IsDominating G S ∧ (S.card:ℝ)≤target k n := by
  obtain ⟨K,bound⟩ := h
  refine ⟨K,?_⟩
  intro k hk n G inst deg
  obtain ⟨C,c⟩ := bound k hk
  let b := (Real.log k - (10:ℝ)^10)/(k+1)
  have eq (m : ℕ) : target k m=b*m := by unfold target b;ring
  rw [eq]
  apply remove_constant k b C _ n G deg
  intro m H instH d
  obtain ⟨S,hs,sz⟩ := c m H d
  exact ⟨S,hs,by change (S.card:ℝ) ≤ target k m+C at sz;simpa only [eq] using sz⟩

/-- Regular graphs surviving fractional rounding on all representative row families. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k≥K, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.minDegree=k → (∀ v, G.degree v=k) →
    let b : ℝ := (Real.log k - (10:ℝ)^10)*n/(k+1)
    (∀ F : Finset (Finset (Fin n)), (∀ B∈F, B.Nonempty) →
      (∀ v, ∃ B∈F, B⊆insert v (G.neighborFinset v)) →
        b < F.card ∧ ∀ w : Fin n → ℝ, (∀ v, 0≤w v) → (∀ B∈F, 1≤∑ v∈B,w v) →
          let W := ∑ v,w v
          0<W → W≤F.card → b<W*(1+Real.log (F.card/W))) →
    ∃ S, IsDominating G S ∧ (S.card:ℝ)≤b

/-- Irregular graphs whose vertices above the minimum degree form an independent set. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k≥K, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.minDegree=k → (∃ v, k<G.degree v) → (∀ x y, G.Adj x y → G.degree x=k ∨ G.degree y=k) →
    let b : ℝ := (Real.log k - (10:ℝ)^10)*n/(k+1)
    (∀ F : Finset (Finset (Fin n)), (∀ B∈F, B.Nonempty) →
      (∀ v, ∃ B∈F, B⊆insert v (G.neighborFinset v)) →
        b < F.card ∧ ∀ w : Fin n → ℝ, (∀ v, 0≤w v) → (∀ B∈F, 1≤∑ v∈B,w v) →
          let W := ∑ v,w v
          0<W → W≤F.card → b<W*(1+Real.log (F.card/W))) →
    ∃ S, IsDominating G S ∧ (S.card:ℝ)≤b

theorem stages_necessary (h : type_of% @OMA.S_mo_460921.main) : H1 ∧ H2 := by
  obtain ⟨K,all⟩ := drop_error h
  exact ⟨⟨K,fun k hk n G inst d _ _ => all k hk n G d⟩,
    ⟨K,fun k hk n G inst d _ _ _ => all k hk n G d⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_460921.main := by
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  refine ⟨max K₁ K₂,?_⟩
  intro k large
  refine ⟨0,?_⟩
  intro n G inst deg
  obtain ⟨H,dec,sub,hd,tight⟩ := sparse_subgraph G k deg
  have enough : ∃ S, IsDominating H S ∧ (S.card:ℝ)≤target k n := by
    rcases solution_or_survives (k:=k) H with done|surv
    · exact done
    by_cases reg : ∀ v, H.degree v=k
    · exact h₁ k ((le_max_left ..).trans large) n H hd reg (fun F non cov => surv F ⟨non,cov⟩)
    · push Not at reg
      obtain ⟨v,ne⟩ := reg
      have high := lt_of_le_of_ne (hd ▸ H.minDegree_le_degree v) ne.symm
      exact h₂ k ((le_max_right ..).trans large) n H hd ⟨v,high⟩ tight (fun F non cov => surv F ⟨non,cov⟩)
  obtain ⟨S,hs,sz⟩ := enough
  refine ⟨S,?_,by simpa only [target,add_zero] using sz⟩
  intro v;rcases hs v with h|⟨u,hu,adj⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,hu,sub adj⟩

end OMA.R_mo_460921_R1
