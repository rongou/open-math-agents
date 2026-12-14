import OMAReductions.R_Erdos883_erdos_883_parts_i_R1

namespace OMA_V1_E883


/-! Odd cycles in dense induced coprime graphs and estimates for the distribution of their connectors. -/

namespace CoprimeCycles
section
open Finset SimpleGraph

/-- Reverse Cauchy for two vectors in the forward Lorentz cone, in squared form. -/
theorem gram_identity (a b e f : ℝ) :
    (a*b-e*f)^2 - (a^2-e^2)*(b^2-f^2) = (a*f-b*e)^2 := by ring

/-- An inclusion–exclusion estimate on a product gives a common-neighbor
    estimate in terms of two diagonal capacities. -/
theorem gram_rank {a b e f t count : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : e ≤ a) (hb : f ≤ b) (ht : 0 ≤ t)
    (hu : t ≤ a^2-e^2) (hv : t ≤ b^2-f^2) (hc : a*b-e*f < count) :
    t < count := by
  have hprod := mul_le_mul hu hv ht (le_trans ht hu)
  have hpos := mul_le_mul ha hb hf (le_trans he ha)
  have hsq := sq_nonneg (a*f-b*e)
  have hid := gram_identity a b e f
  have hle : t ≤ a*b-e*f := by nlinarith [sq_nonneg (a*b-e*f-t)]
  exact hle.trans_lt hc

/-- Discarding bad rows is justified by Hall on every subset of rows. -/
theorem ordered_sdr {k : ℕ} {V : Type*} [DecidableEq V] (L : Fin k → Finset V)
    (h : ∀ j, 0 < j → j ≤ k → (univ.filter (fun i => (L i).card < j)).card < j) :
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
  intro I
  by_cases hi : I.card = 0
  · simp [hi]
  obtain ⟨i,hiI,hr⟩ : ∃ i ∈ I, I.card ≤ (L i).card := by
    by_contra! hh
    have hsub : I ⊆ univ.filter (fun i => (L i).card < I.card) := by
      intro i him
      exact mem_filter.mpr ⟨mem_univ _, hh _ him⟩
    have hsize : I.card ≤ k := by simpa using I.card_le_univ
    exact (not_le_of_gt (h _ (by omega) hsize)) (card_le_card hsub)
  exact hr.trans (card_le_card (subset_biUnion_of_mem L hiI))

/-- Construct a simple odd cycle from distinct, disjoint connectors. -/
theorem cycle_of_connectors {V : Type*} (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) (s : Fin (k+1) → V) (hs : Function.Injective s)
    (f : Fin k → V) (hf : Function.Injective f)
    (hfree : ∀ i a, f i ≠ s a)
    (hedge : ∀ i, G.Adj (s i.castSucc) (f i) ∧ G.Adj (f i) (s i.succ))
    (hclose : G.Adj (s (Fin.last k)) (s 0)) :
    2*k+1 ∈ G.oddCycleLengths := by
  classical
  let vertex (i : Fin (2*k+1)) : V :=
    if h : i.val % 2 = 0 then s ⟨i.val/2, by omega⟩
    else f ⟨i.val/2, by omega⟩
  have hinj : Function.Injective vertex := by
    intro i j hij
    dsimp only [vertex] at hij
    split_ifs at hij with hi hj hj
    · have := congrArg Fin.val (hs hij)
      apply Fin.ext
      dsimp at this
      omega
    · exact False.elim (hfree _ _ hij.symm)
    · exact False.elim (hfree _ _ hij)
    · have := congrArg Fin.val (hf hij)
      apply Fin.ext
      dsimp at this
      omega
  have hstep (i j : Fin (2*k+1)) (he : (i.val+1)%(2*k+1)=j.val) :
      G.Adj (vertex i) (vertex j) := by
    by_cases hl : i.val+1 < 2*k+1
    · rw [Nat.mod_eq_of_lt hl] at he
      by_cases hi : i.val%2=0
      · let a : Fin k := ⟨i.val/2,by omega⟩
        have h := (hedge a).1
        have hj : j.val%2 ≠ 0 := by omega
        simpa [vertex,hi,hj,a,show j.val/2=i.val/2 by omega, Fin.castSucc] using h
      · let a : Fin k := ⟨i.val/2,by omega⟩
        have h := (hedge a).2
        have hj : j.val%2 = 0 := by omega
        simpa [vertex,hi,hj,a,show j.val/2=i.val/2+1 by omega, Fin.succ] using h
    · have hi : i.val=2*k := by omega
      have hj : j.val=0 := by simpa [hi] using he.symm
      simpa [vertex,hi,hj,Fin.last] using hclose
  let g : cycleGraph (2*k+1) →g G :=
    { toFun := vertex
      map_rel' := by
        intro i j hij
        have hz : NeZero (2*k+1) := ⟨by omega⟩
        have hone : (1 : Fin (2*k+1)).val=1 := by
          change 1%(2*k+1)=1
          exact Nat.mod_eq_of_lt (by omega)
        rcases cycleGraph_adj'.mp hij with h | h
        · have eq1 : i-j=1 := Fin.ext (h.trans hone.symm)
          have eq2 := congrArg Fin.val (sub_eq_iff_eq_add.mp eq1)
          apply SimpleGraph.Adj.symm
          apply hstep
          simpa [Fin.val_add,hone,Nat.add_comm] using eq2.symm
        · have eq1 : j-i=1 := Fin.ext (h.trans hone.symm)
          have eq2 := congrArg Fin.val (sub_eq_iff_eq_add.mp eq1)
          apply hstep
          simpa [Fin.val_add,hone,Nat.add_comm] using eq2.symm }
  exact ⟨(cycleGraph_isContained_iff (by omega : 2 < 2*k+1)).mp ⟨⟨g,hinj⟩⟩, ⟨k,rfl⟩⟩

/-- For a sorted interior, each deficient gap except the last charges a
    different bad vertex. Both closing endpoints can have arbitrary weights. -/
theorem ordered_gaps {k : ℕ} (hk : 0 < k) (D : Finset (Fin k)) (P : Finset (Fin (k+1)))
    (htouch : ∀ i ∈ D, i.castSucc ∈ P ∨ i.succ ∈ P)
    (horder : ∀ (i : Fin k), (0 < i.val) → (i.val + 1 < k) →
      i.castSucc ∈ P → i.succ ∈ P) :
    D.card ≤ (if P.card=0 then 0 else P.card+1) := by
  classical
  by_cases hp : P.card=0
  · have emp := card_eq_zero.mp hp
    have hd : D=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa [emp] using htouch i hi
    simp [hd,hp]
  simp only [hp,if_false]
  let z : Fin k := ⟨k-1,by omega⟩
  let f (i : Fin k) : Fin (k+1) := if i.succ ∈ P then i.succ else i.castSucc
  have charge (i : Fin k) (hi : i ∈ D.erase z) (hn : i.succ ∉ P) : i.val=0 := by
    have hm := mem_erase.mp hi
    have hlast : i.val ≠ k-1 := fun e => hm.1 (Fin.ext e)
    have hiK := i.isLt
    by_contra h
    exact hn (horder _ (by omega) (by omega) ((htouch _ hm.2).resolve_right hn))
  have hcard : (D.erase z).card ≤ P.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      change f i ∈ P
      unfold f
      split_ifs with h
      · exact h
      · exact (htouch _ (mem_erase.mp hi).2).resolve_right h
    · intro i hi j hj heq
      have e := congrArg Fin.val heq
      dsimp only [f] at e
      split_ifs at e with a b b
      · apply Fin.ext; simpa [Fin.succ] using e
      · have := charge j hj b
        simp only [Fin.val_succ,Fin.val_castSucc] at e
        omega
      · have := charge i hi a
        simp only [Fin.val_succ,Fin.val_castSucc] at e
        omega
      · exact Fin.ext e
  by_cases hz : z ∈ D
  · have := Finset.card_erase_add_one hz
    omega
  · simpa [Finset.erase_eq_of_notMem hz] using hcard.trans (Nat.le_succ P.card)

/-- The endpoint pigeonhole argument applies to any h+1 eligible odd
    vertices. The group containing 1 may have four members. -/
theorem odd_endpoints {n : ℕ} (hn : 6 ≤ n) (U : Finset ℕ)
    (hU : ∀ v ∈ U, v≤n ∧ v%2=1) (hcard : n/3-n/6<U.card) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x.Coprime y := by
  let group (x : ℕ) := (x-3)/6
  have hmap : Set.MapsTo group (U : Set ℕ) (range (n/3-n/6) : Finset ℕ) := by
    intro x hx
    apply mem_range.mpr
    have := hU _ hx
    dsimp [group]
    omega
  obtain ⟨x,hx,y,hy,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using hcard : (range (n/3-n/6)).card < U.card) hmap
  refine ⟨x,hx,y,hy,hne,?_⟩
  by_cases hx1 : x=1
  · simp [hx1]
  by_cases hy1 : y=1
  · simp [hy1]
  have ax := (hU _ hx).2
  have ay := (hU _ hy).2
  dsimp [group] at heq
  have oneSide {a b : ℕ} (ha : a%2=1) (h : a+2=b ∨ a+4=b) : a.Coprime b := by
    set d := Nat.gcd a b with hd
    have hx : d ∣ a := Nat.gcd_dvd_left a b
    have hy : d ∣ b := Nat.gcd_dvd_right a b
    have h4 : d ∣ 4 := by
      rcases h with h|h
      · exact dvd_trans ((Nat.dvd_add_right hx).mp (h ▸ hy : d ∣ a+2)) (by decide : 2∣4)
      · exact (Nat.dvd_add_right hx).mp (h ▸ hy : d ∣ a+4)
    change d=1
    have small := Nat.le_of_dvd (by decide : 0<4) h4
    interval_cases d <;> norm_num at * <;> omega
  by_cases hxy : x<y
  · exact oneSide ax (by omega)
  · exact (oneSide ay (by omega)).symm

/-- Dropping the b weakest vertices reduces every nonempty retained low
    tail by at least b. Bad is an ambient set of vertices. -/
theorem discarded_tail {V : Type*} [DecidableEq V] (Y R Bad : Finset V)
    (horder : ∀ v ∈ R ∩ Bad, Y \ R ⊆ Bad) :
    (R ∩ Bad).card ≤ Bad.card - (Y \ R).card := by
  classical
  by_cases hn : (R ∩ Bad).Nonempty
  · obtain ⟨v,hv⟩ := hn
    have sub : (R ∩ Bad) ∪ (Y \ R) ⊆ Bad :=
      union_subset (inter_subset_right) (horder v hv)
    have dis : Disjoint (R ∩ Bad) (Y \ R) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).1
    have := card_le_card sub
    rw [card_union_of_disjoint dis] at this
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Uniform bound used for the infinite tail of the fourth moment. -/
theorem fourth_moment_tail {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/1000) :
    1/(1-z)^4-1 ≤ 5*z := by
  have hp : 0 < (1-z)^4 := pow_pos (by linarith) 4
  have h4 : 1-4*z ≤ (1-z)^4 := by
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ (z-2)^2+2 by positivity)]
  have ha := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1+5*z by linarith)
  have hb := mul_nonneg hz (show 0 ≤ 1-20*z by linarith)
  have hc : 1/(1-z)^4 ≤ 1+5*z := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

/-- Discard the weakest elements, allowing ties in the weights. -/
theorem retainStrongest {W : Type*} [LinearOrder W] (w : ℕ → W)
    (Y : Finset ℕ) (b : ℕ) (hb : b ≤ Y.card) :
    ∃ R ⊆ Y, R.card + b = Y.card ∧
      ∀ v ∈ R, ∀ u ∈ Y \ R, w u ≤ w v := by
  induction b generalizing Y with
  | zero => exact ⟨Y, Subset.rfl, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨a, ha, hmin⟩ := Y.exists_min_image w (card_pos.mp (by omega))
    have hcard := card_erase_add_one ha
    obtain ⟨R, hR, hr, hsep⟩ := ih (Y.erase a) (by omega)
    refine ⟨R, hR.trans (erase_subset _ _), by omega, ?_⟩
    intro v hv u hu
    obtain ⟨huY, huR⟩ := mem_sdiff.mp hu
    by_cases e : u = a
    · exact e ▸ hmin v (mem_erase.mp (hR hv)).2
    · exact hsep v hv u (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,huY⟩,huR⟩)

/-- Select an injective list of prescribed length in decreasing weight order. -/
theorem sortedChoice {W : Type*} [LinearOrder W] (w : ℕ → W)
    (U : Finset ℕ) (t : ℕ) (ht : t ≤ U.card) :
    ∃ f : Fin t → ℕ, Function.Injective f ∧ (∀ i, f i ∈ U) ∧ Antitone (w ∘ f) := by
  induction t generalizing U with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨a, ha, hmax⟩ := U.exists_max_image w (card_pos.mp (by omega))
    have hcard := card_erase_add_one ha
    obtain ⟨f, hf, hmem, horder⟩ := ih (U.erase a) (by omega)
    refine ⟨Fin.cons a f, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun s => ?_) i <;> refine Fin.cases ?_ (fun u => ?_) j
      · simp
      · intro e; exact False.elim ((mem_erase.mp (hmem u)).1 e.symm)
      · simpa using (mem_erase.mp (hmem _)).1
      · simpa using fun h => hf h
    · exact Fin.forall_fin_succ.mpr ⟨ha, fun i => (mem_erase.mp (hmem i)).2⟩
    · intro i j
      refine Fin.cases ?_ (fun s => ?_) i <;> refine Fin.cases ?_ (fun u => ?_) j
      · simp
      · exact fun _ => hmax _ (mem_erase.mp (hmem _)).2
      · simp
      · exact fun h => horder (Fin.succ_le_succ_iff.mp h)

/-- The two coprime endpoints can be fixed independently of the interior order. -/
theorem orderedSkeleton {W : Type*} [LinearOrder W] (w : ℕ → W)
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n/6) (R : Finset ℕ)
    (hR : ∀ v ∈ R, v ≤ n ∧ v%2=1) (hr : n/3-n/6 < R.card) :
    ∃ s : Fin (k+1) → ℕ, Function.Injective s ∧ (∀ i, s i ∈ R) ∧
      (s (Fin.last k)).Coprime (s 0) ∧
      ∀ i : Fin k, 0 < i.val → i.val+1 < k → w (s i.succ) ≤ w (s i.castSucc) := by
  obtain ⟨x,hx,y,hy,hxy,hcop⟩ := odd_endpoints (by omega) R hR hr
  have hy' : y ∈ R.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hc₁ := card_erase_add_one hx
  have hc₂ := card_erase_add_one hy'
  obtain ⟨f,hf,hm,hw⟩ := sortedChoice w ((R.erase x).erase y) (k-1) (by omega)
  have hfx (i) := (mem_erase.mp (mem_erase.mp (hm i)).2).1
  have hfy (i) := (mem_erase.mp (hm i)).1
  let s (i : Fin (k+1)) := if h : i.val=0 then x else if h' : i.val=k then y
    else f ⟨i.val-1, by omega⟩
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i j e
    dsimp only [s] at e
    split_ifs at e <;> first
      | apply Fin.ext; omega
      | exact False.elim (hxy e)
      | exact False.elim (hxy e.symm)
      | exact False.elim (hfx _ e)
      | exact False.elim (hfy _ e)
      | exact False.elim (hfx _ e.symm)
      | exact False.elim (hfy _ e.symm)
      | have he := congrArg Fin.val (hf e); apply Fin.ext; dsimp at he; omega
  · intro i
    dsimp only [s]
    split_ifs
    · exact hx
    · exact hy
    · exact (mem_erase.mp (mem_erase.mp (hm _)).2).2
  · simpa [s, Fin.last, Nat.ne_of_gt hk] using hcop.symm
  · intro i hi hj
    simpa [s, Fin.val_succ, Fin.val_castSucc, show i.castSucc ≠ 0 by intro e; have := congrArg Fin.val e; change i.val = 0 at this; omega, Nat.ne_of_gt hi, show i.val ≠ k by omega,
      show i.val+1 ≠ k by omega] using
      (hw (show (⟨i.val-1, by omega⟩ : Fin (k-1)) ≤ ⟨i.val, by omega⟩ from by
        change i.val-1 ≤ i.val; omega))

noncomputable def evenInterval (n : ℕ) := (Icc 1 n).filter (fun z => z % 2 = 0)

theorem card_evenInterval (n : ℕ) : (evenInterval n).card = n/2 := by
  have eq : evenInterval n = (Icc 1 (n/2)).image (fun t => 2*t) := by
    ext z
    simp only [evenInterval, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hz⟩
      exact ⟨z/2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨t,⟨hl,hu⟩,rfl⟩
      omega
  rw [eq, card_image_of_injective _ (by intro i j h; dsimp at h; omega)]
  simp

noncomputable def candidates (n u v : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun z => z ≠ u ∧ z ≠ v ∧ u.Coprime z ∧ v.Coprime z)

noncomputable def threshold (n : ℕ) := n/2 + n/3 - n/6

/-- Count each missing vertex and each unused interior position at most once. -/
theorem connectorCounts {n k u v : ℕ} (A S : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (hsize : threshold n < A.card)
    (hS : S.card = k+1) (ho : ∀ z ∈ S, z%2=1)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    let C := candidates n u v
    let L := (C ∩ A) \ S
    (C ∩ evenInterval n).card ≤ L.card + (evenInterval n \ A).card ∧
    C.card ≤ L.card + (n - threshold n - 1) + (k-1) := by
  classical
  dsimp only
  let C := candidates n u v
  let L := (C ∩ A) \ S
  change (C ∩ evenInterval n).card ≤ L.card + _ ∧ C.card ≤ L.card + _ + _
  have hsub : C ∩ evenInterval n ⊆ L ∪ (evenInterval n \ A) := by
    intro z hz
    obtain ⟨hzC,hzE⟩ := mem_inter.mp hz
    by_cases hzA : z ∈ A
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzC,hzA⟩,fun hzS => ?_⟩
      have h₁ := ho _ hzS
      have h₂ := (mem_filter.mp hzE).2
      omega
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hzE,hzA⟩)
  refine ⟨(card_le_card hsub).trans (card_union_le _ _), ?_⟩
  let X := Icc 1 n \ A
  let B := (S.erase u).erase v
  have hcover : C ⊆ (L ∪ X) ∪ B := by
    intro z hz
    obtain ⟨hzN,zu,zv,_⟩ := mem_filter.mp hz
    by_cases hzA : z ∈ A
    · by_cases hzS : z ∈ S
      · exact mem_union_right _ (mem_erase.mpr ⟨zv,mem_erase.mpr ⟨zu,hzS⟩⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hz,hzA⟩,hzS⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hzN,hzA⟩))
  have h₁ := (card_le_card hcover).trans (card_union_le _ _)
  have h₂ := card_union_le L X
  have h₃ : X.card = n-A.card := by simp [X,card_sdiff_of_subset hA]
  have h₄ := card_erase_add_one hu
  have h₅ := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hv⟩)
  change B.card+1 = (S.erase u).card at h₅
  omega

/-- A dual bound on the pool before deleting vertices suffices for the rank test. -/
noncomputable def pairBound (n k b j u v : ℕ) : Prop :=
  j+b ≤ ((candidates n u v) ∩ evenInterval n).card ∨
  j+(n-threshold n-1)+(k-1) ≤ (candidates n u v).card

/-- A weak tail is downward closed among the eligible odd vertices.
    The two inequalities refer only to the ambient interval and the missing-even count. -/
noncomputable def profile {W : Type*} [LinearOrder W] (n k b : ℕ) (w : ℕ → W)
    (bad : ℕ → Finset ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ k →
    (if (bad j).card ≤ b then 0 else (bad j).card-b+1) < j ∧
    (∀ u ∈ Icc 1 n, u%2=1 → ∀ v ∈ bad j, w u ≤ w v → u ∈ bad j) ∧
    ∀ u ∈ Icc 1 n, u%2=1 → u ∉ bad j → ∀ v ∈ Icc 1 n, v%2=1 → v ∉ bad j →
      u ≠ v → pairBound n k b j u v

/-- The missing even vertices measure the surplus of odd vertices above the endpoint threshold. -/
theorem oddSurplus {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (hsize : threshold n < A.card) :
    let Y := A.filter (fun z => z%2=1)
    n/3-n/6 + (evenInterval n \ A).card < Y.card := by
  have eq : A.filter (fun z => ¬ z%2=1) = evenInterval n ∩ A := by
    ext z
    simp only [mem_filter, evenInterval, mem_inter]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨hA h₁,by omega⟩,h₁⟩
    · rintro ⟨⟨_,h₁⟩,h₂⟩
      exact ⟨h₂,by omega⟩
  have h₁ := card_filter_add_card_filter_not (s := A) (fun z => z%2=1)
  rw [eq] at h₁
  have h₂ := card_sdiff_add_card_inter (evenInterval n) A
  rw [card_evenInterval] at h₂
  dsimp only [threshold] at hsize
  dsimp only
  omega

/-- The graph construction uses one skeleton simultaneously for every rank. -/
theorem cycleFromProfile {W : Type*} [LinearOrder W] {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n/6) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (hsize : threshold n < A.card) (w : ℕ → W) (bad : ℕ → Finset ℕ)
    (hp : profile n k (evenInterval n \ A).card w bad) :
    2*k+1 ∈ (Erdos883.coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  classical
  let b := (evenInterval n \ A).card
  let Y := A.filter (fun z => z%2=1)
  have surplus : n/3-n/6+b < Y.card := oddSurplus A hA hsize
  obtain ⟨R,hRY,hr,hsep⟩ := retainStrongest w Y b (by omega)
  have ry {v} (h : v ∈ R) : v ∈ A ∧ v%2=1 := mem_filter.mp (hRY h)
  obtain ⟨s,hs,hsR,hclose,horder⟩ := orderedSkeleton w hk hkn R
    (fun v h => ⟨(mem_Icc.mp (hA (ry h).1)).2,(ry h).2⟩) (by omega)
  have hin (i) := (ry (hsR i)).1
  have ho (i) := (ry (hsR i)).2
  let S := univ.image s
  have hsS (i) : s i ∈ S := mem_image_of_mem s (mem_univ i)
  have hSc : S.card = k+1 := by simp [S,card_image_of_injective _ hs]
  have hSo : ∀ z ∈ S, z%2=1 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ho i
  let L (i : Fin k) := ((candidates n (s i.castSucc) (s i.succ)) ∩ A) \ S
  let P (j : ℕ) := univ.filter (fun i => s i ∈ bad j)
  have hc (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
      (if (P j).card=0 then 0 else (P j).card+1) < j := by
    obtain ⟨mass,down,_⟩ := hp j hj hjk
    have sub : (P j).card ≤ (R ∩ bad j).card := by
      exact card_le_card_of_injOn s (fun i hi => mem_inter.mpr
        ⟨hsR i,(mem_filter.mp hi).2⟩) hs.injOn
    have ht := discarded_tail Y R (bad j) (by
      intro v hv u hu
      obtain ⟨huY,_⟩ := mem_sdiff.mp hu
      obtain ⟨huA,huo⟩ := mem_filter.mp huY
      obtain ⟨hvR,hvb⟩ := mem_inter.mp hv
      exact down u (hA huA) huo v hvb (hsep v hvR u hu))
    have hd := card_sdiff_add_card_eq_card hRY
    change (if (bad j).card ≤ b then 0 else (bad j).card-b+1) < j at mass
    split_ifs at * <;> omega
  have hrank (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
      (univ.filter (fun i => (L i).card < j)).card < j := by
    obtain ⟨_,down,pair⟩ := hp j hj hjk
    refine lt_of_le_of_lt (ordered_gaps hk _ (P j) ?_ ?_) (hc j hj hjk)
    · intro i hi
      by_contra! hh
      have na : s i.castSucc ∉ bad j := fun h => hh.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have nb : s i.succ ∉ bad j := fun h => hh.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have ne : s i.castSucc ≠ s i.succ := by
        intro he
        have := congrArg Fin.val (hs he)
        simp at this
      have pp := pair _ (hA (hin _)) (ho _) na _ (hA (hin _)) (ho _) nb ne
      have counts := connectorCounts A S hA hsize hSc hSo (hsS i.castSucc) (hsS i.succ) ne
      have small := (mem_filter.mp hi).2
      dsimp only [L] at small
      dsimp only [pairBound] at pp
      dsimp only at counts
      omega
    · intro i hi hj' hh
      exact mem_filter.mpr ⟨mem_univ _,down _ (hA (hin _)) (ho _) _
        (mem_filter.mp hh).2 (horder i hi hj')⟩
  obtain ⟨f,hf,hm⟩ := ordered_sdr L hrank
  have fmem (i) := (mem_inter.mp (mem_sdiff.mp (hm i)).1).2
  let ss (a) : {z : ℕ // z ∈ A} := ⟨s a,hin a⟩
  let ff (i) : {z : ℕ // z ∈ A} := ⟨f i,fmem i⟩
  have free (i a) : f i ≠ s a := by
    intro e
    exact (mem_sdiff.mp (hm i)).2 (e ▸ hsS a)
  refine cycle_of_connectors _ hk ss (fun i j e => hs (congrArg Subtype.val e)) ff
    (fun i j e => hf (congrArg Subtype.val e)) (fun i a e => free i a (congrArg Subtype.val e)) ?_ ?_
  · intro i
    have edges := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (hm i)).1).1).2
    exact ⟨⟨(free i _).symm,Or.inl edges.2.2.1⟩,⟨free i _,Or.inr edges.2.2.2⟩⟩
  · refine ⟨?_,Or.inl hclose⟩
    intro e
    have hh := congrArg Fin.val (hs e)
    simp at hh
    omega

/-- Only interval counts remain after the graph reduction. -/
theorem intervalReduction {n : ℕ}
    (cert : ∀ k, 0 < k → k ≤ n/6 → ∀ b, b ≤ n-threshold n-1 →
      ∃ w : ℕ → ℕ, ∃ bad, profile n k b w bad)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hsize : threshold n < A.card)
    (l : ℕ) (hl : Odd l) (h₁ : 3 ≤ l) (h₂ : l ≤ n/3+1) :
    l ∈ (Erdos883.coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨k,rfl⟩ := hl
  have hb : (evenInterval n \ A).card ≤ n-threshold n-1 := by
    have sub : evenInterval n \ A ⊆ Icc 1 n \ A := by
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hz).1).1,(mem_sdiff.mp hz).2⟩
    have hc := card_le_card sub
    rw [card_sdiff_of_subset hA] at hc
    simp only [Nat.card_Icc] at hc
    omega
  obtain ⟨w,bad,hp⟩ := cert k (by omega) (by omega) _ hb
  exact cycleFromProfile (by omega) (by omega) A hA hsize w bad hp

/-- The complement of the threshold counts the two unit residue classes modulo six. -/
theorem missingBudget (n : ℕ) : n - threshold n = (n+5)/6 + (n+1)/6 := by
  unfold threshold
  omega

theorem candidates_mono {l n : ℕ} (h : l ≤ n) (u v : ℕ) :
    candidates l u v ⊆ candidates n u v := by
  intro z hz
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hz).1,(mem_Icc.mp hz).2.trans h⟩,hc⟩

theorem evenInterval_mono {l n : ℕ} (h : l ≤ n) : evenInterval l ⊆ evenInterval n := by
  intro z hz
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hz).1,(mem_Icc.mp hz).2.trans h⟩,hc⟩

noncomputable def odds (n : ℕ) := (Icc 1 n).filter (fun z => z%2=1)

/-- The largest required rank at a fixed pair dominates the entire missing-even budget grid. -/
noncomputable def testPair (hi r e c : ℕ) : Prop :=
  let d := hi - threshold hi - 1
  let m := hi/6
  (min r d + 1 ≤ e ∨ 1+d+(m-1) ≤ c) ∧
  (m < 2 ∨ min r (d+m-2) + 2 ≤ e ∨ min m (r+2) + d + (m-1) ≤ c)

noncomputable instance (hi r e c : ℕ) : Decidable (testPair hi r e c) := by
  unfold testPair
  infer_instance

/-- An order of the ambient odds and two counts for each distinct pair certify a closed block. -/
theorem cycleFromBlock {lo hi : ℕ} (ls : List ℕ)
    (cov : ∀ u ∈ odds hi, u ∈ ls)
    (test : ∀ u ∈ odds hi, ∀ v ∈ odds hi, u ≠ v →
      testPair hi (min (ls.idxOf u) (ls.idxOf v))
        ((candidates lo u v) ∩ evenInterval lo).card (candidates lo u v).card)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (hc : threshold n < A.card) (l : ℕ) (hl : Odd l) (h₁ : 3 ≤ l) (h₂ : l ≤ n/3+1) :
    l ∈ (Erdos883.coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply intervalReduction _ A hA hc l hl h₁ h₂
  intro k hk hkn b hb
  let t (j : ℕ) := if j=1 then b else b+j-2
  let bad (j : ℕ) := (ls.take (t j)).toFinset
  refine ⟨fun v => ls.idxOf v,bad,?_⟩
  intro j hj hjk
  have toHi {u} (hu : u ∈ Icc 1 n) (odd : u%2=1) : u ∈ odds hi :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans hhi⟩,odd⟩
  have weak {u} (hu : u ∈ ls) : u ∈ bad j ↔ ls.idxOf u < t j := by
    simpa [bad] using (List.mem_take_iff_idxOf_lt (n := t j) hu)
  have mass : (bad j).card ≤ t j := by
    calc
      _ ≤ (ls.take (t j)).length := List.toFinset_card_le _
      _ ≤ _ := by simp
  refine ⟨?_,?_,?_⟩
  · dsimp [t] at mass
    by_cases e : j=1
    · have hmb : (bad j).card ≤ b := by simpa [e] using mass
      rw [if_pos hmb]
      exact hj
    · have hmass : (bad j).card ≤ b+j-2 := by simpa [e] using mass
      split_ifs <;> omega
  · intro u hu hou v hv hw
    have hvl : v ∈ ls := List.mem_of_mem_take (List.mem_toFinset.mp hv)
    exact (weak (cov _ (toHi hu hou))).mpr (hw.trans_lt ((weak hvl).mp hv))
  · intro u hu hou hwu v hv hov hwv hne
    have uv := test u (toHi hu hou) v (toHi hv hov) hne
    have iu : t j ≤ ls.idxOf u := Nat.le_of_not_gt (fun e => hwu ((weak (cov _ (toHi hu hou))).mpr e))
    have iv : t j ≤ ls.idxOf v := Nat.le_of_not_gt (fun e => hwv ((weak (cov _ (toHi hv hov))).mpr e))
    have he := card_le_card (inter_subset_inter (candidates_mono hlo u v) (evenInterval_mono hlo))
    have ha := card_le_card (candidates_mono hlo u v)
    have hab : n - threshold n ≤ hi - threshold hi := by
      rw [missingBudget,missingBudget]
      omega
    let r := min (ls.idxOf u) (ls.idxOf v)
    let d := hi-threshold hi-1
    let m := hi/6
    let a := n-threshold n-1
    have had : a ≤ d := Nat.sub_le_sub_right hab 1
    have hbd : b ≤ d := hb.trans had
    have hkm : k ≤ m := hkn.trans (Nat.div_le_div_right hhi)
    have hkm' : k-1 ≤ m-1 := Nat.sub_le_sub_right hkm 1
    have hjm := hjk.trans hkm
    have ht : t j ≤ r := le_min iu iv
    have hcmon {x : ℕ} (hx : j ≤ x) : j+a+(k-1) ≤ x+d+(m-1) :=
      Nat.add_le_add (Nat.add_le_add hx had) hkm'
    change (min r d + 1 ≤ _ ∨ 1+d+(m-1) ≤ _) ∧
      (m < 2 ∨ min r (d+m-2) + 2 ≤ _ ∨ min m (r+2)+d+(m-1) ≤ _) at uv
    unfold pairBound
    by_cases hj1 : j=1
    · have hbr : b ≤ r := by simpa [t,hj1] using ht
      rcases uv.1 with h|h
      · left
        exact (show j+b ≤ min r d+1 by rw [hj1,Nat.add_comm]; exact Nat.add_le_add_right (le_min hbr hbd) 1).trans (h.trans he)
      · exact Or.inr ((hcmon hj1.le).trans (h.trans ha))
    · have htr : b+j-2 ≤ r := by simpa [t,hj1] using ht
      have htd : b+j-2 ≤ d+m-2 := Nat.sub_le_sub_right (Nat.add_le_add hbd hjm) 2
      have hj2 : 2 ≤ j := by omega
      rcases uv.2 with h|h|h
      · exact False.elim ((Nat.not_lt_of_le (hj2.trans hjm)) h)
      · left
        have aa := Nat.add_le_add_right (le_min htr htd) 2
        have eq : j+b = b+j-2+2 := by omega
        exact eq ▸ aa.trans (h.trans he)
      · have aux : j ≤ r+2 := by omega
        exact Or.inr ((hcmon (le_min hjm aux)).trans (h.trans ha))

noncomputable def cycleClaim (n : ℕ) : Prop :=
  ∀ (A : Finset ℕ), A ⊆ Icc 1 n → threshold n < A.card →
    ∀ l, Odd l → 3 ≤ l → l ≤ n/3+1 →
      l ∈ (Erdos883.coprimeGraph.induce (A : Set ℕ)).oddCycleLengths

theorem belowSix {n : ℕ} (hn : n < 6) : cycleClaim n := by
  intro A hA hc l hl h₁ h₂
  omega


/-- Survivors of sieving a positive interval by a finite set of primes. -/
noncomputable def survivors (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun z => ∀ p ∈ P, ¬ p ∣ z)

/-- The multiples of a new prime that survive the old sieve are counted by dilation. -/
theorem sieveStep (P : Finset ℕ) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P)
    (pr : ∀ q ∈ P, q.Prime) (n : ℕ) :
    (survivors (insert p P) n).card + (survivors P (n/p)).card = (survivors P n).card := by
  have mapEq : ((survivors P n).filter (fun z => p ∣ z)) =
      (survivors P (n/p)).image (fun t => p*t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,⟨t,rfl⟩⟩ := mem_filter.mp hz
      obtain ⟨hnt,hq⟩ := mem_filter.mp hz
      obtain ⟨hpos,hupper⟩ := mem_Icc.mp hnt
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
      · by_contra! e
        have : t=0 := by omega
        simp [this] at hpos
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hupper)
      · exact fun q hqP hqt => hq q hqP (dvd_mul_of_dvd_right hqt _)
    · intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨hnt,hq⟩ := mem_filter.mp ht
      obtain ⟨hpos,hupper⟩ := mem_Icc.mp hnt
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,dvd_mul_right p t⟩
      · exact Nat.mul_pos hp.pos hpos
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hupper
      · intro q hqP hd
        rcases (pr q hqP).dvd_mul.mp hd with h|h
        · have := (Nat.dvd_prime hp).mp h
          rcases this with e|e
          · exact (pr q hqP).ne_one e
          · exact hpP (e ▸ hqP)
        · exact hq q hqP h
  have kept : (survivors P n).filter (fun z => ¬p ∣ z) = survivors (insert p P) n := by
    ext z
    simp [survivors, and_assoc, and_comm, and_left_comm]
  have h := card_filter_add_card_filter_not (s := survivors P n) (fun z => p ∣ z)
  rw [kept,mapEq,card_image_of_injective _ (by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h)] at h
  omega

noncomputable def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1/(p : ℝ))

/-- Use a real endpoint throughout the induction so a sieve step introduces no extra
    rounding error when the interval is divided by a prime. -/
theorem sieveError (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (hne : P.Nonempty)
    (n : ℕ) (x : ℝ) (hx : n ≤ x) (hx' : x < n+1) :
    |((survivors P n).card : ℝ) - x*density P| < 2^(P.card-1) := by
  induction P using Finset.induction_on generalizing n x with
  | empty => simp at hne
  | @insert p P hpP ih =>
    have hprime := pr p (mem_insert_self p P)
    have pp : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have pr' : ∀ q ∈ P, q.Prime := fun q h => pr _ (mem_insert_of_mem h)
    have eq := sieveStep P hprime hpP pr' n
    have eq' : ((survivors (insert p P) n).card : ℝ) =
        (survivors P n).card - (survivors P (n/p)).card := by exact_mod_cast
          (show ((survivors (insert p P) n).card : ℤ) =
            (survivors P n).card - (survivors P (n/p)).card by omega)
    have lo : ((n/p : ℕ) : ℝ) ≤ x/p := by
      apply (le_div_iff₀ pp).mpr
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self n p) hx
    have hi : x/p < ((n/p : ℕ) : ℝ)+1 := by
      apply (div_lt_iff₀ pp).mpr
      have h : n+1 ≤ (n/p+1)*p := by
        simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hprime.pos
      exact hx'.trans_le (by exact_mod_cast h)
    rw [eq',density,prod_insert hpP, ← density,card_insert_of_notMem hpP]
    by_cases hP : P.Nonempty
    · have a := ih pr' hP n x hx hx'
      have b := ih pr' hP (n/p) (x/p) lo hi
      have eqc : P.card+1-1 = (P.card-1)+1 := by have := card_pos.mpr hP; omega
      rw [eqc,pow_succ]
      have expand : ((survivors P n).card : ℝ) - (survivors P (n/p)).card -
          x*((1-1/(p:ℝ))*density P) = ((survivors P n).card-x*density P) -
            ((survivors P (n/p)).card-(x/p)*density P) := by ring
      rw [expand]
      exact (abs_sub _ _).trans_lt (by linarith)
    · have emp := not_nonempty_iff_eq_empty.mp hP
      subst P
      simp [survivors,density] at *
      rw [abs_lt]
      constructor <;> linarith [show x*(1-(p:ℝ)⁻¹)=x-x/p by ring]

noncomputable def raw (n u v : ℕ) := (Icc 1 n).filter (fun z => u.Coprime z ∧ v.Coprime z)

theorem rawFull (n u v : ℕ) : (raw n u v).card ≤ (candidates n u v).card+1 := by
  have sub : raw n u v ⊆ insert 1 (candidates n u v) := by
    intro z hz
    obtain ⟨hn,hu,hv⟩ := mem_filter.mp hz
    by_cases e : z=1
    · simp [e]
    · refine mem_insert_of_mem (mem_filter.mpr ⟨hn,?_,?_,hu,hv⟩) <;> rintro rfl
      · exact e ((Nat.coprime_self _).mp hu)
      · exact e ((Nat.coprime_self _).mp hv)
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem rawEven (n u v : ℕ) (ou : u%2=1) (ov : v%2=1) :
    ((candidates n u v) ∩ evenInterval n).card = (raw (n/2) u v).card := by
  have eq : candidates n u v ∩ evenInterval n = (raw (n/2) u v).image (2*·) := by
    ext z
    constructor
    · intro h
      obtain ⟨hc,he⟩ := mem_inter.mp h
      obtain ⟨hn,hz⟩ := (show z ∈ Icc 1 n ∧ z%2=0 from mem_filter.mp he)
      obtain ⟨hl,hh⟩ := mem_Icc.mp hn
      obtain ⟨_,_,_,hu,hv⟩ := mem_filter.mp hc
      have e : z=2*(z/2) := by omega
      refine mem_image.mpr ⟨z/2,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩,e.symm⟩
      · exact hu.of_dvd_right ⟨2,by omega⟩
      · exact hv.of_dvd_right ⟨2,by omega⟩
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨hn,hu,hv⟩ := mem_filter.mp ht
      obtain ⟨hl,hh⟩ := mem_Icc.mp hn
      have hnt : 2*t ∈ Icc 1 n := mem_Icc.mpr ⟨by omega,by omega⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hnt,by omega,by omega,
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ou)).mul_right hu,
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ov)).mul_right hv⟩,
        mem_filter.mpr ⟨hnt,by omega⟩⟩
  rw [eq,card_image_of_injective _ (by intro i j h; dsimp at h; omega)]

theorem rawSieve {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    raw n u v = survivors (u.primeFactors ∪ v.primeFactors) n := by
  have cop {a z : ℕ} (ha : a ≠ 0) : a.Coprime z ↔ ∀ p ∈ a.primeFactors, ¬p ∣ z := by
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
    simp [Nat.mem_primeFactors_of_ne_zero ha]
  ext z
  simp only [raw,survivors,mem_filter,cop hu,cop hv,Finset.forall_mem_union]

theorem densityBounds {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ density P ∧ density P ≤ 1 := by
  have term (p) (h : p ∈ P) : 0 ≤ 1-1/(p:ℝ) := by
    have hh : 1 ≤ (p:ℝ) := by exact_mod_cast (hp p h).one_le
    have := (div_le_one (by linarith : 0 < (p:ℝ))).mpr hh
    linarith
  exact ⟨prod_nonneg term,prod_le_one term (fun p _ => sub_le_self _ (by positivity))⟩

/-- Strict common-neighbor estimate, with the discrepancy of a nonempty prime support. -/
theorem rawLower {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) (n : ℕ) :
    (n:ℝ)*density u.primeFactors*density v.primeFactors -
      2^(u.primeFactors.card+v.primeFactors.card-1) < (raw n u v).card := by
  let P := u.primeFactors
  let Q := v.primeFactors
  have hp (p) (h : p ∈ P ∪ Q) : Nat.Prime p :=
    (mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hnon : (P ∪ Q).Nonempty := by
    by_contra! he
    have h₁ : u.primeFactors = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun p h => (eq_empty_iff_forall_notMem.mp he) p (mem_union_left Q h))
    have h₂ : v.primeFactors = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun p h => (eq_empty_iff_forall_notMem.mp he) p (mem_union_right P h))
    exact hne (((Nat.primeFactors_eq_empty.mp h₁).resolve_left hu).trans
      ((Nat.primeFactors_eq_empty.mp h₂).resolve_left hv).symm)
  have est := sieveError (P ∪ Q) hp hnon n (n:ℝ) le_rfl (by linarith)
  have dd : density (P ∪ Q) * density (P ∩ Q) = density P * density Q :=
    prod_union_inter
  have pnon := (densityBounds hp).1
  have qle := (densityBounds (P := P ∩ Q) (fun p h =>
    hp p (mem_union_left Q (mem_inter.mp h).1))).2
  have dle : density P * density Q ≤ density (P ∪ Q) := by
    rw [← dd]
    simpa using mul_le_mul_of_nonneg_left qle pnon
  have ce : (2:ℝ)^((P ∪ Q).card-1) ≤ 2^(P.card+Q.card-1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right (card_union_le P Q) 1)
  have le := mul_le_mul_of_nonneg_left dle (show 0 ≤ (n:ℝ) by positivity)
  rw [rawSieve hu hv]
  change (n:ℝ)*density P*density Q - 2^(P.card+Q.card-1) < (survivors (P ∪ Q) n).card
  linarith [(abs_lt.mp est).1]

noncomputable def capacity (x v : ℕ) : ℝ :=
  (x:ℝ) * (density v.primeFactors)^2 - (4:ℝ)^v.primeFactors.card/2

/-- Uniform diagonal lower bounds suffice for the common neighbors of a pair. -/
theorem capacityPair {x u v : ℕ} {r : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : u ≠ v) (hr : 0 ≤ r) (cu : r ≤ capacity x u) (cv : r ≤ capacity x v) :
    r < (raw x u v).card := by
  let a (z : ℕ) := Real.sqrt (x:ℝ)*density z.primeFactors
  let e (z : ℕ) := (2:ℝ)^z.primeFactors.card * (Real.sqrt 2 / 2)
  have r₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have rx : (Real.sqrt (x:ℝ))^2 = (x:ℝ) := Real.sq_sqrt (by positivity)
  have a0 (z) : 0 ≤ a z := mul_nonneg (Real.sqrt_nonneg _)
    (densityBounds (fun _ h => Nat.prime_of_mem_primeFactors h)).1
  have e0 (z) : 0 ≤ e z := by dsimp [e]; positivity
  have cap (z) : (a z)^2-(e z)^2=capacity x z := by
    simp only [a,e,capacity,mul_pow,div_pow,rx,r₂,← pow_mul]
    rw [Nat.mul_comm z.primeFactors.card 2,pow_mul]
    norm_num
    ring
  have cone {z} (h : r ≤ capacity x z) : e z ≤ a z := by
    rw [← cap] at h
    nlinarith [a0 z,e0 z,sq_nonneg (a z-e z)]
  have cc := rawLower hu hv hne x
  have rhs : a u*a v = (x:ℝ)*density u.primeFactors*density v.primeFactors := by
    dsimp [a]
    nlinarith only [congrArg (fun t : ℝ => t*density u.primeFactors*density v.primeFactors) rx]
  have nz : 0 < u.primeFactors.card+v.primeFactors.card := by
    by_contra! h
    have hu' := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp (show u.primeFactors.card=0 by omega))
    have hv' := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp (show v.primeFactors.card=0 by omega))
    exact hne ((hu'.resolve_left hu).trans (hv'.resolve_left hv).symm)
  have prodE : e u*e v = 2^(u.primeFactors.card+v.primeFactors.card-1) := by
    have ex : u.primeFactors.card+v.primeFactors.card =
        (u.primeFactors.card+v.primeFactors.card-1)+1 := by omega
    calc
      _ = (2:ℝ)^(u.primeFactors.card+v.primeFactors.card)/2 := by
        rw [pow_add]
        dsimp [e]
        nlinarith only [congrArg (fun t : ℝ =>
          (2:ℝ)^u.primeFactors.card*2^v.primeFactors.card*t) r₂]
      _ = _ := by
        conv_lhs => rw [ex,pow_succ]
        ring
  apply gram_rank (e0 u) (e0 v) (cone cu) (cone cv) hr
  · rwa [cap]
  · rwa [cap]
  · rwa [rhs,prodE]


noncomputable def lowCapacity (n x y : ℕ) :=
  (odds n).filter (fun v => capacity x v ≤ (y:ℝ))

/-- The two one-dimensional distribution inequalities imply every required odd cycle. -/
theorem cycleFromDistributions {n Y : ℕ} (hm : n/6 ≤ Y)
    (hzero : (lowCapacity n (n/2) 0).card = 0)
    (heven : ∀ y, 0 < y → y ≤ Y → (lowCapacity n (n/2) y).card < y)
    (hfull : ∀ j, 0 < j → j ≤ n/6 →
      (lowCapacity n n (n-threshold n + n/6+j-1)).card ≤ Y+1-n/6+j-2) :
    cycleClaim n := by
  intro A hA hc l hl h₁ h₂
  obtain ⟨k,rfl⟩ := hl
  have hk : 0 < k := by omega
  have hm' : k ≤ n/6 := by omega
  let b := (evenInterval n \ A).card
  let B := Y+1-n/6
  let x := if b < B then n/2 else n
  let cut (j : ℕ) := if b < B then b+j-1 else n-threshold n+n/6+j-1
  let low (j : ℕ) := lowCapacity n x (cut j)
  refine cycleFromProfile hk hm' A hA hc (capacity x) low ?_
  intro j hj hjk
  have hjm := hjk.trans hm'
  refine ⟨?_,?_,?_⟩
  · change (if (low j).card ≤ b then 0 else (low j).card-b+1) < j
    by_cases hb : b < B
    · simp only [low,x,cut,hb,if_true]
      have bound : b+j-1 ≤ Y := by dsimp [B] at hb; omega
      by_cases hz : b+j-1=0
      · simp [hz,hzero,hj]
      have h := heven (b+j-1) (by omega) bound
      split_ifs <;> omega
    · simp only [low,x,cut,hb,if_false]
      have h := hfull j hj hjm
      dsimp [B] at hb
      split_ifs <;> omega
  · intro u hu ou v hv hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,ou⟩,hw.trans (mem_filter.mp hv).2⟩
  · intro u hu ou nu v hv ov nv hne
    have strong {v} (hv : v ∈ Icc 1 n) (ov : v%2=1) (hn : v ∉ low j) :
        (cut j:ℝ) ≤ capacity x v := by
      exact (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,ov⟩,h⟩))).le
    have hh := capacityPair (Nat.ne_of_gt (mem_Icc.mp hu).1) (Nat.ne_of_gt (mem_Icc.mp hv).1)
      hne (show 0 ≤ (cut j:ℝ) by positivity) (strong hu ou nu) (strong hv ov nv)
    have hh' : cut j < (raw x u v).card := by exact_mod_cast hh
    by_cases hb : b < B
    · left
      rw [rawEven _ _ _ ou ov]
      simp only [cut,x,hb,if_true] at hh'
      change j+b ≤ _
      omega
    · right
      simp only [cut,x,hb,if_false] at hh'
      have allc := rawFull n u v
      have cn := card_le_card hA
      simp only [Nat.card_Icc] at cn
      omega

noncomputable def numerator (v : ℕ) := ∏ p ∈ v.primeFactors, (p-1)
noncomputable def denominator (v : ℕ) := ∏ p ∈ v.primeFactors, p

theorem denominator_pos (v : ℕ) : 0 < denominator v :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

theorem densityRatio (v : ℕ) : density v.primeFactors = (numerator v : ℝ) / denominator v := by
  simp only [density, numerator, denominator, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p h
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).one_le]
  have hpos : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  push_cast
  field_simp

/-- The least natural threshold at which a vertex enters the lower tail. -/
noncomputable def capacityKey (x v : ℕ) :=
  let d := denominator v ^ 2
  let t := 2*x*numerator v^2 - 4^v.primeFactors.card*d
  (t+(2*d-1))/(2*d)

theorem capacityKey_le (x v y : ℕ) : capacityKey x v ≤ y ↔ capacity x v ≤ (y:ℝ) := by
  let a := numerator v
  let d := denominator v
  let q := 4^v.primeFactors.card
  have hd : 0 < d := denominator_pos v
  have hd' : 0 < 2*d^2 := by positivity
  have he : capacityKey x v ≤ y ↔ 2*x*a^2 ≤ (2*y+q)*d^2 := by
    change (2*x*a^2-q*d^2+(2*d^2-1))/(2*d^2) ≤ y ↔ _
    rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul hd']
    rw [Nat.add_mul,Nat.add_mul]
    simp only [Nat.one_mul]
    have eq₁ : y*(2*d^2)=2*y*d^2 := by ring
    rw [eq₁]
    omega
  rw [he]
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hsq : 0 < (d:ℝ)^2 := by positivity
  have ee : capacity x v ≤ (y:ℝ) ↔ 2*(x:ℝ)*(a:ℝ)^2 ≤ (2*y+(q:ℝ))*(d:ℝ)^2 := by
    simp only [capacity,densityRatio,div_pow]
    change (x:ℝ)*((a:ℝ)^2/(d:ℝ)^2) - (4:ℝ)^v.primeFactors.card/2 ≤ _ ↔ _
    have hq : (q:ℝ)=(4:ℝ)^v.primeFactors.card := by simp [q]
    rw [hq]
    rw [sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ hsq]
    constructor <;> intro h <;> linarith
  rw [ee]
  exact_mod_cast Iff.rfl

noncomputable def weakCount (h x y : ℕ) := ((odds h).filter (fun z => capacityKey x z ≤ y)).card

theorem weakCount_bound {n hi lo x y t : ℕ} (hn : n ≤ hi) (hx : lo ≤ x) (hy : y ≤ t) :
    (lowCapacity n x y).card ≤ weakCount hi lo t := by
  apply card_le_card
  intro v hv
  obtain ⟨ho,hc⟩ := mem_filter.mp hv
  obtain ⟨hvN,odd⟩ := mem_filter.mp ho
  have hlo : capacity lo v ≤ capacity x v := by
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right
      (show (lo:ℝ) ≤ (x:ℝ) by exact_mod_cast hx) (sq_nonneg _)) _
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hvN).1,
    (mem_Icc.mp hvN).2.trans hn⟩,odd⟩,(capacityKey_le _ _ _).mpr
    (hlo.trans (hc.trans (by exact_mod_cast hy)))⟩

/-- A pair of integer histograms for one block covers every interval endpoint in it. -/
theorem distributionBlock {lo hi Y : ℕ} (hm : hi/6 ≤ Y)
    (hz : weakCount hi (lo/2) 0 = 0)
    (he : ∀ y, 0 < y → y ≤ Y → weakCount hi (lo/2) y < y)
    (hf : ∀ j, 0 < j → j ≤ hi/6 →
      weakCount hi lo (hi-threshold hi +hi/6+j-1) ≤ Y+1-hi/6+j-2)
    {n : ℕ} (ha : lo ≤ n) (hb : n ≤ hi) : cycleClaim n := by
  have hmn : n/6 ≤ hi/6 := Nat.div_le_div_right hb
  have hq : lo/2 ≤ n/2 := Nat.div_le_div_right ha
  apply cycleFromDistributions (hmn.trans hm)
  · exact Nat.eq_zero_of_le_zero ((weakCount_bound hb hq le_rfl).trans hz.le)
  · exact fun y h₁ h₂ => (weakCount_bound hb hq le_rfl).trans_lt (he y h₁ h₂)
  · intro j hj hj'
    have hdiff : n-threshold n ≤ hi-threshold hi := by rw [missingBudget,missingBudget]; omega
    exact (weakCount_bound hb ha (show n-threshold n+n/6+j-1 ≤ hi-threshold hi+hi/6+j-1 by omega)).trans
      ((hf j hj (hj'.trans hmn)).trans (by omega))

noncomputable def oddList (n : ℕ) := (List.range ((n+1)/2)).map (fun i => 2*i+1)
noncomputable def sortedKeys (n x : ℕ) := ((oddList n).map (capacityKey x)).mergeSort

theorem count_sortedKeys (n x y : ℕ) :
    weakCount n x y = (sortedKeys n x).countP (fun t => decide (t ≤ y)) := by
  have he : odds n = (oddList n).toFinset := by
    ext v
    simp only [odds,mem_filter,mem_Icc,oddList,List.mem_toFinset,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨⟨hl,hh⟩,ho⟩
      exact ⟨v/2,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  have hn : (oddList n).Nodup := List.Nodup.map
    (show Function.Injective (fun i : ℕ => 2*i+1) from by intro i j h; dsimp at h; omega)
    List.nodup_range
  rw [weakCount,he,hn.card_eq_countP,sortedKeys,(List.mergeSort_perm _ _).countP_eq,List.countP_map]
  rfl

/-- Structural recursion for trial division, allowing the kernel to reduce closed tests. -/
noncomputable def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, k => if n < k*k then n else if n%k=0 then k else trial n fuel (k+2)

theorem trial_bound (n fuel k : ℕ) (h : n < (k+2*fuel)^2) :
    trial n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,pow_two] at h
    rw [trial,Nat.minFacAux,if_pos h]
  | succ f ih =>
    rw [trial,Nat.minFacAux]
    by_cases hlt : n < k*k
    · simp [hlt]
    · simp only [hlt,if_false,Nat.dvd_iff_mod_eq_zero]
      split_ifs
      · rfl
      · exact ih _ (by convert h using 2; omega)

noncomputable def smallFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n < 2 then [] else
    let p := if n%2=0 then 2 else trial n 46 3
    p :: smallFactors f (n/p)

theorem smallFactors_correct (f n : ℕ) (hb : n < 8192) (h : n < 2^(f+1)) :
    smallFactors f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero =>
    have hs : n=0 ∨ n=1 := by norm_num at h; omega
    rcases hs with rfl|rfl <;> simp [smallFactors]
  | succ f ih =>
    rcases n with _|n
    · simp [smallFactors]
    rcases n with _|n
    · simp [smallFactors]
    let v := n+2
    have hs : v < (3+2*46)^2 := by dsimp [v]; omega
    have eq : (if v%2=0 then 2 else trial v 46 3) = v.minFac := by
      rw [trial_bound _ _ _ hs,Nat.minFac_eq]
      simp only [Nat.dvd_iff_mod_eq_zero]
    change (if v<2 then [] else (if v%2=0 then 2 else trial v 46 3) ::
      smallFactors f (v/(if v%2=0 then 2 else trial v 46 3))) = _
    rw [if_neg (show ¬v<2 by dsimp [v]; omega),eq,Nat.primeFactorsList_add_two n]
    congr 1
    have hv : 2 ≤ v.minFac := (Nat.minFac_prime (show v≠1 by dsimp [v]; omega)).two_le
    have hd : v/v.minFac ≤ v/2 := Nat.div_le_div_left hv (by decide)
    apply ih
    · dsimp [v] at *; omega
    · rw [pow_succ] at h
      dsimp [v] at *
      omega

noncomputable def fixedKey (x v : ℕ) :=
  let ps := (smallFactors 13 v).toFinset
  let d := (∏ p ∈ ps, p)^2
  let a := ∏ p ∈ ps, (p-1)
  (2*x*a^2 - 4^ps.card*d + (2*d-1))/(2*d)

theorem fixedKey_eq {v : ℕ} (hv : v < 8192) (x : ℕ) : fixedKey x v = capacityKey x v := by
  simp [fixedKey,capacityKey,numerator,denominator,smallFactors_correct _ _ hv
    (show v < 2^(13+1) by norm_num; omega)]

/-- Count an arbitrary consecutive segment of the odd positions. -/
noncomputable def chunk (x y : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, i => (if fixedKey x (2*i+1) ≤ y then 1 else 0) + chunk x y t (i+1)

theorem chunk_count {n : ℕ} (hn : n < 8192) (x y : ℕ) :
    weakCount n x y = chunk x y ((n+1)/2) 0 := by
  rw [count_sortedKeys,sortedKeys,(List.mergeSort_perm _ _).countP_eq]
  simp only [oddList,List.countP_map]
  have aux (t i : ℕ) (hi : i+t ≤ (n+1)/2) :
      ((List.range' i t).countP (fun a => decide (capacityKey x (2*a+1) ≤ y))) =
        chunk x y t i := by
    induction t generalizing i with
    | zero => simp [chunk]
    | succ t ih =>
      rw [List.range'_succ,List.countP_cons,chunk,ih _ (by omega),fixedKey_eq (by omega)]
      by_cases z : capacityKey x (2*i+1) ≤ y <;> simp [*,Nat.add_comm]
  simpa [Function.comp_def,List.range_eq_range'] using aux ((n+1)/2) 0 (by omega)

noncomputable def indicators (key : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => (if key ≤ y then 1 else 0) + 8192 * indicators key ys

noncomputable def cellCode (x : ℕ) (cuts : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, i => indicators (fixedKey x (2*i+1)) cuts + cellCode x cuts t (i+1)

theorem cellCode_add (x : ℕ) (cuts : List ℕ) (a b i : ℕ) : cellCode x cuts (a+b) i =
    cellCode x cuts a i + cellCode x cuts b (i+a) := by
  induction a generalizing i with
  | zero => simp [cellCode]
  | succ a ih => rw [Nat.succ_add,cellCode,cellCode,ih,show i+1+a=i+(a+1) by omega,Nat.add_assoc]

theorem cellCode_cons (x y : ℕ) (ys : List ℕ) (t i : ℕ) :
    cellCode x (y::ys) t i = chunk x y t i + 8192*cellCode x ys t i := by
  induction t generalizing i with
  | zero => simp [cellCode,chunk]
  | succ t ih => rw [cellCode,indicators,ih,chunk,cellCode]; omega

theorem chunk_le (x y t i : ℕ) : chunk x y t i ≤ t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [chunk]; have := ih (i+1); split_ifs <;> omega

theorem chunk_mono {x y z t i : ℕ} (h : y ≤ z) : chunk x y t i ≤ chunk x z t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [chunk,chunk]; have := ih (i := i+1); split_ifs <;> omega

noncomputable def cellCheck (budget : ℕ → ℕ) (stop : ℕ) : ℕ → List ℕ → ℕ → Bool
  | start, [], _ => decide (stop < start)
  | start, y::ys, c => decide (start ≤ y ∧ c%8192 ≤ budget start) &&
      cellCheck budget stop (y+1) ys (c/8192)

theorem cellCheck_sound {budget : ℕ → ℕ} (hm : Monotone budget) (stop start : ℕ) (cuts : List ℕ)
    (x t i : ℕ) (ht : t < 8192) (h : cellCheck budget stop start cuts (cellCode x cuts t i) = true) :
    ∀ z, start ≤ z → z ≤ stop → chunk x z t i ≤ budget z := by
  induction cuts generalizing start with
  | nil =>
    have hs : stop < start := of_decide_eq_true h
    omega
  | cons y ys ih =>
    rw [cellCheck,cellCode_cons] at h
    have hc := chunk_le x y t i
    have hd : chunk x y t i < 8192 := hc.trans_lt ht
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd,Nat.add_mul_div_left _ _ (by decide : 0<8192),
      Nat.div_eq_of_lt hd,Nat.zero_add,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    intro z hz hz'
    by_cases e : z ≤ y
    · exact (chunk_mono e).trans (h.1.2.trans (hm hz))
    · exact ih _ h.2 _ (by omega) hz'

theorem checkedCells (lo hi Y : ℕ) (ec ac : List ℕ) (E C : ℕ) (hh : hi < 8192) (hm : hi/6 ≤ Y)
    (evalE : cellCode (lo/2) ec ((hi+1)/2) 0 = E)
    (evalC : cellCode lo ac ((hi+1)/2) 0 = C)
    (he : cellCheck (fun z => z-1) Y 0 ec E = true)
    (hf : let m := hi/6
          let off := hi-threshold hi+m
          cellCheck (fun z => Y+1-m+(z+1-off)-2) (off+m-1) off ac C = true) :
    ∀ n, lo ≤ n → n ≤ hi → cycleClaim n := by
  subst E C
  have ht : (hi+1)/2 < 8192 := by omega
  have he' := cellCheck_sound (fun _ _ h => Nat.sub_le_sub_right h 1) _ _ _ _ _ _ ht he
  intro n hlo hhi
  apply distributionBlock hm ?_ ?_ ?_ hlo hhi
  · rw [chunk_count hh]
    exact Nat.eq_zero_of_le_zero (he' 0 le_rfl (Nat.zero_le _))
  · intro y hj hj'
    rw [chunk_count hh]
    have hh' := he' y (Nat.zero_le _) hj'
    omega
  · let m := hi/6
    let off := hi-threshold hi+m
    let budget (z : ℕ) := Y+1-m+(z+1-off)-2
    have mon : Monotone budget := by intro a b h; dsimp [budget]; omega
    have ha := cellCheck_sound mon _ _ _ _ _ _ ht hf
    intro j hj hjm
    rw [chunk_count hh]
    have hh' := ha (off+j-1) (by omega) (by omega)
    change _ ≤ Y+1-m+(off+j-1+1-off)-2 at hh'
    rwa [show off+j-1+1-off=j by omega] at hh'

noncomputable def chunkFacts (x : ℕ) (cuts : List ℕ) (s : ℕ) : List ℕ → ℕ → Prop
  | [], _ => True
  | c::cs, i => cellCode x cuts s i = c ∧ chunkFacts x cuts s cs (i+s)

theorem sumChunks (x : ℕ) (cuts cs : List ℕ) (r rest : ℕ)
    (hs : chunkFacts x cuts 64 cs 0)
    (hr : cellCode x cuts r (cs.length*64) = rest) :
    cellCode x cuts (cs.length*64+r) 0 = cs.sum + rest := by
  have gen (l : List ℕ) (i : ℕ) (h : chunkFacts x cuts 64 l i)
      (ht : cellCode x cuts r (i+l.length*64) = rest) :
      cellCode x cuts (l.length*64+r) i = l.sum+rest := by
    induction l generalizing i with
    | nil => simpa using ht
    | cons c l ih =>
      obtain ⟨h₁,h₂⟩ := h
      have hh := ih (i+64) h₂ (by simpa [List.length_cons,Nat.add_mul,Nat.add_assoc,
        Nat.add_comm,Nat.add_left_comm] using ht)
      simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
      rw [show l.length*64+64+r=64+(l.length*64+r) by omega,cellCode_add,h₁,hh]
      omega
  exact gen cs 0 hs (by simpa using hr)

noncomputable def factorTable : ℕ → ℕ
  | 0 => 0x207e03f9002001501400f6401400b406003ba00c009d01600e640e00714048037903601b481a80d6c060069206603390320195005004240c0061404802fa01e017501200b640b0059403802ba020015481480a64004003204e027a01e0135002001e40900492046023a016011481080868060041400c00a901e00f480e80768048039402801b901a00d50080066400c007202e017a004003c80a8056405002940180139012009500600468028021201e00f900e007480080064008005201600ba0060054804802640200114008007900600348028016400400320060039002001480080060002001
  | 1 => 0x608007fa06e03f483e81f681480f940d807ba00c008c800800641e00f120ee077a04e03b502e01d641d00e960780739072039483881c6801000f20de06fa060037502401b681680d940a806ba046035483481a681680d1402c022a050033502a019681080c920c606390620315818018641800c120be05fa0060055028017681200b9407805b905a02d482c816680e80b14018011905602b50090072401800d20a6053b0280294828814681080a1406804f904e027501e01368040033209604b904a0255003002a80e00914078047a02e0234822811641100894008007a0360214820810680a8081
  | 2 => 0x217e0bfa07e05f485e82f682a0179400800790ba05d504e02e680a007b216e0b7a09005b50050042402401321660b3b060059504602c642c0161401801390ae057485682b6c1601592006003a096055503802a642a015141080a7a02401bc8528296822814940d80a3a0180105048028681a8141411809f909e04f580c00d24270139213609ba06604d484c826681e013140c8097a07e04b50420256802802140e8093909204950300246402001140f008fb048047484682364230119403c02e908a045500a006ec120111210e0879086043502c021681a01092106083a01c015d03602064200101
  | 3 => 0x41b00ff90fe07f5006004e83201f921f60fba0a607d487c83e683481f16050052a0e007b487a83d682881e921e60f3a0c0079584203c683601e121de0efa034027d01200be83481d941380eba0c6075487483a6c1e01d121ce0e790e60735008006643901c961200e3a0960715064038643801c141280dfa0b006f486e8376801801521b60dba0c606d5838036643601b121ae0d7b07806b505a03568080055405c04690d20694868834682281a141480cfa0ae06750440336433019941680cba004003d05a0326432019160d80c790c6063504e0316820818941600c390c206150150102c1e0181
  | 4 => 0x408c06aa024016d07e04f68348279227613ba12009d585a04e640080054210137a016011489a84d644d026961401339132099508a04c6c2a0261225e12fa01400dd021019244b0259225612ba0c6095586004a644a02514188127a10e09348928496c0c00c34208123a0f60915060048644802414058039a0be08f488e84764470239400c00aa0e008d488c8466c28023141f8117911608b5848045683a822941f8113a03c02dc88884468360221416810f910e087500f009a82c821941a810ba0f0085501d0162402c01741e0107b01801a4882841644102094158103a0e6081506604068048039
  | 5 => 0x42b817fb04003fd0a205f645f02f961b817b917a0bd509605e683e82f122ee177a13e0bb502901f284a02e922e6173b0d80b948b885c685282e16030034916e0b750a805b6400400322d616ba038024507805a684c82d122ce167a0ee0b35878059685282c9409c07691620b150960586c2e02c1428815f915e0af5074057685002b9422815bb03c039c8ac856684e02b141c8157a1100ab48aa855683882a9424015391520a95002001e45402a1425814fa0de0a7509a0536c360299618014b914a0a548a4852681200db420814791460a3585a051684882892286143b0a80a148a085064500281
  | 6 => 0x42c81bfa19e0df5005004285e837923761bbb0e80dd48dc86e646e037142481b791b60db50060046818012343181b3a1860d9500800668560361235e1afb0f00d748d686b646b0359609008e91aa0d550c606a68468351403c026a018010508c0696403801d23461a3a01e01750a6068680c0077422819f919e0cf48ce8676c0a00a5233619b919a0cd5824022285e83314288197a10e0cb48ca865646503294218193b1080c950b40646816010b42e018f918e0c75868063685a031942a018ba1060c548c4862684e0311403802ba15e0c350b40616c360309407804d91820c1508006064600301
  | 7 => 0x62581ff91fe0ff48fe87f681c015362a01fb91fa0fd50a807e647e03f143a81f7b1080fb50e807d6c5a03e9404803791f20f950c607c685283e123de1efa1ce0f7588a07b686203d923d61eba06c051d0dc07a647a03d16060061a19e0f348f28796c4803c923c61e3a1800f150350282403c01f43301dfb1180ef50be077647703b942781dba1b00ed48ec8766c06006943701d791d60eb509c075647503a962801d3a1360e9501b010a47403a140cc09aa04802e50d2073684c839923961cba1860e5587807268668391238e1c7a06404bc8e2871685a038961f81c3a1a00e150d20706c420381
  | 8 => 0x247e23fa17e11f510e08f6872047940fc0bea1e611d510808e685e84714388237a1fe11b58a808d648d04694084050a004003c91888c6882846142e822f922e11750de08b6c4e045943e822b922a115501400f6c600451244e227a16e11350ea0896489044962402239222111491088868028021243e21fb16810f5009007287e843943d821ba16610d502a01ae87e043160c00b2921610b50f00856c4604292426213921210950b008468708421434820fa00c009c9068836483041942b820bb16810550de08268568411240e207a1e0103582c02b248104092406203a00600550ea080681400cd
  | 9 => 0x24fe27f927e13f582001fe89484f944b027ba02e023510e09e6c6e04f14348277a24013b493a89d686884e943e8273a2161395045034249c04e1449826fb148137511809b689004d962b826b926a13558d809a6822019b24ce267926613350cc0996803002324c6263b168131511e098649804c14008007925e12f51020976c5a04b9446025ba1e012d50c8096649604b14438257b06c063d0ee095649504a94318253a23012949288946c4e04a1404802d924e12750410312884849940b8075b1601254924892687c84914308247a1d01234922891680a80814438243a210121607809064900481
  | 10 => 0x63182bfa23015f514a0af6874857925762bba27615d583c03a2894857144f82b7a1ce15b51440ad688a056943982b392b215951260ac68040033402801b92ae15750e40ab6404802525562abc12015551420aa64aa0551412c0e2a27e153510e0a96c64054944802a3a27615150e00a86886054144e029fa09406fd1320a7688e853962c029ba27614d4802801686e8531252e297a0680425003002a4a505292526293a1b614951060a468960521631828fb1e014749468a36c1c01b3251628b928a14550d80a264a205116360287a1ae14349428a164a1050960f00d6a20014149408a06c5a0501
  | 11 => 0x44c82ffb1b017f497e8bf68ac85f943f82fba07804c497c8be6803002740b406ca2d017b58c80bd68b005e925e62f3a1f617951540bc6c7e05e1414c0faa2be17749768bb687c85d964202eb92ea17558d20ba64ba05d125ce2e7b02802949728b964b905c963802e3a276171503a024e87a85c125be2dfa2a016f505103d289205b964382dba1e616d496c8b668ac85b163002d792d616b496a8b56c2101e325a62d3a02001558d80b468a285a1259e2cfa1de16758f00b364b30599406804f92ca16549648b26c12011d258e2c7a054032d8d20b168a2058944682c3a09c075d1480b064b00581
  | 12 => 0x267e33fa2ee19f58ea0cf64cf0679452833bb1f819d517a0ce68c00671407805bb22819b51860cd6888866945c8333933219958d80cc68c08661457032fa0b4087c9968cb68060041443832b932a19549948ca6c0f00e764803279326193505904324c906492646323b1a819151560c864c8064163c031f931e18f59180c7680e80b145e831ba2a618d500b008a89e0631262e317b1e018b498a8c568b886296030034a03c023c9888c468828621261e30fa27018751040c368a68619261630ba0ac081d1360c264c206116398307930618359200c16c6606092606303a2d6181500900728b60601
  | 13 => 0x418c12a937e1bf49be8df706006f926f637ba3301bd51280de64de06f141180b1a0c4093d94a0dd68d206e96438373a2c01b951a40dc689286e126de36fa2ee1b7581801864db06d9466036bb2081b549b48da68ae06d163d836793661b3519e0d968300243456836393621b151200d86ca206c1461835fb05805649ae8d764d706b9417c11ea3201ad5006004688e86b1465835793561ab511c0d56c9606a94618353a00600549a88d464d406a1638034f934e1a7518c0d3688c869945a034ba2a01a55850046240500294630347b1f81a35042029e8b28689445834393421a149a08d06c24022b
  | 14 => 0x47083bfa046035517e0ef64ef07796090088a3861dd49dc8ee6c7e077146b83b793b61db506904f28ca876945e83b3a2761d951c20ec64ec076164803afb2a01d751920eb6c2d027327563ab93aa1d55002001e4ea0751274e3a7b2101d349d28e968ba0749402c02293a21d1501e011e89a874164e039fa3601cf51340e76405402b273639bb0a0099d1b00e668c4873144c8397a33e1cb516e0e56c8a07292726393a3661c9585404c2824016d271e38fa25e1c751a80e368d687196050052a06c040c9c48e2681080c94678387a024017d12c0e164e107094600383a2561c151660e068ca8701
  | 15 => 0x47903ffa3301ff507105528ea07f927f63fbb2401fd59680fe68ee87f145483f793f61fb49fa8fd6801000f406003ba3c61f951500fc64fc07e165a03efb2581f749f68fb681e011f41bc14ea3201f549f48fa6c9a07d127ce3e793e61f360d80f964f907c947083e3b0c00a5c9f08f868c607c145283dfa34e1ef49ee8f768a487b941380c593da1ed502401b68de87b146903d7b2081eb51c20f568ea07a945183d3a3961e959600f46c2d028b279e3cf93ce1e759220f368c2079947383cba2861e5519e0f268de0791615014293c61e349e28f168a0878947303c3b07806051400f068e00781
  | 16 => 0x60e00d9a41021f51f210f683c02d347a843ba36021d593210e650e087147e0437a2ce21b51ae10d650d086941dc166a39621951f810c70780861285e42f942e217594a10b650b085965a042ba04e03b4a1490a650a08514588427a02001551e01096c9608494798423a3f0211585c05825080841283e41fb28820f503f025a8d20839457841ba3b620d4a0c906683a02bb4688417b31820b5940105650508292826413b2282094a08904650408216078073a3de2075052033e8ac8819479840b940a20559381026cae0811280e407a0e40abd1ea101681400bb6440403940220151b610068aa8801
  | 17 => 0x41140a4b2b823f502d01a251f08f9608007f947a23d522211e6ca208f128ee477a39023b517c11d651d08e94888473b0dc0bdd848038e51c08e145e846f946e2374a3691b6c9608d9487046bb360235507d05e290e08d16640467a2ee2334a32919690208c964f8463a3802314a30918681480f928be45f945e22f59281176cd208b9484045ba2e622d5208116682c01bd61b0172945622b51da11568b888a946e84539452229594a1146405c02f289e44fb01801a4a269136906889945b844b900600351b61126ca808914750447a3de22348008006cc608894828443a2d62214a2091068e88881
  | 18 => 0x67804bfa40e25f519412f683001e529764bba10c0c9d24412e652e097184204b7a46e25b4a5a92d6cb4096948f84b3b360259502c0216400c007295e4afb2e025751de12b652b095946384ab94aa25559c212a6c34031b294e4a794a6253596812965290949404802fb2a02514a5092869188941420c18ab34824f522812768c4893947e049b949a24d5938126690e0931292e497a01c015ca4a9256cc60929657849394922494a489246cb40921474848f948e247586c06129100919485848bb0780745226122690689114608487a3de24351ce1216840030329064839482241518012068e60901
  | 19 => 0x46a84ff94fe27f59b013f6cc609f929f64fb94fa27d508d06a28fe09f129ee4f7b03c039ca7a93d693089e96060061a4a02794a7893c6846034b406c042a0c807e500e00ae53b09d948e84eba34627551f613a690c89d1403c02ea48027352521396ca609c929c64e3a4b0271583002ca91a89c147c84dfa1140cfd256137692489b946784dbb34826d523a13668ce89b149484d794d626b5814014a53509a948404d3a3362694a689346ce009a146684cfa48e2674a669336c12011147a84cba456265597a13269248991298e4c7b288263520a13165310989421c19694c226151e613068ca8981
  | 20 => 0x2a7e53fb2c829f4a9e94f691e8a79667853b953a29d506a042e80280212a6e537a4e029b597a14d6cf00a692a66533a3762994a9894c654c0a6161d01baa46e297525814b68dc8a592a5652ba02c01cd1b814a69368a5167e0527a1240dbd9e014965490a4946d8523a4a629152761486c06006949d851f951e28f503002465470a39482851bb31828d522e14665460a316618517a41028b52641456804003349a0513a09c05cd95814465440a212a1e50fa35e28752521436ce60a1961e01aea4d02854a8494268d68a114198101a4ce28351ac14169128a094960503b048047524414069260a01
  | 21 => 0x48c857fa5402bf51d415f64068035496057bc2802bd4abc95e655e0af1426c1d295762bb59f815d6c1b018f2ae657395722b951d015c69160ae140dc07ea06604d525215b655b0ad96120115a5362b5528815a6cd20ad12ace567b3a82b3509907329388ac94a50563a3962b159f815865580ac1661855f955e2af52941576c3c039349d855b955a2ad599a1566d080ab14888557a38e2ab4aaa95565550aa940c8097a0d8088524615468e28aa12a9e54fb4382a7596815365530a992a9654bb0fc0e1caa4952690e0a916680547a5102a34aa29516cd20a8960f00c095422a1588407025500a81
  | 22 => 0x40d80a3a5602df4ade96f6cdc0b7949285bba4e62dd51e816e695e0b712b6e5b7b030030d2be16d695a8b6966785b395b22d95a0816c68f28b614af05af95ae2d758900792cf60b592b565aba3c62d5529a16a656a0b5166005a7a51e2d35057033a81a81412b465a3a4802d1500f00ba95a8b412b3e59fb3302cf501600e681800dd62301dea5462cd52b21666cbe0b31499059795962cb51dc16565650b2948e8593a13c0edcac89646d0e0b2166c058fa4702c74ac696368ec8b194a6058b958a2c5580c00d25620b114a68587b3702c35280161683802354758583b4382c14ac0960684e03ab
  | 23 => 0x4b885ffb12c0ffcafe97f69320bf947f85fb95fa2fd5a5217e68fe8bf168a05f7a5be2fb503802a657d0be94ac85f3c2a02f952c817c657c0be147e85ef95ee2f7525e17b685403f34a205eba5702f551f817a680500372bce5e7b3a82f34af297969428bc962101f6a5962f14af09786ce80bc14b405dfa4b02ef616817765770bb92bb65dba02401bd25617669680bb147c85d7a0b406ad2ca1756cc60ba94af85d3a5462e950a507c29560ba16180129a3de2e74ae697365730b9967385cba4a02e54ae49726c4503db4a785c795c62e3598817165710b894a985c3a3d62e152761706d0e0b81
  | 24 => 0x4ab063fa5ee31f588c085297e8c792c7663ba42631d4b1c98e6c2401c74848637963631b50280176858042341f813da5d631959c218c658c0c612c5e62fb3483174b1698b697a0c594018013b4b0315527618a69068c514bb0627a5ee313520c1896d200c494a80623a15c105d2f418865880c4185a061fa5a030f52ee1876cde0c394bc861b900200150ad08225860c312c2e617a40e30b5a1018569608c296780613961230952ca1846c1601594b9860fa52e3075204183696c8c1949a860ba40630552bc18265820c11400c00aa4d03034b029816cea0c092c06603a5a0301585004ce9488c01
  | 25 => 0x48a867fb0d80a64b3e99f680a007b2cf667ba63633d618019e659e0cf169d8677a44e33b4b3a99d694a0ce942dc22696723394b3899c6cea0ce14a4866fa630337522419b6d4a0cd94c1866bb120111d06303aa9800cd14888667a6203335082051e9108cc92cc6663a576331500500429460cc14bb865fa43e32f4b2e99765970cb985a065b965a32d4b2c996680480394be0657b48832b59fa195695a8ca94c30653b3d8329528619469860ca142cc21a964e32752b21936c2a02854b6864b964a32559f819265920c914a08647b060059503601ee5910c894858643a5003214b209906cf00c81
  | 26 => 0x4ac86bfa47e35f5aa01af65af0d7942fc23eb4e035d530c1ae6d0e0d714ca86b7a5be35b59c81ad65ad0d694cf06b3a07e05f532e1ac684402ad67986afa60e35753121ab6d080d594aa86ab96aa35550bd08e296c8d512d4e6a7b38835353341a969908d4967f86a3a6663515a401a86c54046b2d3e69f969e34f52341a769520d394c6069bb084078d32a1a6697e8d314008007969634b4b4a9a569188d296a20693a5403495a0a1a465a40d212d1e68fa174117da581a369668d1948b868ba6203454b449a26cde0d112d0e687a600343589c08b29928d0969a0683b3e83414b409a065a00d01
  | 27 => 0x2dfe6ff96fe37f52541bf683601ff61e0165a18c129cb7c9be69ae8df168c06f7b52837b52fa1bd69288de92de66f396f2379589c0942d680de14d686efb0480444b769bb69620dd949386eb96ea3754b749ba6820818969606e796e63735a121b965b90dc92dc66e3b0b80b0532a1b869788dc162c024a96de36f5a881b769248db92db66dba08c04fd9f21b6695e0db14d206d7a184123cb6a9b569920da967406d3a5d63694b689b469228da14c586cfb50036750150102407403b41a40f8b438365508a056e99c8d9168406c796c63634b629b1703c04832d866c396c236152401b065b00d81
  | 28 => 0x49a873f973e39f53481cf70d80e794084050973a39d504403365ce0e714b88737a4ce39b4b9a9cd6d680e694998733b52839953721cc686604cb4d3872f972e397580c00d25cb0e592e5672ba4c639553601ca696e0e5162d0262a61e3934b929c96d1e0e496a80723a69039152601c869b80e414c3071fa004003cb8e9c7699c8e39497871b971a38d52d61c66d020e312e2e717a6ae38b58b4097280e00912e26713b4603895ab21c465c40e21678070f970e387535a1c3686404b32e1670bb4c838552581c2699e0e114d98707b43838352ce1c165c10e0960d80c7a6c038153481c06cee0e01
  | 29 => 0x4d9877fa4fe3bf5ab81df65df0ef949f877ba6663bd539c1de6c1000ff2eee77797763bb5a521dd69b08ee96a20773b4b03b953961dc69b60ee1405c046a5f03b74bb69db6d0e0ed94e3876b976a3b561b81da65da0ed14de0767a1a413bd32a1d9697a0ec96900763a6f63b14bb09d8693a8ec14258179a01e01350d109d25d70eb92eb675bb3e83ad538e1d665d60eb16858757a06003752ee1d5682281a1412c0aaa6f63a952701d46d3e0ea14dc874fb4983a74ba69d369c20e99629026e974a3a55ad01d26d180e912e8e747a1280ba5a401d16407803d2e86743b15c135d2e61d069c08e81
  | 30 => 0x2f7e7bfb5a03df52941ef69d00f794ee87bba5263dd5aa01ee69de8f71436c292a6fe3db4bda9ed6d060f692f667b3a6963d95a581ec69d88f614c487afb18c147cbd69eb65eb0f5987807aba1380c44bd49ea69468f512f4e7a797a63d358380366d7a0f492f467a3a5163d14bd09e86d5e0f414a2879fa75e3cf53421e7686c05136b4079ba7203cd52881e665e60f314108095c3603cb53701e565e50f29435c28697923c9501e01369428f2141d4114a7503c752841e369820f192f1678bb07806b53881e26d7a0f11680078797863c34bc29e169408f092f06783a6003c158b40a029c88f01
  | 31 => 0x82402aa97fe3ff4bfe9ff6d420ff94f787fbb5e83fd52a81fe6d860ff12fee7f7a09607150a2065e5fd0fe969f87f3a7503f9507b048ad0e0fe14ee07efa79e3f758c80a925fb0fd94ca87ebb4803f54bf49fa65fa0fd169d87e7a6503f353a21f9687005434d807e3a7263f15a181f869e60fc14f187dfb4e03ef4bee9f76c42032541280df97da3ed4bec9f66d320fb16b407d797d63eb5a3a1f569d88fa92fa67d3b16014dcbe89f465f40fa169d87cfa6ae3e75ae01f3680280214e587cb97ca3e550dd0a6298e0f914d507c7a52e3e353b21f169e00f8961a018da7703e1502d01a28018015
  | 32 => 0x4ff083fb18c15fcc1ea0f660f107968c083ba77641d4c1ca0e6d4a10714e10837a03802450e90af260d10696d80833a576419534620c69c0906169d882fa7ee41753f620b6c1e01d14fd082ba7e04155a5220a660a105142981a1b4f841353f020969d89049439c2b6b0c0094d3de2086d441041303e81f981e40f5a28207660710394de081ba1cc159db48206699e10314ac8817a7d040b4c0aa056d2610294ce88139812409500800666041021301e80fb0280295b2a20369da10194ab880ba7a640553362026872055b300e807a6de403501200de99a10094e88803a5564014c00a0069e01001
  | 33 => 0x500887f987e43f584203c6d8610f9506887ba5a643d4c3ca1e661e10f1608007fa73e43b541a21d6c6c05a330e6873a1580d85a8a21c6a0610e14e7086fa59e437535e21b69fc90d943bc2cea816435541421a70f010d14f78867b6e043352cc219661910c94d68863a034027d396218661810c14b2885fa6b042f4c2ea17696490b94f2885bb67842d5824023a61610b130ae857a58e42b53e821569aa10a9615013098524294c28a146c69058b6c6084f984e4275a8821369c690994ff084bb4684254c24a126612109141380eba7ce423583c0302d4810893086843984242152c021068060041
  | 34 => 0x4ba88bfa0b4065d0b206fec6905d350608bba87045d52e822e6d9e1171316e8b7a5ce45b501200b662d11696050052a8704594c58a2c69729161315e8afb5e845752e422b662b115950808abb1c0171d37622a6dc2115169d88a7a85e45354142296c3a037531468a398a245150f50b829d891414dc889fa5be44f53e8227662711396a8089ba6e044d5b60226682881e950a8897989644b5a482256a0a91293126893c438449542422469b6112143cc2daa7e0447541a223696c91194018011988a4455ab22226a0011114f78887b18016bcc42a216842026f4b5888398824415b18220696a9101
  | 35 => 0x50e08ffb4c847f4c7ea3f6a2c91f963602fe98fa47d539623e697e91f131ee8f7a84047b5ab223d6d8611e931e68f3a1fc17dd43823c6a2091e161e01c9a86047753d223b697c91d931d68ebb6684755006004e63a11d151408e7b0b40a2d38e2396a2211c96b408e398e24714c70a386c6405eb6d988dfa85e46f5ac02376a0a11b94e288dba5e646d543623669e491b143ec2f2a1680e24c6aa356d5411a931a68d398d246961f8234663411a150388cfa0a607d4c66a336da011996af88cba78646553fc232697691916d208c798c646350f90bb240840434f008c3c4204614c60a3066301181
  | 36 => 0x4ec893f993e49f5ae224f664f127951b893bb01801a4c9ca4e664e127160f00d6a8f049b5b7024d698892694fc0933a8a049951050c429d61261325e92fa61e497546e24b6dc2125969c092ba06c03dcc94a4a6882061b51b8927a7504935a9a2496a3292493246923a61649158a0074e64812414158103b73848f54322476d361239323691ba8d648d53082466646123161b014cb1cc183cc8aa45664512294c18913a7404894c88a4471201221321e90f990e48758cc0c12a301219506890ba60648553de242681200b96b5890799064835456241680480396d20903a7b64815ad82406a0a9201
  | 37 => 0x4ca897f997e4bf549825f699492f94f2897ba9064bd581e01cea2e12f15248977c4804bb548a25d6a4a92e94c98973a8164b953c625c682c821932de96fa88e4b7532425b686003c56ea096ba6464b5549225a665a12d1635032299664b354682596d5612c96f78963a03c026d320258665812c132be95fb1e018fdb30257665712b94c7895b995a4ad4caca56711812b132ae957a7fe4ab501d0162a3012a942f81ddb5e84a9544a2546a3292a16a9894fa7704a7543825368058045329694ba9064a55a78252684802a7328e947a62e4a3547e2516db0128963c0316a8664a153f6250698a9281
  | 38 => 0x6f789bfa67e4df4cdea6f69f213796bb89bba9204dd547a26e6c75067b43181f199b64db533c26d666d136933669b3b5284d9542626c683201c363f033a99ae4d753de26b6d7a135933569aba12c0b0db0026a6dce1351334e9a7a03c02dd4602696669134988a09a399a24d14cd0a686d86134151b899fa1880f651110cd2de61339333699bb5c84cd53d6266640200114cc899799964cb541a2656c6c06633326993a0a805e5b022646a5293216dc098fb5704c754a426366631319416810fa7a04c55480262699693116f0098799864c358180186a2893093306983a21c195d4922606d9e1301
  | 39 => 0x33fe9ffb7e04ff625827f667f13f952d89fbb6184fd4cfca7e69fe13f1400c00a99f64fb4cfaa7d69a893e94fe89f3a9064f9535027c6a2093e133de9efb1c01a7dc2027b667b13d94d389eb99ea4f558a807eed8c13d151f89e7a9904f351190d329fa13c953389e3b5a04f14cf0a786a4613c16a809dfa97e4ef4ceea776c2802314264168a7e04ed501400f6408c04733ae9d7b6304eb5ba82756a1a93a963f0346a9864e954742746c4203ed339e9cf99ce4e75aca2736a5a13996e809cba22c1a1cce4a72667213914d089c7c5a04e34ce2a7169a0938933869c3a9364e1584804566701381
  | 40 => 0x641036aa83051f509f05da9b4947941680c99a3a51d5ab828e668e1471346ea37b1ec1b3cd1aa8d6c5a04154d98a33a9b651954c828c6d9e14616de0a2fa9605175060048668b145953b0a2bb568515506903b2a2c94514d88a279a26513540e289689006c35378a239a2251162882886de0144153b0a1fb61850f4d0ea876a6e943960b00aca8a650d4d0ca8669ae9431342ea17a81050b535c2856a5214296f78a13a0be08f5406284668414216c80a0fa97e5074d06a836c0600695368a0ba9c0505511d0d62a4694116ea0a07b658503544a2816a6294094d58a03a05003354da280688e06ab
  | 41 => 0x40a806ba0c6095551429f6e0a14f94df8a7bb7e053d550a29e69be94f153f0a77a97e53b60c00df2a8a14e934e6a73a6f65394d38a9c6a1614e16cc0a6fa1440bed4ec29b689406f36f00a6b9a6a535537829a6409004951d0a67b11810a4d32a996a7014c94188127a9905315426298714a14c15420a5f9a5e52f5b482976a1214b934b6a5bb21c1b9d46e296669614b16b00a57aa0e52b5c382956da414a95360a53b70852951250dc269414a1349ea4fa6de52750d2083e69314996bb8a4ba95652554e62926c0c00c35368a479a46523536c2916a3294895068a43b66052154fc2906a761481
  | 42 => 0x357eabf9abe55f59140e52a8e95796ea0abba72655d50480286a6e95716d98ab7a89055b4d5aaad6c2a02613566ab39ab25595890088ea761561355eaafa71e5575c1a2ab6a22155944bc38eaa56555552e2aa6da815515108aa7b8705535b5a2a966a915495398aa3b0280294d50aa866a8154161b01849a9e54f543e2a769c495393536a9baa5054d50210192c5a043d7180a97b67854b4d4aaa566a51529609008e9a9254954862a46896070b351ea8fb7e854753842a36a6495193516a8bb6005455bd82a266a2151144ac382a9e05434d42aa16d6615095200a839a825415b2a2a06a7a9501
  | 43 => 0x4ea8affaa2057f55282bf6801000f35f6afbb87057d53a82be6aa815f15188af7a74e57b55462bd6aaa95e964203a6b828579550a2bc69d295e153d8aefaa805775ae82bb6e2815d935d6aeba01601155462ba6a2e15d14e88ae79ae657354aa2b96c1e01ad437822d9ae257151350e826b815c15488adfc4e056f4d6eab76aa495b96d80adb9ada56d5be82b6689a073b70e0ad7aa6e56b50150102a2a15a954a0ad3a73656955322b4685403176140133a9ce5674d66ab36db015993596acbb1801145b122b266b21591358eac7a2641cbd44e2b16a9a15896cf8ac3a9365614d60ab06d6e1581
  | 44 => 0x54b8b3fb70859f547e2cf6a8c9679408c06a9b3a59d54ce2ce6d7e1671366eb379b3659b53bc2cd66cd166970e0b33b04804455142cc6aa016616e18b2fa1c811e55702cb69dc965971b8b2b9b2a59558fc0ee2aae1651364eb27b6b859355222c96de616494ed8b239b2259155642c8683482797080b1f9b1e58f5b2a2c766c7163941cc102b5e858d4d8cac66e52163144ec3b2a97e58b50e208dedc216295588b139b1258953b02c46dfe162152f0b0fb2401d7cd86ac366c316198a80b0b9b0a5854d84ac26d921611360eb07a8d0583585a04e66c116093606b03a7565815884064aaaa9601
  | 45 => 0x40a8065b8485bf5ba82df66df16f936f6b7ba28c1e9d02e01d6a7496f16e58b779b765bb4dbaadd716016e972c0b739b725b9585a05166dc16e15248b6fa79e5b74db6adb66db16d94f38b6bb7c85b54db4ada6c91079b36ceb67aa805b35b082d96ab096c9406003bb7385b14db0ad86874048d450c3ca9b5e5af503701fad9e16b95228b5b9b5a5ad5b782d66abe16b136aeb57b0a80a154da2d566d516a94f18b53b9605a95c382d469e296a1369eb4fa9ae5a751410f12e1016993696b4bb7305a54da4ad26abe169181e0241aabe5a3556a2d168a0078355f0b43a9005a15b802d06a689681
  | 46 => 0x6c80bbfaa0e5df4ddeaef69f497793776bbba9605dd59340fa2ac017715410bb7a7ce5db5c382ed6ab217694f98bb3ab605d94dd8aec706c07cb5680baf9bae5d753e42eb6ad4975943b8255b7085d554fe2ea6ad49751618014ba9505d355ac2e969f0974956a8ba3b9485d15b182e866e817415518b9fa2941efd57c2e76e3017396d38b9baab05cd4dccae669ee97315288b97aae05cb51490f72807804d3726b93b1381284dc8ae46ac897214f68b8fab405c75848038e81200db5600b8baae65c55b7a2e26a4e1711370eb87b6905c355682e166e1170964103d6ab365c155942e06dc21701
  | 47 => 0x37febffb7905ff55222ff682401436cc0bfb9bfa5fd4dfcafe683882a955b8bf7a00c008dba82fd66fd17e956f8bf3a7f65f954c62fc66fc17e164803faab905f755be2fb716817d95660beb9bea5f55bba2fa6e5217d171e0be7a2a41fbcdf2af966f917c94fd8be3a9805f15c922f869fa97c137bebdfab8e5ef5002001e6f717b955d8bdbb0600594decaf66a5e17b16f18bd7b9d85eb55c42f568a807e37020bd39bd25e953f02f46ad097a1379ebcfc5a05e74de6af36a86979964b03ee9bca5e55c602f269f6979156c8bc79bc65e3587806ba87804b55638bc3a0de0a7556a2f06aaa9781
  | 48 => 0x387ec3f9c3e61f541430f6e1618793876c3ba82661d558c30e670e18716450412a0d80785cda30d6a0898693866c33a9c0619541030c6409c04f56e0c2fb03c039dc9830b6ae698596f78c2b9c2a615559a30a6c5204dd42f41bc9c266135159103270918497180c23b7986114e10b086a9898415028c1fb90060f4e0eb076c9c08133836c1b9c1a60d62b83066abe98315770c17a80e60b55c23056a6a182941c8157aa5660955d63046dea182163602699c0e60758500462ae6981954a0c0bb220201ce04b026aee18115008c07abae60354ce3016db618093806c03b9d860151551002a661801
  | 49 => 0x409c0769c7e63f54fe31f6a1498f97338c7b9c7a63d542831e6a7e18f156f8c77a2c4213ce3ab1d6aaa98e9608007f9c7263955ee31c6de018e138dec6fb948637592c109271b18d938d6c6bb7986355cb031a671a18d16fc0c67aa9e63355a03196c2e02c138c6c63aba06315420318671818c170e0c5fa83e62f55b2317671718b9651041eb1b813c4e2cb166c3f03875810c579c5662b5b483156b0098a938a6c53a2bc20ddce03146e4018a16ed8c4f9c4e6274e26b136a0c989953a8c4bb9d862550740576ae69891388ec47b68862355fa3116ac898898c60c439c4262150fa09ceca0082b
  | 50 => 0x58d8cbfb07006cd5c832f672f19797040cbba036021551632e6df2197157e0cb7ac1e65b507805a6a8a196955c0cb3b7a8659563032c6b1819616d80cafac4e6574e56b2b6c9908735758cabaa20655543832a672a19517518ca7b7e065358d80a1e7291949459c4369ca265156123286dae19415810c9fb9d864f54343276adc99395428c9ba0ee0b34e4cb26672619316e58c97aa1064b55e83256df819295870c93ac3064960f010c2ab099215878c8fa85e6474e46b236880050550b8c8b9c8a64550c3072aca5085b5408c87a104091d42c3216ea019095848c83c5a064155e83206b061901
  | 51 => 0x402801b9cfe67f51711152b2a19f941600c3b6e867d5d1033e6b1e19f15148cf79cf667b552e33d6ca508a35878cf3ab166795017011a81a01095908cefa89e6774e76b3b6afa19d96030034ac2067555dc33a6a2699d139cece7aa506735c1a3396e9419c939c6ce3a2dc225d5263386b0a99c14018013abae66f55823376db619b958b8cdb9cda66d5950112273619b14418291b75066b4e6ab35673519a96f78cd3b9606694e68b346400400355f0ccfac7e6676318333673319993996ccbb8286654e64b3271e0199145ac442ac4e66355e23316a2099895468cc3ac666615ba233067301981
  | 52 => 0x8d80d3f9d3e69f4e9eb4f683e82f144382a5ac3069d5c3834e6ad49a7159c8d37c64069b4e9ab4d674d1a6945dc466acb06995c8034c6a329a615998d2fac606975c0834b6e761a5957e8d2bb27c231d64634a674a1a516e00d279d2669356663496a309a4940b406ca218150502901f2eb21a413a3ed1fa8be68f5ce0347686603bf5178d1b9d1a68d56303466c9408bb3a2ed179d1668b63483456b2a1a297320d13b8406894e88b4467441a2145cc45ab8e868756543436e081a193a16d0babd668558b00a6e7421a115650d07b0d80b956583416e761a095158d039d026814e80b406dda1a01
  | 53 => 0x3afed7fb1140f6cebeb5f6ab21af9657047ead266bd4ebcb5e6c2d02737260d77ad206bb547c35d640a40535a40d73b04003fceb8b5c6ae09ae151e8d6fa08404ad00a006ee221ad93ad6d6b9d6a6b5594411e2aae1ad13aced67a8ee6b3480480267591ac96e40d63ba506b15da035868be08eb59f0d5fa04802e547435767571ab956e0d5bb8886ad555635667561ab161b817b9d566ab4eaab55704805553aa6d53ac966a954703546b201aa17420d4fa2f4237d0cf079ab049a9951b8d4baaa06a54ea4b526a369a915878d47ab5e6a3592c11b27511a893a86d43b8706a156043506e7e1a81
  | 54 => 0x3b7edbfad3e6df631836f6b2a1b795ad0dbbb2bc249cedcb6e688c057d5248db7bae06db4edab6d6a489b6974a0db39db26d959681242b529b6162d01f4b7486d756a636b676b1b595238dab9daa6d5557636a6c3603093b4eda7ad206d35c403696e761b493b46da3b8586d155d636867681b4160f00e8acde6cf4eceb676e261b393b36d9bb9486cd5c1a36667661b313b2ed97a304243dcf83656b301b296f78d939d926c94ec8b646dce1b215a68d8fac4e6c750800606ae69b197440d8ba9066c55682362683c02155208d87a22815a5d6a36168c009037680d839d826c15b983606b409b01
  | 55 => 0x52a8dffab306ff5de837f71c21bf93bf6dfbad206fd58680636b549bf13beedf7a94e6fb55fa37d6aca1be95298df3ad806f950910512cb4094b5648defabee6f754a437b677b1bd93bd6debb048047568837a677a1bd165404a2ac9e6f3558e3796a509bc95998de39de26f15c623786c5403f73bbeddfa1060c556ae3776b5e9bb98d20ddbad706ed55ee3766e281bb15a28dd7ba206eb51891272b601ba93ba6dd3b7e06e9511a0b0eb229ba15268dcf9dce6e756ae3736c9c093357a0dcbad266e55c3837267721b917480dc7a92e6e356403716ebe1b89403802bab006e14ee0b706a4a9b81
  | 56 => 0x56c8e3fc78071f56ca38f6b721c797038e3bbac871d4f1cb8e68ca097b5b58e37ad6e71b58c00b5eb0a9c6959c8e33a976719507e045ead61c614218193add07175da038b6e441c5956a8e2b9e2a71554b838a6b369c513c4ee27c21025bcf12b896b421c4971b8e239e2271155a63886a5a9c415830e1f9e1e70f596812d280800555b30e1bb8f870d4f0cb866b049c318d80e179e1670b4f0ab856816010b3c26e13ba287095003002ab529c215ad0e0fa95e707559e38367831c1965c04aebaf87054f04b826dde1c115978e07ad9e70354ac38167811c0963c02cda31c255d6d63806b6a9c01
  | 57 => 0x5ab8e7fae1073f54d439f679f1cf95728e7bb84073d4f3cb9e6b7c9cf1466c4d2ab9073b569039d6a689ce94384210ad50739638039c679c1ce15b48e6fa334267d70c39b6e761cd97238e6ba12c0a7d70239a6a669cd140e8093ae10733582402227991cc95c08e63b7a873156f63986b601cc17158e5fac4e72f55be3976cbd09933cb6e5b9e5a72d5c923966ea01cb15890e57a98e72b56f43956f021ca965104c69e527294f28b946e0a1ca15ae0e4fa24816e54c439367931c995a58e4ba10e0cb64383926b7c9c915308e479e467234f22b916de61c895bd8e43a1bc104d19513027901c81
  | 58 => 0x468c4ea9ebe75f4f5ebaf6df61d795bd8ebb9eba75d5c323ae67ae1d717540eb7a01e01756e83ad67ad1d697200eb3b1f81784f58bac6e521d615cb0eaf9eae757594c1392b549d5977a0eaba9c67554f54baa6ebe1d5172c0ea7ad807534f52ba96c1801655768ea3ae467515c6a3a867a81d413d3ee9fb7c874f56423a767a71d39422819f9e9a74d59080baee561d315c20e97bb4074b5c923a56aea1d295b60e93a33c26dcf48ba467a41d218d20e8fae007474f46ba36e3a1d195a68e8baba0745519d1362b1c9d115c38e87b94874355ce3a167a11d095358e83bc6074156363a06c0a00a5
  | 59 => 0x59b0effa35427fd1320bfe7bf1df953f8efb9efa77d5e403be71b01df15d40ef7ae8e77b598c13f2f2a1de957e8ef3a9f677956663bc67bc1de153e8eefbac87774f76bbb684683513dd6eebacc67755bf83ba6b801dd15b78ee7a9ee773572a3b9681e013160780739ee277157083b86a7a9dc157c8edfae2e76f5cc23b76b2e9db93db6edbb030030cf6cbb66b5e9db17280ed7ae7e76b58b4087aa789da93da6ed39ed2769508c0696ed01da13d9eecfb06c063de183b367b31d9963202f59eca76557383b26807005777b8ec7bb0076354ec3b167b11d893d86ec3b8e876155e63b06ee21d81
  | 60 => 0x5d88f3fba6879f50080066baa1e795ba8f3bb9a079d56163ce67ce1e71627022c9f3679b57023cd6cac0a235d88f33aea679955103cc6eee1e6144d8309aa1e797572c3cb6b901e5946bc50eac20795567e3ca6e521e513e4ef279f2679363983c967c91e495ce0f23b0f00d757623c86b061e417340f1f9f1e78f57623c76a849e399200f1bbca878d51ad1422bae9e313e2ef17b1981824f8abc56b3a9e297338f139f1278956063c468d60a0b5b58f0fade07875c4a3c36ed61e193e16f0bb9607854f84bc26ba69e11609008ea1d4112cf82bc16e441e093e06f03bb607815c983c067c01e01
  | 61 => 0x60b00ac9f7e7bf5dfa3df68dc0a533ef6f7ba27818c5cda3de640b00593eeef77c7e07bb562e3dd6bc01ee942481b7ae067b94fb8bdc71e01ee15a70f6f9f6e7b755243db6bc21ed958a8f6ba36c291d71a3da681080a17298f67bb887b34fb2bd96e761ec93ec6f639f627b1580c00d27d81ec15ce0f5fb9d87af4faebd76c3c02cb5478f5bad267ad57623d6681801235888f579f567ab551c3d56bba9ea97878f53b8287a95e723d467d41ea1663051aae607a7561e3d36e2e1e995db0f4b9f4a7a555183d2689c061d3e8ef47b30c28bd68a3d167d11e897040f43ae107a157743d06e641e81
  | 62 => 0x5c98fbfaa7e7df4fdebef6b5e9f79659053e9fba7dd57b03ee6a9e9f715cf8fb7ac907db5c7a3ed6f481f693f66fb3b33c29dd6463ec6bc61f6154e8fafbca87d7577a3eb6c6a06455ea0fabae707d5500500427ea1f517560fa7aa6e7d34fd2be967e91f497380fa3ac807d1579e3e86cbd0a6b5d88f9fae2e7cf63c03e767e71f395e78f9baa667cd50f308eab1e1f3146ec532aede7cb579e3e56a989f29646031dbc607c955303e46b961f215e00f8fb0e80dd4fc6be36bac9f1971b8f8baf307c55de83e26e581f113f0ef879f867c351b914b2ea61f094228131aa567c157483e067e01f01
  | _ => 0

noncomputable def factorTableCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, i, b =>
    let ps := (smallFactors 13 (2*i+1)).toFinset
    decide ((∏ p ∈ ps, p) = b%8192 ∧ (∏ p ∈ ps,(p-1)) = (b/8192)%8192 ∧
      ps.card = (b/67108864)%8) && factorTableCheck t (i+1) (b/536870912)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem factorTableValid (j : ℕ) (h : j < 63) :
    factorTableCheck 64 (64*j) (factorTable j) = true := by
  interval_cases j <;> decide +kernel

noncomputable def cachedCode (x : ℕ) (cuts : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, b =>
    let d := (b%8192)^2
    let a := (b/8192)%8192
    let w := (b/67108864)%8
    indicators ((2*x*a^2-4^w*d+(2*d-1))/(2*d)) cuts + cachedCode x cuts t (b/536870912)

theorem cachedCode_correct (x : ℕ) (cuts : List ℕ) (k t b i : ℕ)
    (ht : t ≤ k) (check : factorTableCheck k i b=true) : cellCode x cuts t i=cachedCode x cuts t b := by
  induction t generalizing k b i with
  | zero => rfl
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨now,tail⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨botEq,topEq,widthEq⟩ := of_decide_eq_true now
      simp only [cellCode,cachedCode,fixedKey,botEq,topEq,widthEq,ih k _ _ (by omega) tail]

noncomputable def cacheFacts (x : ℕ) (cuts : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, c::cs => (cachedCode x cuts 64 (factorTable j) == c) && cacheFacts x cuts (j+1) cs

theorem cacheJoin {x : ℕ} {cuts l r : List ℕ} {i : ℕ} (h : cacheFacts x cuts i l=true)
    (k : cacheFacts x cuts (i+l.length) r=true) : cacheFacts x cuts i (l++r)=true := by
  induction l generalizing i with
  | nil => simpa using k
  | cons a l ih =>
    obtain ⟨b,bs⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨b,ih bs ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using k

theorem cacheSplit (a : ℕ) {x i : ℕ} {cuts cs : List ℕ}
    (h : cacheFacts x cuts i (cs.take a)=true)
    (rest : cacheFacts x cuts (i+(cs.take a).length) (cs.drop a)=true) :
    cacheFacts x cuts i cs=true := by
  simpa only [List.take_append_drop] using cacheJoin h rest

theorem sumCached (x : ℕ) (cuts cs : List ℕ) (r rest : ℕ)
    (hs : cs.length < 63) (hr : r ≤ 64)
    (eval : cacheFacts x cuts 0 cs=true)
    (last : cachedCode x cuts r (factorTable cs.length)=rest) :
    cellCode x cuts (cs.length*64+r) 0 = cs.sum+rest := by
  apply sumChunks
  · have chk (k i : ℕ) (v : List ℕ) (eq : i=64*k) (cap : k+v.length ≤ 63)
        (test : cacheFacts x cuts k v=true) : chunkFacts x cuts 64 v i := by
      induction v generalizing k i with
      | nil => trivial
      | cons a v ih =>
        obtain ⟨a1,tail⟩ := Bool.and_eq_true_iff.mp test
        have c : k < 63 := by simp only [List.length_cons] at cap; omega
        have fact := factorTableValid k c
        rw [← eq] at fact
        exact ⟨(cachedCode_correct x cuts 64 64 _ i le_rfl fact).trans (beq_iff_eq.mp a1),
          ih (k+1) (i+64) (by omega) (by simp only [List.length_cons] at cap; omega) tail⟩
    exact chk 0 0 cs rfl (by omega) eval
  · have chk : factorTableCheck 64 (cs.length*64) (factorTable cs.length) = true := by
      simpa only [Nat.mul_comm] using (factorTableValid cs.length hs)
    exact (cachedCode_correct x cuts 64 r (factorTable cs.length) (cs.length*64) hr chk).trans last

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells357 : ∀ n, 357 ≤ n → n ≤ 401 → cycleClaim n := by
  let ec : List ℕ := [5,13,42,67,77,96,111,128,143]
  let ac : List ℕ := [201,205,209,213,214,215,224,241,265]
  apply checkedCells 357 401 143 ec ac 0x79037817c09a042014803000a000 0x7203301740b805902b814809e04d (by decide) (by decide)
  · apply sumCached 178 ec [0x2301080780340120080004002000,0x28013807c0300170058010006000,0x28011007402e0150060014002000] 9 0x600280140080040010008000000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 357 ac [0x23010807403801c00e007003601a,0x27011007803c01e00f006c032018,0x2300f007403a01b00c805c02e017] 9 0x5002801400a0040020010008004 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells1663 : ∀ n, 1663 ≤ n → n ≤ 1870 → cycleClaim n := by
  let ec : List ℕ := [15,169,340,397,513,619,667]
  let ac : List ℕ := [934,947,1001,1047,1177,1244]
  apply checkedCells 1663 1870 667 ec ac 0x88040218c0aa02a401c000 0x4021d60d205c02ca162 (by decide) (by decide)
  · apply sumCached 831 ec [0x8c04601d00b003c002000,0xa004a01e00c002c002000,0xa004601d00a802c002000,0xa404601d00b8030002000,0x9c04801b00b802c002000,0x9404401800b802c002000,0x9404401a00b8030002000,0x9404601a00c002c002000,0x9804601a00c0030000000,0x9404401a00c0028002000,0x9004801a00b8030002000,0x8804401c00c0030002000,0x8c04601a00c0030002000,0x8c04601c00c002c002000] 39 0x5c02e0100070018002000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 1 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 1663 ac [0x4602100e806c032018,0x4a02300f006c030018,0x4602200e805c02e017,0x4602000f0064030017,0x480210100064030018,0x4401d00e806002e017,0x4402000f8064030018,0x4602000f8068032019,0x4601f00e8060030018,0x4401e00d0060030018,0x4802000d0064032019,0x4402100e0068034019,0x4601f00d006803401a,0x4602000e006803401a] 39 0x2e015008003c01c00e (by decide) (by decide)
    · dsimp only [ac]
      iterate 1 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells402 : ∀ n, 402 ≤ n → n ≤ 452 → cycleClaim n := by
  let ec : List ℕ := [10,26,65,79,98,117,134,151,161]
  let ac : List ℕ := [227,232,238,242,243,253,273,300]
  apply checkedCells 402 452 161 ec ac 0x8a04281d40c404f01c8068014000 0x4001c40d006503101740b0056 (by decide) (by decide)
  · apply sumCached 201 ec [0x2301180840380160088018002000,0x28014008c03c0180098020008000,0x2801300840360150068018008000] 34 0x1700a004001a00c0040018002000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 402 ac [0x11808403a01c00e007003601a,0x14008803c01e00f0074032018,0x11807803a01d00d805c02e017] 34 0x9004002000e006803401a00d (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells453 : ∀ n, 453 ≤ n → n ≤ 509 → cycleClaim n := by
  let ec : List ℕ := [15,38,80,91,111,132,152,172,182]
  let ac : List ℕ := [257,267,274,287,313,337]
  apply checkedCells 453 509 182 ec ac 0x9d04c02100da05a026009801e000 0x11e08403b81bc0cc062 (by decide) (by decide)
  · apply sumCached 226 ec [0x2301180840380160088028002000,0x28014008c03c01800a8020008000,0x28014008803401500a802400a000] 63 0x2a0128078032017008802c00a000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 453 ac [0x4602100f007003601a,0x4e02300f0078036018,0x4602200e807002e017] 63 0x4401e00f0064032019 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells510 : ∀ n, 510 ≤ n → n ≤ 573 → cycleClaim n := by
  let ec : List ℕ := [21,64,101,126,151,174,198,204]
  let ac : List ℕ := [290,301,310,323,352,380]
  apply checkedCells 510 573 204 ec ac 0x5982b412e07c03280f8026000 0x14209304301f00e206d (by decide) (by decide)
  · apply sumCached 255 ec [0x11808c04201c00b0044002000,0x1400a004601e00c0034008000,0x1400a004401d00a803400a000,0x1580a004201900b803800c000] 31 0xa804802000c0058014006000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 510 ac [0x4602100e807003601a,0x4e02300f0078036018,0x4602100e807402e017,0x4601e00f0064032019] 31 0x22010008003001600b (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells574 : ∀ n, 574 ≤ n → n ≤ 645 → cycleClaim n := by
  let ec : List ℕ := [27,73,115,143,171,197,226,230]
  let ac : List ℕ := [328,341,351,365,400,428]
  apply checkedCells 574 645 230 ec ac 0x64031415408b039011c030000 0x16a0a704b823410407b (by decide) (by decide)
  · apply sumCached 287 ec [0x11808c04201c00b0044002000,0x1400a004601e00c0038008000,0x1400a004401d00a803400a000,0x1580a404401900b803c00c000,0x1480a004201a00b802c00e000] 3 0x80040020010008004002000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 574 ac [0x4602100e807003801a,0x4e02300f0078036018,0x4602200e807402e017,0x4601f00f006c032019,0x480210100068034018] 3 0x20010008004002001 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells646 : ∀ n, 646 ≤ n → n ≤ 726 → cycleClaim n := by
  let ec : List ℕ := [35,83,131,162,194,224,258]
  let ac : List ℕ := [363,370,384,396,411,451,483]
  apply checkedCells 646 726 258 ec ac 0x38018009d0408148038000 0x32c1740aa04e8240114088 (by decide) (by decide)
  · apply sumCached 323 ec [0x8c04201c00b0044002000,0xa004601e00c0040008000,0xa004401d00a803400a000,0xa804601b00b803c00c000,0xa404601a00b803400e000] 43 0x68028011008002000a000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 646 ac [0x8c04201d00e006c034019,0x9c04601e00f006c030018,0x8c04401d00e805c02e017,0x8c03e01e00d8064032018,0x9004202000d0064030018] 43 0x5c0280140088044020010 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells727 : ∀ n, 727 ≤ n → n ≤ 817 → cycleClaim n := by
  let ec : List ℕ := [43,110,150,197,236,280,289]
  let ac : List ℕ := [409,417,433,448,463,510,544]
  apply checkedCells 727 817 289 ec ac 0x3e41d60c504b0198056000 0x38c1a00bf0590284134098 (by decide) (by decide)
  · apply sumCached 363 ec [0x8c04602100c0044008000,0xa005001f00c005400c000,0xa004c01d00b803800c000,0xa404c01e00b803c010000,0xa404a02100c003c00e000,0x9404401d00b803c014000] 25 0x3c01a00c0048014004000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 727 ac [0x8c04201d00e806c034019,0x9c04601e00f006c030018,0x8c04401d00e805c02e017,0x8c04001e00e8064032018,0x9004202000d8064030018,0x8803a01d00c006002e017] 25 0x3401800c0050028012009 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells818 : ∀ n, 818 ≤ n → n ≤ 920 → cycleClaim n := by
  let ec : List ℕ := [53,125,171,226,278,324]
  let ac : List ℕ := [461,470,488,505,521,575,612]
  apply checkedCells 818 920 324 ec ac 0x2280e205581e8064000 0x3f81d20d706302d015a0ab (by decide) (by decide)
  · apply sumCached 409 ec [0x4602100c8044008000,0x5002200c005400c000,0x5001e00b805400c000,0x5201e00c003c00e000,0x4e02100c003c00e000,0x4a01d00b803c014000,0x4a02000c003800e000] 12 0xe0050020010006000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 818 ac [0x8c04201d00e806c034019,0x9c04601e00f006c030018,0x8c04401d00e805c02e017,0x8c04001e00e8064032018,0x9004202000d8064030018,0x8803a01d00c006002e017,0x8804001f00d0064030018] 12 0x1800a0050020010008004 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells921 : ∀ n, 921 ≤ n → n ≤ 1036 → cycleClaim n := by
  let ec : List ℕ := [64,142,193,252,301,361,366]
  let ac : List ℕ := [521,541,568,587,650,688]
  apply checkedCells 921 1036 366 ec ac 0x4d825a0fc0600224074000 0x23a10907a036c18c0c2 (by decide) (by decide)
  · apply sumCached 460 ec [0x8c04602100c0044008000,0xa005001f00c005400c000,0xa005001d00b805000c000,0xa404e01e00b803c00e000,0xa004c02100c003c00e000,0x9404a01d00b803c014000,0x9404402000c003800e000,0x9404602000c8048014000] 6 0xc0060030010008002000 (by decide) (by decide)
    · dsimp only [ec]
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 921 ac [0x4602100e8070036019,0x4c02300f0078030018,0x4602200e807402e017,0x4602200f006c032018,0x480210100068032018,0x4401d00e806002e017,0x4402000f8068030018,0x4602000f8068032019] 6 0x6003001800c004002 (by decide) (by decide)
    · dsimp only [ac]
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells1871 : ∀ n, 1871 ≤ n → n ≤ 2104 → cycleClaim n := by
  let ec : List ℕ := [33,219,395,501,596,745,751]
  let ac : List ℕ := [1052,1066,1131,1181,1335,1400]
  apply checkedCells 1871 2104 751 ec ac 0x97c4a81f40c58360040000 0x4822140f00684326190 (by decide) (by decide)
  · apply sumCached 935 ec [0x8c04601d00b8044002000,0xa005001e00c0040006000,0xa005001d00b0034006000,0xa404e01e00b803c006000,0x9c04c02000c0034004000,0x9404a01d00b8030004000,0x9404801f00b8030004000,0x9404601f00c8030004000,0x9804601e00c0034002000,0x9004401e00c0030004000,0x9004802000c8030006000,0x8804401f00c8038004000,0x8c04601e00c803c002000,0x8c04602000d002c006000,0x9004801e00b8030002000,0x8c04601e00c802c002000] 28 0x4002000e0058018000000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 1 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 1871 ac [0x4602100e8070032018,0x4a02300f006c030018,0x4602200e805c02e017,0x4602300f0064030017,0x480230100068030018,0x4401d00e806002e017,0x4402000f8068030018,0x4602000f8068032019,0x4601f00f0060030018,0x4401e00f0060030018,0x480200100064032019,0x4402100e8068034019,0x4601f00d006803401a,0x4602000e006803401a,0x4802000c806002e017,0x4602000d0064032019] 28 0x2000e006803001800c (by decide) (by decide)
    · dsimp only [ac]
      iterate 1 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells2105 : ∀ n, 2105 ≤ n → n ≤ 2368 → cycleClaim n := by
  let ec : List ℕ := [53,258,449,565,671,840,846]
  let ac : List ℕ := [1185,1197,1270,1331,1508,1576]
  apply checkedCells 2105 2368 846 ec ac 0xaa053c2340df0408068000 0x51425810d874c38e1c3 (by decide) (by decide)
  · apply sumCached 1052 ec [0x8c04601d00b8044002000,0xa005001e00c0054008000,0xa005001d00b0034006000,0xa404e01e00b803c006000,0x9c04c02000c003c008000,0x9404a01d00b803c00a000,0x9404a01f00b8030008000,0x9404601f00c8030006000,0x9804601e00c0034002000,0x9004401e00c0030004000,0x9004802000c8030006000,0x8804401f00c8038004000,0x8c04601e00c803c004000,0x8c04602000d002c008000,0x9004801e00b8038004000,0x8c04601e00c8030004000,0x8c04601f00c003c008000,0x9004801f00c8034004000] 32 0x48024010006801c002000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 2 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 2105 ac [0x4602100e806c032018,0x4a02300f006c030018,0x4602200e805c02e017,0x4602300f0064030017,0x480240100064030018,0x4401e00e806002e017,0x4402000f8064030018,0x4602000f8068032019,0x4601f00f0060030018,0x4401e00f0060030018,0x480200100064032019,0x4402100f8068034019,0x4601f00e806803401a,0x4602000e006803401a,0x4802000c806002e017,0x4602000d0064032019,0x4602000d8068034019,0x4802000d8068032019] 32 0x24010006803401a00d (by decide) (by decide)
    · dsimp only [ac]
      iterate 2 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells2369 : ∀ n, 2369 ≤ n → n ≤ 2665 → cycleClaim n := by
  let ec : List ℕ := [76,299,509,659,825,953]
  let ac : List ℕ := [1335,1350,1430,1499,1700,1776]
  apply checkedCells 2369 2665 953 ec ac 0x5f42920fe84ac098000 0x5b82a412d883c4001fc (by decide) (by decide)
  · apply sumCached 1184 ec [0x4602100c0044002000,0x5002200c0054008000,0x5002000b8050008000,0x5201e00b803c006000,0x4e02100c003c008000,0x4a01d00b803c00a000,0x4a02000c003800a000,0x4a02000c8044008000,0x4c01f00c0034006000,0x4801e00c0030008000,0x4802000c8030008000,0x4402100c8038008000,0x4601e00d003c00a000,0x4602000d002c00a000,0x4801f00b8038006000,0x4602000c8030004000,0x4602000c803c008000,0x4801f00c8034004000,0x4802000c8038006000,0x4602000c802c008000] 53 0x3a01900a8024006000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 2 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 2369 ac [0x4602100e806c032018,0x4a02300f006c030018,0x4602200e805c02e017,0x4602300f0064030017,0x480240100064030018,0x4402000e806002e017,0x4402000f8064030018,0x4602000f8068032019,0x4601f00f0060030018,0x4401e00f0060030018,0x480200100064032019,0x4402100f8068034019,0x4601f00e806803401a,0x4602000e006803401a,0x4802000c806002e017,0x4602000d0064032019,0x4602000d8068034019,0x4802000d8068032019,0x4802000e0068032019,0x4602000d0064032019] 53 0x3a01a00b8058028014 (by decide) (by decide)
    · dsimp only [ac]
      iterate 2 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells2666 : ∀ n, 2666 ≤ n → n ≤ 2999 → cycleClaim n := by
  let ec : List ℕ := [102,358,577,747,938,1071]
  let ac : List ℕ := [1500,1503,1523,1610,1689,1919,1997]
  apply checkedCells 2666 2999 1071 ec ac 0x6a02eb11f85800c8000 0xcdc5f62aa129890447a23c (by decide) (by decide)
  · apply sumCached 1333 ec [0x4602100c0044002000,0x5002300c0054008000,0x5002200b805400a000,0x5001e00b8054006000,0x4c02100c003c008000,0x4a01d00b803c00a000,0x4a02000c003800a000,0x4a02000c8044008000,0x4601f00c0038008000,0x4401e00c003c008000,0x4802000c8038008000,0x4402100c803c008000,0x4601f00d003c00a000,0x4602000d002c00a000,0x4802000b8038008000,0x4602000c8030006000,0x4602000c803c00c000,0x4802000d0034008000,0x4802000c8038008000,0x4602000c802c00e000,0x4601f00c803400a000,0x4802000c803c008000,0x4802000c8038008000] 28 0x1e00d0058018004000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 2 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 2666 ac [0x8c04201d00d8064030018,0x9404601e00d8060030018,0x8c04401d00b805c02e017,0x8c04601e00c806002e017,0x9004802000c8060030018,0x8804401d00c005c02e017,0x8804201f00c8060030018,0x8c04001f00d0064032019,0x8c03e01e00c0060030018,0x8803c01e00c0060030018,0x9004002000c8064032019,0x8804201f00d0068032019,0x8c03e01e00d006803401a,0x8c04002000d006803401a,0x9004001b00c005c02e017,0x8c04001a00c8064032019,0x8c04001b00d0068032019,0x9004001b00d0064032019,0x9004001c00d0064032019,0x8c04001a00c8064032019,0x8c03e01c00d0060030018,0x8c04001c00d0064032019,0x8c04201c00d8064032018] 28 0x3c01c00b005802c01600b (by decide) (by decide)
    · dsimp only [ac]
      iterate 2 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells3000 : ∀ n, 3000 ≤ n → n ≤ 3375 → cycleClaim n := by
  let ec : List ℕ := [131,418,653,847,1064,1206]
  let ac : List ℕ := [1692,1705,1754,1876,2103,2248]
  apply checkedCells 3000 3375 1206 ec ac 0x77434f14686880ee000 0x7403411628a5c514284 (by decide) (by decide)
  · apply sumCached 1500 ec [0x4602100c8044002000,0x5002300c0054008000,0x5002200b805400a000,0x5002200c005c00a000,0x4c02100c005c008000,0x4a01d00b804c00a000,0x4a02000c003800a000,0x4a02000c8044008000,0x4601f00c0038008000,0x4401e00c003c00a000,0x4802000c8038008000,0x4402100d004400a000,0x4601f00d004800a000,0x4602000d003c00a000,0x4802000b803c008000,0x4602000c8038006000,0x4602000d004400c000,0x4802000d0034008000,0x4802000c8038008000,0x4602000c802c00e000,0x4601f00c803400a000,0x4802000c803c00a000,0x4802100c8038008000,0x4602000c803400a000,0x4601e00c803000a000,0x4c02200c803800a000] 24 0x1a00c0050014002000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 3 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 3000 ac [0x4602100e806c032018,0x4a02200f0060030018,0x4602000e805c02e017,0x4601e00f0064030017,0x4802100e0064030018,0x4401d00c005c02e017,0x4402000d0060030018,0x4602000d0064032019,0x4601f00d0060030018,0x4401e00d0060030018,0x4802000d0064032019,0x4402100e0068034019,0x4601e00d006803401a,0x4602000e006803401a,0x4801f00c806002e017,0x4602000d0064032019,0x4602000d8068034019,0x4801f00d8068032019,0x4802000e0068032019,0x4602000d0064032019,0x4601e00d8068030018,0x4602000d8064032019,0x4602000d806c032018,0x4601f00d0064032019,0x4601e00c8064032018,0x4a02100c8064030018] 24 0x1a00c005802c01400a (by decide) (by decide)
    · dsimp only [ac]
      iterate 3 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells3376 : ∀ n, 3376 ≤ n → n ≤ 3798 → cycleClaim n := by
  let ec : List ℕ := [163,498,737,961,1209,1357]
  let ac : List ℕ := [1901,1905,1923,2006,2135,2426,2531]
  apply checkedCells 3376 3798 1357 ec ac 0x8603c1170078c146000 0x104c78233f1760b6c5aa2d4 (by decide) (by decide)
  · apply sumCached 1688 ec [0x4602100c8044008000,0x5002300c005400c000,0x5002200b805400c000,0x5002300c005c00e000,0x4c02400c005c00a000,0x4a02000b805800e000,0x4a02000c005400e000,0x4a02000c804400c000,0x4601f00c003800a000,0x4401e00c003c00c000,0x4802000c803800a000,0x4402100d004400a000,0x4601f00d004800a000,0x4602000d003c00a000,0x4802000b803c00c000,0x4602000c803800a000,0x4602000d004c00c000,0x4802000d0038008000,0x4802000c804000a000,0x4602000c803c00e000,0x4601f00c803400c000,0x4802000c803c00c000,0x4802100d0038008000,0x4602000c803400c000,0x4601e00c803000a000,0x4c02200c803800a000,0x4602000c803800a000,0x4802000d003800a000,0x4602100d003400c000] 43 0x320160078028006000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 3 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 3376 ac [0x8c04201d00d8064030018,0x9404601e00c0060030018,0x8c04401d00b805c02e017,0x8c04601e00c806002e017,0x9004802000c8060030018,0x8804001d00b805c02e017,0x8804001f00c0060030018,0x8c04001f00c8064032019,0x8c03e01e00c0060030018,0x8803c01d00c0060030018,0x9004001a00c8064032019,0x8804201c00d0068032019,0x8c03e01a00d006803401a,0x8c04001c00d006803401a,0x9004001900c005c02e017,0x8c04001a00c8064032019,0x8c04001b00d0068032018,0x9004001b00d0064032019,0x9004001c00d0064032019,0x8c04001a00c8064032019,0x8c03e01c00d0060030018,0x8c04001c00d0064032019,0x8c04201c00d8064030018,0x8c04001a00d0064032019,0x8c03c01a00c8064030018,0x9404401a00c8060030018,0x8c04001c00d0064032019,0x8c04001b00d006803401a,0x8c04201c00d0064032019] 43 0x5c02c013008003c01e00f (by decide) (by decide)
    · dsimp only [ac]
      iterate 3 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells3799 : ∀ n, 3799 ≤ n → n ≤ 4273 → cycleClaim n := by
  let ec : List ℕ := [199,577,831,1082,1362,1529]
  let ac : List ℕ := [2143,2168,2269,2409,2748,2848]
  apply checkedCells 3799 4273 1529 ec ac 0x96843a19f089818e000 0x92c4421da0d3c670331 (by decide) (by decide)
  · apply sumCached 1899 ec [0x4602100c8044008000,0x5002300c005400c000,0x5002200b805400c000,0x5002300c005c00e000,0x4c02400c005c00a000,0x4a02200b805800e000,0x4a02000c005800e000,0x4a02000c805c00c000,0x4601f00c003800c000,0x4401e00c003c00e000,0x4802000c803800e000,0x4402100d004400e000,0x4601f00d004800c000,0x4602000d003c00c000,0x4802000b803c00e000,0x4602000c803800c000,0x4602000d0048010000,0x4802000d003800c000,0x4802000c804000a000,0x4602000c803c00e000,0x4601f00c803800c000,0x4802000c804400c000,0x4802100d0040008000,0x4602000c803c00c000,0x4601e00c803000a000,0x4c02200c803800a000,0x4602000c803800c000,0x4802000d003800a000,0x4602100d003400c000,0x4802000c003c00a000,0x4802100c802400e000,0x4802000d804c00a000,0x4802000b003800a000] 25 0x1a00c005801c004000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 4 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 3799 ac [0x4602100e806c032018,0x4a02300f0064030018,0x4602200e805c02e017,0x4602300f0064030017,0x480240100064030018,0x4402200e806002e017,0x4402200f8060030018,0x4602300f8064032019,0x4602200f0060030018,0x4401e00f0060030018,0x480200100064032019,0x4402100f8068034019,0x4601f00f006803401a,0x4602000e806803401a,0x4802000c806002e017,0x4602000d0064032019,0x4602000d8068034018,0x4802000d8068032019,0x4802000e0068032019,0x4602000d0064032019,0x4601f00e0068030018,0x4602000e0068032019,0x4602100e006c032018,0x4602000d0068032019,0x4601e00d0064032018,0x4a02200d0064030018,0x4602000e0068032019,0x4602000d806803401a,0x4602100e006c032019,0x4402000e0064030018,0x4602100e8068032019,0x4802000e006c03401a,0x4802000c805c02c016] 25 0x1a00c005802c01600b (by decide) (by decide)
    · dsimp only [ac]
      iterate 4 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells4274 : ∀ n, 4274 ≤ n → n ≤ 4808 → cycleClaim n := by
  let ec : List ℕ := [241,659,938,1221,1539,1722]
  let ac : List ℕ := [2415,2453,2601,2719,3104,3204]
  apply checkedCells 4274 4808 1722 ec ac 0xa984c51d50a441e2000 0xa564d522d8f2874a399 (by decide) (by decide)
  · apply sumCached 2137 ec [0x4602100d0044008000,0x5002300c005400c000,0x5002200b805400c000,0x5002300c805c00e000,0x4c02400c005c00a000,0x4a02200b805800e000,0x4a02200c005800e000,0x4a02100c805c00c000,0x4801f00c005800c000,0x4401e00c005400e000,0x4802000c805c00e000,0x4402100d005400e000,0x4601f00d004800c000,0x4602000d003c00c000,0x4802000c003c00e000,0x4602000c803800c000,0x4602000d0044010000,0x4802000d003800c000,0x4802000d004000c000,0x4602000c803c00e000,0x4601f00c803800e000,0x4802000c804400e000,0x4802100d004000c000,0x4602000c803c00c000,0x4601e00c803c00e000,0x4c02200c804000c000,0x4602000c804400e000,0x4802000d004000c000,0x4602100d003c00e000,0x4802000c004400e000,0x4802100c803000e000,0x4802000d805400e000,0x4802000b004800e000,0x4802000c803c00c000,0x4a02300d003400c000,0x4401e00c803c00e000,0x4802000c803800c000] 36 0x2a0130070020004000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 4 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 4274 ac [0x4602100e8070034018,0x4a02300f0070030018,0x4602200e805c02e017,0x4602300f0064032017,0x480240100068030018,0x4402200e806002e017,0x4402200f8068030018,0x4602300f8068032019,0x4602300f0064030018,0x4402200f0060030018,0x480240100064032019,0x4402200f8068034019,0x4602000f006803401a,0x46020010006803401a,0x4802000f0060030017,0x4602000f0064032019,0x4602000f8068034018,0x4802000f8068032019,0x480200100068034019,0x4602000f8064032019,0x4601f00f0068030018,0x460200100068032019,0x46021010006c032018,0x4602000f8068032019,0x4601e00e8064032018,0x4a02200f0064032018,0x4602000e006c032019,0x4602000d806803401a,0x4602100e0070032019,0x4402000e0068030018,0x4602100e8070032019,0x4802000e006c03401a,0x4802000c805c02c016,0x4802000d8068032019,0x4802300e806803401a,0x4401e00d8068032019,0x4602000e006c032019] 36 0x2a013008003c01c00e (by decide) (by decide)
    · dsimp only [ac]
      iterate 4 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells4809 : ∀ n, 4809 ≤ n → n ≤ 5410 → cycleClaim n := by
  let ec : List ℕ := [287,776,1057,1384,1738,1939]
  let ac : List ℕ := [2718,2778,2986,3173,3604]
  apply checkedCells 4809 5410 1939 ec ac 0xbec5672108bd023a000 0x5d1294916483a40e (by decide) (by decide)
  · apply sumCached 2404 ec [0x4602100d0044008000,0x5002300c005400c000,0x5002200b805400c000,0x5002300c805c00e000,0x4c02400c005c00e000,0x4a02200b8058012000,0x4a02200c005800e000,0x4a02300c805c00c000,0x4802300c005800c000,0x4402000c005400e000,0x4802000c805c00e000,0x4402100d005c00e000,0x4601f00d005800c000,0x4602000d005800e000,0x4802000c0054010000,0x4602000c803800e000,0x4602000d0044010000,0x4802000d003800e000,0x4802000d004000c000,0x4602000c803c00e000,0x4601f00c803800e000,0x4802000c804400e000,0x4802100d004000c000,0x4602000c803c00c000,0x4601e00c803c00e000,0x4c02200c804000c000,0x4602000c804400e000,0x4802000d004000c000,0x4602100d003c00e000,0x4802000c004400e000,0x4802100c803000e000,0x4802000d805400e000,0x4802000b004800e000,0x4802000c803c00c000,0x4a02300d003400e000,0x4401e00d004400e000,0x4802000d004000e000,0x4802100c003400e000,0x4c02200c004400c000,0x4402000c8048012000,0x4c02100d004000c000,0x4802100c003c00c000] 17 0x120080040014004000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 5 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 4809 ac [0x230108070034018,0x2500f8078030018,0x2300e807002e017,0x2300f0064032017,0x240108068030018,0x2200e806002e017,0x220100068030018,0x230100068032019,0x2300f0068030018,0x2200f0064030018,0x240100068032019,0x2200f8070034019,0x2300f006803401a,0x23010007003401a,0x2400f0060030017,0x2300f8064032019,0x2300f8068034018,0x2400f8068034019,0x24010006c034019,0x230100064032019,0x2300f0068032018,0x230100068032019,0x23010006c032018,0x2300f8068032019,0x2300f0064032018,0x250108064032018,0x23010006c032019,0x2300f006803401a,0x230100070034019,0x220100068030018,0x230100070032019,0x2400f806c03401a,0x2400f806002c016,0x2400f8068032019,0x24011006c03401a,0x2200f0068032019,0x230100070032019,0x2400f8068030018,0x240108068030018,0x2200f0068032019,0x24010007003401a,0x2400f8068030018] 17 0x90040020010008 (by decide) (by decide)
    · dsimp only [ac]
      iterate 5 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells5411 : ∀ n, 5411 ≤ n → n ≤ 6087 → cycleClaim n := by
  let ec : List ℕ := [339,894,1191,1565,1961,2183]
  let ac : List ℕ := [3044,3059,3140,3384,3784,4056]
  apply checkedCells 5411 6087 2183 ec ac 0xd6c61d2538d702a4000 0xd1c5e72799288924491 (by decide) (by decide)
  · apply sumCached 2705 ec [0x4602100d004400c000,0x5002300c0054010000,0x5002200b805400c000,0x5002300c805c010000,0x4c02400c005c010000,0x4a02200b8058014000,0x4a02200c005800e000,0x4a02300c805c00c000,0x4802300c005800e000,0x4402200c005400e000,0x4802400c805c010000,0x4402200d005c00e000,0x4601f00d005800c000,0x4602000d0058010000,0x4802000c0054010000,0x4602000c805800e000,0x4602000d0058010000,0x4802000d0048010000,0x4802000d004000c000,0x4602000c803c00e000,0x4601f00c803800e000,0x4802000c804400e000,0x4802100d004000c000,0x4602000c803c00c000,0x4601e00c803c010000,0x4c02200c804000c000,0x4602000c804400e000,0x4802000d004000c000,0x4602100d003c00e000,0x4802000c004400e000,0x4802100c803000e000,0x4802000d8054010000,0x4802000b004800e000,0x4802000c803c00c000,0x4a02300d003400e000,0x4401e00d004400e000,0x4802000d004000e000,0x4802100c003400e000,0x4c02200c004400c000,0x4402000c8048014000,0x4c02100d804000c000,0x4802100c003c00c000,0x4602000d004800e000,0x4802200c8040010000,0x4802000d0044010000,0x4e02200c804400c000,0x4602000c8040010000] 36 0x280130070020008000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 5 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 5411 ac [0x4602100e8068030018,0x4a02200f0060030018,0x4601f00e805c02e017,0x4601e00e006402e017,0x4802100d8060030018,0x4401d00c005c02e017,0x4402000d0060030018,0x4602000d0064032019,0x4601f00d0060030018,0x4401e00d0060030018,0x4802000d0064032019,0x4402100e0068032019,0x4601e00d006803401a,0x4602000e006803401a,0x4801f00c806002e017,0x4602000d0064032019,0x4601f00d8068030018,0x4801f00d8068032019,0x4802000d8068032018,0x4602000c8064032019,0x4601e00d0064030018,0x4602000d0064032019,0x4602000d8064030018,0x4601f00d0064032019,0x4601e00c8064030018,0x4a02100c8064030018,0x4602000d8064032019,0x4601e00d006803401a,0x4602100e0068032019,0x4402000d0060030018,0x4602000e0064032019,0x4801f00d806c03401a,0x4802000c005802c016,0x4802000d0064032019,0x4802200e006803401a,0x4401e00d0064032019,0x4602000e0064032019,0x4802000d0060030018,0x4802100d8060030018,0x4401f00d0064032019,0x4802000e006803401a,0x4802000d0060030018,0x4402000d8064032019,0x4802100e0064032019,0x4602000d806803401a,0x4c02200d0064032019,0x4602000d0064032019] 36 0x28013007803801c00e (by decide) (by decide)
    · dsimp only [ac]
      iterate 5 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells6088 : ∀ n, 6088 ≤ n → n ≤ 6849 → cycleClaim n := by
  let ec : List ℕ := [397,1043,1342,1765,2209,2456]
  let ac : List ℕ := [3425,3433,3454,3563,3841,4378,4564]
  apply checkedCells 6088 6849 2456 ec ac 0xf166e429f0f5c31a000 0x1d84d885af2a114b4a4a523 (by decide) (by decide)
  · apply sumCached 3044 ec [0x4602100d004400c000,0x5002300c0054010000,0x5002200b805400c000,0x5002300c805c010000,0x4c02400c005c010000,0x4a02200b8058014000,0x4a02200c005800e000,0x4a02300c805c012000,0x4602300c0058010000,0x4402200c0054010000,0x4802400c805c012000,0x4402200d005c010000,0x4602200d005800e000,0x4602000d0058010000,0x4802000c0054010000,0x4602000c805800e000,0x4602000d0058010000,0x4802000d0054010000,0x4802000d005400c000,0x4602000c805800e000,0x4601f00c805400e000,0x4802000c8054010000,0x4802100d004000e000,0x4602000c803c00e000,0x4601e00c803c010000,0x4c02200c804000c000,0x4602000c8044010000,0x4802000d004000c000,0x4602100d003c010000,0x4802000c004400e000,0x4802100c803000e000,0x4802000d8054012000,0x4802000b004800e000,0x4802000c803c00e000,0x4a02300d003400e000,0x4401e00d004400e000,0x4802000d0040010000,0x4802100c003400e000,0x4c02200c004400c000,0x4402000c8048014000,0x4c02100d804000c000,0x4802100c003c00c000,0x4602000d004800e000,0x4802200c8040010000,0x4802000d0044010000,0x4e02200c804400c000,0x4602000c8040010000,0x4602000c804000e000,0x4a02100d003800e000,0x4802200d804400e000,0x4a02200b004400e000,0x4602000c004400e000,0x4602100e0044012000] 33 0x26011006801c006000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 6 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 6088 ac [0x8c04201d00d8064030018,0x9404601e00c0060030018,0x8c04401d00b805c02e017,0x8c04601e00c806002e017,0x9004802000c8060030018,0x8803e01d00b805c02e017,0x8804001c00c0060030018,0x8c04001a00c8064032019,0x8c03e01a00c0060030018,0x8803c01a00c0060030018,0x9004001a00c8064032019,0x8804201c00d0068032019,0x8c03e01a00d006803401a,0x8c04001c00d006803401a,0x9004001900c005c02e017,0x8c04001a00c8064032019,0x8c04001b00d0064030018,0x9004001b00d0064032019,0x9004001c00d0064032018,0x8c04001a00c8064032019,0x8c03e01c00d0060030018,0x8c04001c00c8064032019,0x8c04201c00d8060030018,0x8c04001a00c8064032019,0x8c03c01a00c8060030018,0x9404401a00c8060030018,0x8c04001c00c8064032019,0x8c04001b00d006803401a,0x8c04201c00d0064032019,0x8804001c00c0060030018,0x8c04201d00c8064032019,0x9004001c00d806803401a,0x9004001800b005802c016,0x9004001a00c8064032019,0x9004601c00d006803401a,0x8803c01a00d0064032019,0x8c04001c00d0064032019,0x9004201a00c0060030018,0x9004401b00c0060030018,0x8803e01a00c8064032019,0x9004001c00d806803401a,0x9004001a00c0060030018,0x8804001b00d0064032019,0x9004201c00c8064032019,0x8c04001b00d006803401a,0x9804401a00c8064032019,0x8c04001a00c8064032018,0x8804001b00c8064032019,0x9004001b00d0068032019,0x9004401d00d806c03401a,0x9004201700b005802c016,0x8c04001a00c0060030018,0x8c04001c00e007003601b] 33 0x4c02000e006803401800c (by decide) (by decide)
    · dsimp only [ac]
      iterate 6 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells6850 : ∀ n, 6850 ≤ n → n ≤ 7706 → cycleClaim n := by
  let ec : List ℕ := [463,1195,1512,1991,2489,2763]
  let ac : List ℕ := [3854,3860,3875,3936,4191,4368,4989,5136]
  apply checkedCells 6850 7706 2763 ec ac 0x10fc7c62f4120c39c000 0x4289f2ce2061a2ef1730b925c7 (by decide) (by decide)
  · apply sumCached 3425 ec [0x4602100d004400c000,0x5002300c0054010000,0x5002200b805400c000,0x5002300c805c010000,0x4c02400c005c010000,0x4a02200b8058014000,0x4a02200c005800e000,0x4a02300c805c014000,0x4602300c0058010000,0x4402200c0054012000,0x4802400c805c012000,0x4402200d005c010000,0x4602300d005800e000,0x4602300d0058012000,0x4802100c0054010000,0x4602000c8058012000,0x4602000d0058010000,0x4802000d0054012000,0x4802000d0054010000,0x4602000c805800e000,0x4601f00c8054010000,0x4802000c8058010000,0x4802100d0058010000,0x4602000c805800e000,0x4601e00c8058010000,0x4c02200c805c00c000,0x4602000c8054010000,0x4802000d005800c000,0x4602100d0058012000,0x4802000c005400e000,0x4802100c805400e000,0x4802000d805c012000,0x4802000b004c00e000,0x4802000c803c00e000,0x4a02300d003400e000,0x4401e00d004400e000,0x4802000d0040010000,0x4802100c003400e000,0x4c02200c004400c000,0x4402000c8048014000,0x4c02100d804000e000,0x4802100c003c00c000,0x4602000d004800e000,0x4802200c8040010000,0x4802000d0044010000,0x4e02200c804400e000,0x4602000c8040010000,0x4602000c8040010000,0x4a02100d003800e000,0x4802200d804400e000,0x4a02200b004400e000,0x4602000c0044010000,0x4602100e0044012000,0x4a02100c8038010000,0x4602100d8040010000,0x4c02100c803c00e000,0x4602000c8044010000,0x4602000c0040010000,0x4802100d005400e000,0x4e02300c803c00c000] 13 0xe0070030010002000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 7 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 6850 ac [0x11808403a01c00d0060030018,0x12808c03c01d00c0060030018,0x11808803a01700b805c02e017,0x11808c03c01900c805c02e017,0x12009004001a00c0060030018,0x11008803a01800b805c02e017,0x11008803e01a00c0060030018,0x11808c03e01a00c8064032019,0x11808c03c01a00c0060030018,0x11008803c01800c0060030018,0x12009004001900c8064032019,0x11008803e01a00d0064032019,0x11808c03c01a00d006803401a,0x11808c04001a00d006803401a,0x12009003c01800c005c02e017,0x11808803c01900c8064032019,0x11808003e01a00d0060030018,0x12008003e01a00c8064032019,0x12008004001a00d0064030018,0x11808003e01900c8064032019,0x11807c03c01a00c0060030018,0x11808004001a00c8064032019,0x11808404001b00c8060030018,0x11808003e01a00c8064032019,0x11807803a01900c8060030018,0x12808804001900c0060030018,0x11808004001b00c8064032019,0x11808003a01a00d006803401a,0x11808404001c00c8064032019,0x11008004001a00c0060030018,0x11808404001c00c8064032019,0x12008003e01b00d006803401a,0x12008003c01700b005802c016,0x12008003e01a00c8064032019,0x12008c04201b00d006803401a,0x11007803c01a00c8064032019,0x11808004001b00c8064032019,0x12008403e01a00c0060030018,0x12008804201800c0060030018,0x11008003c01900c8064032019,0x12008404001c00d006803401a,0x12008403e01a00c0060030018,0x11008003c01a00c8064032019,0x12008803a01b00c8064032019,0x11808003a01a00d0068034019,0x13008803601900c8064032019,0x11808003801a00c8064032018,0x11008003801b00c8064032019,0x12008403601a00d0068032019,0x12008803e01c00d806803401a,0x12008803001700b005802c016,0x11808003801900c0060030018,0x11808403c01c00e006c03601b,0x12008403601b00c8060030018,0x11808403e01b00d806c03601b,0x12808403601900c8064032019,0x11808003601a00c805c02e017,0x11008003401800c0060030018,0x12008403601b00d006803401a,0x13808c03801a00c8060030018] 13 0x3801c00c0060030014008004 (by decide) (by decide)
    · dsimp only [ac]
      iterate 7 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cells7707 : ∀ n, 7707 ≤ n → n ≤ 7999 → cycleClaim n := by
  let ec : List ℕ := [537,1390,1755,2443,2793]
  let ac : List ℕ := [4013,4068,4312,4902,5332]
  apply checkedCells 7707 7999 2793 ec ac 0x80536d15b4432000 0x7be37517e4b7c5b4 (by decide) (by decide)
  · apply sumCached 3853 ec [0x2100e805400c000,0x2300f0058010000,0x2200e805400c000,0x2300f005c010000,0x24010005c010000,0x2200e805c014000,0x2200f805800e000,0x2300f805c014000,0x2300f0058010000,0x2200f0054014000,0x20010005c014000,0x2100f805c014000,0x1f00e8058012000,0x2000e0058014000,0x2000c8058012000,0x2000d0058012000,0x2000d8060012000,0x2000d8058014000,0x2000e0058012000,0x2000d006000e000,0x1f00e0054012000,0x2000e005c014000,0x2100e005c014000,0x2000d005800e000,0x1e00d005c010000,0x2200d005c00e000,0x2000e0058014000,0x2000d805c010000,0x2100e005c014000,0x2000e005c010000,0x2100e8058010000,0x2000e005c012000,0x2000c8058010000,0x2000d8058012000,0x2300e805c010000,0x1e00d8058012000,0x2000e0058010000,0x2100e005c012000,0x2200e8058010000,0x2000d005c016000,0x2100e0058010000,0x2100d805400c000,0x2000d8058012000,0x2200e8058012000,0x2000e8058012000,0x2200d805400e000,0x2000e005c014000,0x2000e0054010000,0x2100d8054010000,0x2200f8058012000,0x2200c0058010000,0x2000e0058012000,0x2100f0058012000,0x2100d8054012000,0x2100f8054012000,0x2100d805c010000,0x2000d8058010000,0x2000d0058012000,0x2100d805c010000,0x2300e005800e000,0x2100d8058012000,0x2200e005c014000] 32 0x100070028008000 (by decide) (by decide)
    · dsimp only [ec]
      iterate 7 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ec]; decide +kernel
  · apply sumCached 7707 ac [0x2100e806002c016,0x2200f0060030018,0x1d00e805c02a015,0x1e00f005c02e017,0x21010006002e017,0x1d00e805c02e017,0x2000f806002e017,0x2000f8064032019,0x1f00f0060030018,0x1e00f0060030018,0x20010006402e017,0x2100f8064030018,0x1e00f0068030018,0x200100068030018,0x1e00f005c02e017,0x1f00f0064032019,0x1f00f8060030018,0x1f00d8060030017,0x2000e0060030018,0x2000d0064032018,0x1e00e0060030017,0x2000e0064030018,0x2000e0060030018,0x1f00d006402e017,0x1e00d006002e017,0x2100d0060030018,0x2000e0064030017,0x1e00d806802e017,0x2100e0064030018,0x2000e0060030017,0x2000e8064030017,0x1f00e0068030018,0x2000c805802c016,0x2000d806402e017,0x2200e8068032018,0x1e00d806402e017,0x2000e0064030017,0x2000e0060030017,0x2100e806002e017,0x1f00d006402e017,0x2000e0068032018,0x2000d805c02e017,0x2000d806402e017,0x2100e8064030018,0x1f00e8064030018,0x2200d806402e017,0x2000e0060030018,0x2000e006002e017,0x2000d8064030018,0x2200f0068030018,0x2000c005802c016,0x2000e006002c016,0x2000f006c030018,0x1f00d805c02c016,0x2100f0068030018,0x2000d806402e017,0x2000d805c02e017,0x1d00d006002e017,0x2000d8068032019,0x2100e006002e017,0x1f00d805c02e017,0x2100e006002e017] 32 0xf007003001800c (by decide) (by decide)
    · dsimp only [ac]
      iterate 7 (refine cacheSplit 8 (by decide +kernel) ?_)
      decide +kernel
    · dsimp only [ac]; decide +kernel
  · dsimp only [ec]; decide +kernel
  · dsimp only [ac]; decide +kernel

noncomputable def sieveNat : List ℕ → ℕ → ℕ
  | [], n => n
  | p::ps, n => sieveNat ps n - sieveNat ps (n/p)

theorem sieveNat_correct (ps : List ℕ) (hd : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p) (n : ℕ) :
    sieveNat ps n = (survivors ps.toFinset n).card := by
  induction ps generalizing n with
  | nil => simp [sieveNat,survivors]
  | cons p ps ih =>
    have ppr := hp p List.mem_cons_self
    have ht := List.nodup_cons.mp hd
    have pr : ∀ q ∈ ps, q.Prime := fun q h => hp q (List.mem_cons_of_mem _ h)
    have step := sieveStep ps.toFinset ppr (by simpa using ht.1)
      (fun q h => pr q (List.mem_toFinset.mp h)) n
    rw [sieveNat, ih ht.2 pr, ih ht.2 pr, List.toFinset_cons]
    omega

noncomputable def support (v : ℕ) := (smallFactors 13 v).toFinset

theorem support_eq {v : ℕ} (hv : v < 8192) : support v = v.primeFactors := by
  simp [support,smallFactors_correct _ _ hv (show v < 2^(13+1) by omega)]

noncomputable def factorUnion (u v : ℕ) := ((smallFactors 13 u) ++ (smallFactors 13 v)).dedup

theorem exactPairCount {u v : ℕ} (h₁ : u ≠ 0) (h₂ : v ≠ 0) (hu : u < 8192) (hv : v < 8192)
    (x : ℕ) : sieveNat (factorUnion u v) x = (raw x u v).card := by
  have he : (factorUnion u v).toFinset = u.primeFactors ∪ v.primeFactors := by
    ext p
    simp [factorUnion,smallFactors_correct 13 u hu (show u<2^(13+1) by omega),
      smallFactors_correct 13 v hv (show v<2^(13+1) by omega)]
  rw [rawSieve h₁ h₂,sieveNat_correct (factorUnion u v) (List.nodup_dedup _) ?_,he]
  intro p h
  have h' := List.mem_toFinset.mpr h
  rw [he] at h'
  exact (mem_union.mp h').elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors

noncomputable def top (u : ℕ) := ∏ p ∈ support u, (p-1)
noncomputable def bot (u : ℕ) := ∏ p ∈ support u, p
noncomputable def width (u : ℕ) := (support u).card
noncomputable def productFloor (x u v s : ℕ) := x*top u*top v/(bot u*bot v)+1-2^(width u+s-1)

theorem productFloor_bound {u v z s : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : u ≠ v)
    (ua : u < 8192) (va : v < 8192) (za : z < 8192) (w : width v ≤ s)
    (ds : density z.primeFactors ≤ density v.primeFactors) (x : ℕ) :
    productFloor x u z s ≤ (raw x u v).card := by
  have step := rawLower hu.ne' hv.ne' hn x
  let m := x*top u*top z
  let d := bot u*bot z
  let e := 2^(width u+s-1)
  have uv {a : ℕ} (ha : a < 8192) : numerator a = top a ∧ denominator a = bot a := by
    simp only [top,bot,support_eq ha,numerator,denominator,and_self]
  have pos {a : ℕ} (ha : a < 8192) : 0 < (bot a : ℝ) := by
    rw [← (uv ha).2]; exact_mod_cast denominator_pos a
  have dp : 0 < (d:ℝ) := by
    simpa only [d,Nat.cast_mul] using mul_pos (pos ua) (pos za)
  have ratio : (m:ℝ)/d = (x:ℝ)*density u.primeFactors*density z.primeFactors := by
    rw [densityRatio,densityRatio,(uv ua).1,(uv ua).2,(uv za).1,(uv za).2]
    dsimp [m,d]
    push_cast
    ring
  have mom := mul_le_mul_of_nonneg_left ds (mul_nonneg (Nat.cast_nonneg x)
    (densityBounds (P := u.primeFactors) (fun _ h => Nat.prime_of_mem_primeFactors h)).1)
  have qty : ((m/d : ℕ):ℝ) ≤ (m:ℝ)/d := (le_div_iff₀ dp).mpr
    (by exact_mod_cast Nat.div_mul_le_self m d)
  have ce : (2:ℝ)^(u.primeFactors.card+v.primeFactors.card-1) ≤ (e:ℝ) := by
    dsimp only [e,width]
    unfold width at w
    rw [support_eq va] at w
    rw [support_eq ua]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right (Nat.add_le_add_left w _) 1)
  have he : m/d < (raw x u v).card+e := by
    exact_mod_cast (show ((m/d : ℕ):ℝ) < ((raw x u v).card:ℝ)+(e:ℝ) by linarith [qty.trans (ratio.le.trans mom)])
  change m/d+1-e ≤ _
  omega

theorem testPair_mono {h r R e E c C : ℕ} (hr : r ≤ R) (he : e ≤ E) (hc : c ≤ C)
    (ht : testPair h R e c) : testPair h r E C := by
  unfold testPair at *
  obtain ⟨h₁,h₂⟩ := ht
  constructor
  · rcases h₁ with a|a
    · exact Or.inl ((Nat.add_le_add_right (min_le_min_right _ hr) 1).trans (a.trans he))
    · exact Or.inr (a.trans hc)
  · rcases h₂ with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl ((Nat.add_le_add_right (min_le_min_right _ hr) 2).trans (a.trans he)))
    · right; right
      exact (Nat.add_le_add_right (Nat.add_le_add_right (min_le_min_left _
        (Nat.add_le_add_right hr 2)) _) _).trans (a.trans hc)

noncomputable def rowBits (j b : ℕ) := b / 536870912^j

theorem rowBits_succ (j b : ℕ) : rowBits (j+1) b = rowBits j (b/536870912) := by
  simp only [rowBits,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]

theorem rowEntryAt {t i b : ℕ} (ok : factorTableCheck t i b = true) (j : ℕ) (hj : j<t) :
    let u := 2*(i+j)+1
    let w := rowBits j b
    bot u = w%8192 ∧ top u = (w/8192)%8192 ∧ width u = (w/67108864)%8 := by
  induction t generalizing j i b with
  | zero => omega
  | succ t ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => simpa only [Nat.add_zero,rowBits,pow_zero,Nat.div_one,bot,top,width,support] using (of_decide_eq_true head)
    | succ j =>
      have rest := ih tail j (by omega)
      simpa only [rowBits_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest

noncomputable def vertexBits (u : ℕ) := rowBits (u/2%64) (factorTable (u/2/64))

theorem certifiedVertex {u : ℕ} (h : u%2=1 ∧ u<8064) :
    bot u = vertexBits u%8192 ∧ top u = (vertexBits u/8192)%8192 ∧
      width u = (vertexBits u/67108864)%8 := by
  have ok := factorTableValid (u/2/64) (by omega)
  have result := rowEntryAt ok (u/2%64) (by omega)
  have eu : 2*(64*(u/2/64)+u/2%64)+1 = u := by omega
  dsimp only at result
  rw [eu] at result
  exact result

noncomputable def quickBot (u : ℕ) := if u%2=1 ∧ u<8064 then vertexBits u%8192 else bot u
noncomputable def quickTop (u : ℕ) := if u%2=1 ∧ u<8064 then (vertexBits u/8192)%8192 else top u
noncomputable def quickWidth (u : ℕ) := if u%2=1 ∧ u<8064 then (vertexBits u/67108864)%8 else width u

theorem quickBot_eq (u : ℕ) : quickBot u = bot u := by
  by_cases h : u%2=1 ∧ u<8064
  · exact (if_pos h).trans (certifiedVertex h).1.symm
  · exact if_neg h

theorem quickTop_eq (u : ℕ) : quickTop u = top u := by
  by_cases h : u%2=1 ∧ u<8064
  · exact (if_pos h).trans (certifiedVertex h).2.1.symm
  · exact if_neg h

theorem quickWidth_eq (u : ℕ) : quickWidth u = width u := by
  by_cases h : u%2=1 ∧ u<8064
  · exact (if_pos h).trans (certifiedVertex h).2.2.symm
  · exact if_neg h

noncomputable def quickFloor (x u v s : ℕ) := x*quickTop u*quickTop v/(quickBot u*quickBot v)+1-2^(quickWidth u+s-1)

theorem quickFloor_eq (x u v s : ℕ) : quickFloor x u v s = productFloor x u v s := by
  simp only [quickFloor,productFloor,quickTop_eq,quickBot_eq,quickWidth_eq]

noncomputable def cheap (lo hi i u v s : ℕ) : Bool := decide (testPair hi i
  (quickFloor (lo/2) u v s) (quickFloor lo u v s-1))

noncomputable def exactTest (lo hi i u v : ℕ) : Bool :=
  let ps := factorUnion u v
  decide (testPair hi i (sieveNat ps (lo/2)) (sieveNat ps lo -1))

noncomputable def scanTail (lo hi W i u : ℕ) : List ℕ → Bool
  | [] => true
  | z::zs => cheap lo hi i u z W ||
      ((u == z || cheap lo hi i u z (quickWidth z) || exactTest lo hi i u z) && scanTail lo hi W i u zs)

theorem scanTail_spec {lo hi W i u v : ℕ} {ls : List ℕ}
    (ord : ls.Pairwise (fun a b => density a.primeFactors ≤ density b.primeFactors))
    (hv : v ∈ ls) (pass : scanTail lo hi W i u ls = true) :
    (∃ z ∈ ls, density z.primeFactors ≤ density v.primeFactors ∧ cheap lo hi i u z W = true) ∨
    (u == v || cheap lo hi i u v (quickWidth v) || exactTest lo hi i u v) = true := by
  induction ls with
  | nil => simp at hv
  | cons z zs ih =>
    obtain ok|rest := Bool.or_eq_true_iff.mp pass
    · left
      refine ⟨z,List.mem_cons_self,?_,ok⟩
      rcases List.mem_cons.mp hv with e|h
      · rw [e]
      · exact (List.pairwise_cons.mp ord).1 v h
    · obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp rest
      rcases List.mem_cons.mp hv with e|h
      · exact Or.inr (e ▸ first)
      rcases ih (List.pairwise_cons.mp ord).2 h tail with ⟨a,ha,le,chk⟩|hw
      · exact Or.inl ⟨a,List.mem_cons_of_mem _ ha,le,chk⟩
      · exact Or.inr hw


noncomputable def rowCheck (lo hi W i u : ℕ) (tail : List ℕ) : Bool :=
  cheap lo hi i u u W || scanTail lo hi W i u tail

noncomputable def tableRows (lo hi W : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, u::us => rowCheck lo hi W i u us && tableRows lo hi W (i+1) us

noncomputable def ratioLE (u v : ℕ) : Bool := decide (quickTop u*quickBot v ≤ quickTop v*quickBot u)

theorem ratioLE_sound {u v : ℕ} (hu : u < 8192) (hv : v < 8192) (h : ratioLE u v = true) :
    density u.primeFactors ≤ density v.primeFactors := by
  have le := of_decide_eq_true (show decide (quickTop u*quickBot v ≤ quickTop v*quickBot u)=true from h)
  simp only [quickTop_eq,quickBot_eq,top,bot,support_eq hu,support_eq hv] at le
  change numerator u*denominator v ≤ numerator v*denominator u at le
  rw [densityRatio,densityRatio, div_le_div_iff₀ (by exact_mod_cast denominator_pos u)
    (by exact_mod_cast denominator_pos v)]
  exact_mod_cast le

noncomputable def sortedRatios : List ℕ → Bool
  | [] | [_] => true
  | u::v::vs => ratioLE u v && sortedRatios (v::vs)

theorem sortedRatios_sound (ls : List ℕ) (hb : ∀ z ∈ ls, z < 8192) (h : sortedRatios ls = true) :
    ls.Pairwise (fun a b => density a.primeFactors ≤ density b.primeFactors) := by
  induction ls with
  | nil => exact .nil
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
      have ord := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz)) hv
      have uv := ratioLE_sound (hb u (by simp)) (hb v (by simp)) hu
      refine List.pairwise_cons.mpr ⟨?_,ord⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact uv
      · exact uv.trans ((List.pairwise_cons.mp ord).1 _ ha)

noncomputable def actual (lo hi i u v : ℕ) := testPair hi i
  ((candidates lo u v) ∩ evenInterval lo).card (candidates lo u v).card

theorem actual_symm {lo hi i u v : ℕ} (h : actual lo hi i u v) : actual lo hi i v u := by
  have eq : candidates lo v u = candidates lo u v := by
    ext z; simp [candidates,and_left_comm,and_comm,and_assoc]
  simpa only [actual,eq] using h

theorem rowCheck_sound {lo hi W i u v : ℕ} {tail : List ℕ} (mem : v ∈ tail)
    (hu : u ∈ odds hi) (hv : v ∈ odds hi) (hi' : hi < 8192) (hne : u ≠ v)
    (vw : width v ≤ W) (ord : density u.primeFactors ≤ density v.primeFactors)
    (sorted : tail.Pairwise (fun a b => density a.primeFactors ≤ density b.primeFactors))
    (upperTail : ∀ z ∈ tail, z < 8192)
    (h : rowCheck lo hi W i u tail = true) : actual lo hi i u v := by
  obtain ⟨huN,ou⟩ := mem_filter.mp hu
  obtain ⟨hvN,ov⟩ := mem_filter.mp hv
  obtain ⟨upos,ub⟩ := mem_Icc.mp huN
  obtain ⟨vpos,vb⟩ := mem_Icc.mp hvN
  have ua := ub.trans_lt hi'
  have va := vb.trans_lt hi'
  have finish (e a : ℕ) (he : e ≤ (raw (lo/2) u v).card) (ha : a ≤ (raw lo u v).card)
      (ok : testPair hi i e (a-1)) : actual lo hi i u v := by
    apply testPair_mono le_rfl _ _ ok
    · simpa only [rawEven _ _ _ ou ov] using he
    · have loss := rawFull lo u v
      omega
  have est {z s : ℕ} (za : z < 8192) (hw : width v ≤ s)
      (ds : density z.primeFactors ≤ density v.primeFactors) (ok : cheap lo hi i u z s = true) :
      actual lo hi i u v :=
    finish _ _ (productFloor_bound upos vpos hne ua va za hw ds _)
      (productFloor_bound upos vpos hne ua va za hw ds _)
      (by simpa only [cheap,decide_eq_true_eq,quickFloor_eq] using ok)
  obtain h|h := Bool.or_eq_true_iff.mp h
  · exact est ua vw ord h
  · rcases scanTail_spec sorted mem h with ⟨z,hz,hord,test⟩|hv'
    · exact est (upperTail z hz) vw hord test
    simp only [quickWidth_eq,hne,beq_iff_eq,Bool.or_eq_true_iff,false_or] at hv'
    rcases hv' with h|h
    · exact est va le_rfl le_rfl h
    · have eq := exactPairCount (by omega : u ≠ 0) (by omega : v ≠ 0) ua va
      exact finish _ _ (eq (lo/2)).le (eq lo).le (of_decide_eq_true h)

noncomputable def bits : List ℕ → ℕ
  | [] => 0
  | x::xs => (1 <<< x) ||| bits xs

theorem mem_bits (v : ℕ) (ls : List ℕ) : (bits ls).testBit v = true ↔ v ∈ ls := by
  induction ls with
  | nil => simp [bits]
  | cons a xs ih =>
    rw [bits,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Bool.or_eq_true_iff,ih]
    simp only [decide_eq_true_eq,List.mem_cons]
    tauto

noncomputable def rowData (hi W : ℕ) (ls : List ℕ) : Bool :=
  ls.all (fun z => decide (1 ≤ z ∧ z ≤ hi ∧ z%2=1 ∧ quickWidth z ≤ W))

theorem checkedRows (lo hi W : ℕ) (hi' : hi < 8192) (ls : List ℕ)
    (cov : bits ls = bits (oddList hi)) (bound : rowData hi W ls = true)
    (ord : sortedRatios ls = true) (tab : tableRows lo hi W 0 ls = true) :
    ∀ n, lo ≤ n → n ≤ hi → cycleClaim n := by
  have good {z} (hz : z ∈ ls) : z ∈ odds hi ∧ width z ≤ W := by
    have hh := of_decide_eq_true (List.all_eq_true.mp bound z hz)
    obtain ⟨a,b,c,d⟩ := hh
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,c⟩,(quickWidth_eq z) ▸ d⟩
  have allOdd : ∀ z ∈ odds hi, z ∈ ls := by
    intro z hz
    obtain ⟨hzN,oh⟩ := mem_filter.mp hz
    obtain ⟨_,hz'⟩ := mem_Icc.mp hzN
    rw [← mem_bits,cov,mem_bits]
    exact List.mem_map.mpr ⟨z/2,List.mem_range.mpr (by omega),by omega⟩
  have sorted := sortedRatios_sound ls (fun z hz =>
    (mem_Icc.mp (mem_filter.mp (good hz).1).1).2.trans_lt hi') ord
  let w := fun z => ls.idxOf z
  have chk (us : List ℕ) (i : ℕ) (inc : ∀ z ∈ us, z ∈ ls)
      (hw : ∀ z ∈ us, w z ≤ i+us.idxOf z)
      (so : us.Pairwise (fun a b => density a.primeFactors ≤ density b.primeFactors))
      (pass : tableRows lo hi W i us = true) :
      ∀ u ∈ us, ∀ v ∈ us, u ≠ v → actual lo hi (min (w u) (w v)) u v := by
    induction us generalizing i with
    | nil => simp
    | cons a us ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp pass
      have inc' := fun z (h : z ∈ us) => inc z (List.mem_cons_of_mem a h)
      have ord' := List.pairwise_cons.mp so
      have wa : w a ≤ i := by simpa using hw a List.mem_cons_self
      have inner := ih (i+1) inc' (by
        intro z hz
        have h := hw z (List.mem_cons_of_mem a hz)
        by_cases e : a=z
        · subst z; omega
        · simpa [List.idxOf_cons, e,Ne.symm e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
        ord'.2 tail
      have front {v} (hv : v ∈ us) (ne : a ≠ v) :
          actual lo hi (min (w a) (w v)) a v :=
        testPair_mono ((min_le_left _ _).trans wa) le_rfl le_rfl
          (rowCheck_sound hv (good (inc a List.mem_cons_self)).1 (good (inc' _ hv)).1
            hi' ne (good (inc' _ hv)).2 (ord'.1 v hv) ord'.2 (fun z hz => (mem_Icc.mp (mem_filter.mp (good (inc' z hz)).1).1).2.trans_lt hi') head)
      intro u hu v hv ne
      by_cases ea : u = a
      · subst u
        exact front ((List.mem_cons.mp hv).resolve_left ne.symm) ne
      have hu' := (List.mem_cons.mp hu).resolve_left ea
      by_cases eb : v = a
      · subst v
        simpa only [min_comm] using actual_symm (front hu' ne.symm)
      exact inner u hu' v ((List.mem_cons.mp hv).resolve_left eb) ne
  have test := chk ls 0 (by simp) (by simp [w]) sorted tab
  intro n ha hb A hA hsize l hl h₁ h₂
  exact cycleFromBlock ls allOdd (fun u hu v hv => test u (allOdd u hu) v (allOdd v hv))
    ha hb A hA hsize l hl h₁ h₂

noncomputable def rowSegment (lo hi W : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _+1, _, [] => true
  | t+1, i, u::us => rowCheck lo hi W i u us && rowSegment lo hi W t (i+1) us

theorem tableSplit (a : ℕ) {lo hi W i : ℕ} {ls : List ℕ}
    (h : rowSegment lo hi W a i ls = true)
    (tail : tableRows lo hi W (i+a) (ls.drop a) = true) : tableRows lo hi W i ls = true := by
  induction a generalizing i ls with
  | zero => simpa using tail
  | succ a ih =>
    cases ls with
    | nil => rfl
    | cons u us =>
      obtain ⟨hh,hr⟩ := Bool.and_eq_true_iff.mp h
      apply Bool.and_eq_true_iff.mpr
      exact ⟨hh,ih hr (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail)⟩

theorem cellsAll (test : ℕ → Bool) (start len : ℕ) (h : (List.range' start len).all test = true)
    {i : ℕ} (h₁ : start ≤ i) (h₂ : i < start+len) : test i = true := by
  apply List.all_eq_true.mp h
  simpa using (show start ≤ i ∧ i < start+len from ⟨h₁,h₂⟩)

theorem cellsAppend {test : ℕ → Bool} {s a b : ℕ}
    (h₁ : (List.range' s a).all test = true) (h₂ : (List.range' (s+a) b).all test = true) :
    (List.range' s (a+b)).all test = true := by
  rw [← List.range'_append_1,List.all_append,h₁,h₂]
  rfl


theorem halfBlocks {test : ℕ → Bool} {s n : ℕ}
    (l : (List.range' s (n/2)).all test=true)
    (r : (List.range' (s+n/2) (n-n/2)).all test=true) :
    (List.range' s n).all test=true := by
  have hh := cellsAppend l r
  rwa [show n/2+(n-n/2)=n by omega] at hh

noncomputable def inspectRows (lo hi W : ℕ) (ls : List ℕ) (step j : ℕ) : Bool :=
  rowSegment lo hi W step (j*step) (ls.drop (j*step))

theorem absoluteRows {lo hi W : ℕ} (ls : List ℕ) (step count : ℕ)
    (bound : ls.length ≤ count*step)
    (pass : (List.range' 0 count).all (inspectRows lo hi W ls step) = true) :
    tableRows lo hi W 0 ls = true := by
  have aux (k i : ℕ) (b : ls.length ≤ (i+k)*step)
      (h : ∀ j, i ≤ j → j < i+k → inspectRows lo hi W ls step j = true) :
      tableRows lo hi W (i*step) (ls.drop (i*step)) = true := by
    induction k generalizing i with
    | zero =>
      have le : ls.length ≤ i*step := by simpa using b
      rw [List.drop_eq_nil_of_le le]
      rfl
    | succ k ih =>
      apply tableSplit step (h i le_rfl (by omega))
      rw [List.drop_drop]
      have es : (i+1)*step = i*step+step := by simp [Nat.add_mul]
      rw [← es]
      apply ih (i+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b)
      intro j hl hu
      exact h j (by omega) (by omega)
  simpa using aux count 0 (by simpa using bound)
    (fun j _ hj => cellsAll _ _ _ pass (Nat.zero_le _) hj)

theorem tableNil {lo hi W i : ℕ} {ls : List ℕ} (h : ls = []) :
    tableRows lo hi W i ls = true := by simp [h,tableRows]

noncomputable def order6 : List ℕ := [3,5,7,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block6 : ∀ n, 6 ≤ n → n ≤ 7 → cycleClaim n := by
  apply checkedRows 6 7 2 (by decide)
    order6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order6 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order8 : List ℕ := [9,3,5,7,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block8 : ∀ n, 8 ≤ n → n ≤ 9 → cycleClaim n := by
  apply checkedRows 8 9 2 (by decide)
    order8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order8 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order10 : List ℕ := [9,3,5,7,11,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block10 : ∀ n, 10 ≤ n → n ≤ 11 → cycleClaim n := by
  apply checkedRows 10 11 2 (by decide)
    order10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order10 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order12 : List ℕ := [9,3,5,7,11,13,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block12 : ∀ n, 12 ≤ n → n ≤ 13 → cycleClaim n := by
  apply checkedRows 12 13 2 (by decide)
    order12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order12 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order14 : List ℕ := [15,9,3,5,7,11,13,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block14 : ∀ n, 14 ≤ n → n ≤ 15 → cycleClaim n := by
  apply checkedRows 14 15 2 (by decide)
    order14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order14 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order16 : List ℕ := [15,9,3,5,7,11,13,17,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block16 : ∀ n, 16 ≤ n → n ≤ 18 → cycleClaim n := by
  apply checkedRows 16 18 2 (by decide)
    order16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order16 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order19 : List ℕ := [15,21,9,3,5,7,11,13,17,19,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block19 : ∀ n, 19 ≤ n → n ≤ 21 → cycleClaim n := by
  apply checkedRows 19 21 2 (by decide)
    order19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order19 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order22 : List ℕ := [15,21,9,3,5,7,11,13,17,19,23,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block22 : ∀ n, 22 ≤ n → n ≤ 24 → cycleClaim n := by
  apply checkedRows 22 24 2 (by decide)
    order22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order22 12 1 (by decide +kernel)
  decide +kernel

noncomputable def order25 : List ℕ := [15,21,27,9,3,25,5,7,11,13,17,19,23,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block25 : ∀ n, 25 ≤ n → n ≤ 28 → cycleClaim n := by
  apply checkedRows 25 28 2 (by decide)
    order25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order25 12 2 (by decide +kernel)
  decide +kernel

noncomputable def order29 : List ℕ := [15,21,27,9,3,25,5,7,11,13,17,19,23,29,31,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block29 : ∀ n, 29 ≤ n → n ≤ 32 → cycleClaim n := by
  apply checkedRows 29 32 2 (by decide)
    order29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order29 12 2 (by decide +kernel)
  decide +kernel

noncomputable def order33 : List ℕ := [15,21,33,27,9,3,35,25,5,7,11,13,17,19,23,29,31,37,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block33 : ∀ n, 33 ≤ n → n ≤ 37 → cycleClaim n := by
  apply checkedRows 33 37 2 (by decide)
    order33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order33 12 2 (by decide +kernel)
  decide +kernel

noncomputable def order38 : List ℕ := [15,21,33,39,27,9,3,35,25,5,7,11,13,17,19,23,29,31,37,41,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block38 : ∀ n, 38 ≤ n → n ≤ 42 → cycleClaim n := by
  apply checkedRows 38 42 2 (by decide)
    order38
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order38 12 2 (by decide +kernel)
  decide +kernel

noncomputable def order43 : List ℕ := [45,15,21,33,39,27,9,3,35,25,5,7,11,13,17,19,23,29,31,37,41,43,47,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block43 : ∀ n, 43 ≤ n → n ≤ 48 → cycleClaim n := by
  apply checkedRows 43 48 2 (by decide)
    order43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order43 12 2 (by decide +kernel)
  decide +kernel

noncomputable def order49 : List ℕ := [45,15,21,33,39,51,27,9,3,35,55,25,5,49,7,11,13,17,19,23,29,31,37,41,43,47,53,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block49 : ∀ n, 49 ≤ n → n ≤ 55 → cycleClaim n := by
  apply checkedRows 49 55 2 (by decide)
    order49
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order49 12 3 (by decide +kernel)
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order56 : List ℕ := [45,15,63,21,33,39,51,57,27,9,3,35,55,25,5,49,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block56 : ∀ n, 56 ≤ n → n ≤ 63 → cycleClaim n := by
  apply checkedRows 56 63 2 (by decide)
    order56
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order56 12 3 (by decide +kernel)
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order64 : List ℕ := [45,15,63,21,33,39,51,57,69,27,9,3,35,55,65,25,5,49,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block64 : ∀ n, 64 ≤ n → n ≤ 72 → cycleClaim n := by
  apply checkedRows 64 72 2 (by decide)
    order64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order64 12 3 (by decide +kernel)
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order73 : List ℕ := [75,45,15,63,21,33,39,51,57,69,81,27,9,3,35,55,65,77,25,5,49,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block73 : ∀ n, 73 ≤ n → n ≤ 82 → cycleClaim n := by
  apply checkedRows 73 82 2 (by decide)
    order73
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order73 12 4 (by decide +kernel)
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order83 : List ℕ := [75,45,15,63,21,33,39,51,57,69,87,93,81,27,9,3,35,55,65,85,77,91,25,5,49,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block83 : ∀ n, 83 ≤ n → n ≤ 93 → cycleClaim n := by
  apply checkedRows 83 93 2 (by decide)
    order83
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order83 12 4 (by decide +kernel)
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order94 : List ℕ := [105,75,45,15,63,21,99,33,39,51,57,69,87,93,81,27,9,3,35,55,65,85,95,77,91,25,5,49,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block94 : ∀ n, 94 ≤ n → n ≤ 105 → cycleClaim n := by
  apply checkedRows 94 105 3 (by decide)
    order94
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order94 12 5 (by decide +kernel)
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order106 : List ℕ := [105,75,45,15,63,21,99,33,117,39,51,57,69,87,93,111,81,27,9,3,35,55,65,85,95,115,77,91,25,5,119,49,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem block106 : ∀ n, 106 ≤ n → n ≤ 119 → cycleClaim n := by
  apply checkedRows 106 119 3 (by decide)
    order106
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order106 12 5 (by decide +kernel)
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


noncomputable def order120 : List ℕ := [105,135,75,45,15,63,21,99,33,117,39,51,57,69,87,93,111,123,129,81,27,9,3,35,55,65,85,95,115,77,91,125,25,5,119,133,49,7,121,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem rows120 : ∀ n, 120 ≤ n → n ≤ 135 → cycleClaim n := by
  apply checkedRows 120 135 3 (by decide)
    order120
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order120 12 6 (by decide +kernel)
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order136 : List ℕ := [105,135,75,45,15,147,63,21,99,33,117,39,153,51,57,69,87,93,111,123,129,141,81,27,9,3,35,55,65,85,95,115,145,77,91,125,25,5,119,133,143,49,7,121,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem rows136 : ∀ n, 136 ≤ n → n ≤ 153 → cycleClaim n := by
  apply checkedRows 136 153 3 (by decide)
    order136
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order136 12 7 (by decide +kernel)
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order154 : List ℕ := [105,165,135,75,45,15,147,63,21,99,33,117,39,153,51,171,57,69,87,93,111,123,129,141,159,81,27,9,3,35,55,65,85,95,115,145,155,77,91,125,25,5,119,133,161,143,49,7,121,11,169,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem rows154 : ∀ n, 154 ≤ n → n ≤ 173 → cycleClaim n := by
  apply checkedRows 154 173 3 (by decide)
    order154
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order154 12 8 (by decide +kernel)
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order174 : List ℕ := [105,165,195,135,75,45,15,189,147,63,21,99,33,117,39,153,51,171,57,69,87,93,111,123,129,141,159,177,183,81,27,9,3,175,35,55,65,85,95,115,145,155,185,77,91,125,25,5,119,133,161,143,187,49,7,121,11,169,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem rows174 : ∀ n, 174 ≤ n → n ≤ 195 → cycleClaim n := by
  apply checkedRows 174 195 3 (by decide)
    order174
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order174 12 9 (by decide +kernel)
  iterate 3 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order196 : List ℕ := [105,165,195,135,75,45,15,189,147,63,21,99,33,117,39,153,51,171,57,207,69,87,93,111,123,129,141,159,177,183,201,213,219,81,27,9,3,175,35,55,65,85,95,115,145,155,185,77,205,215,91,125,25,5,119,133,161,203,217,143,187,49,7,209,121,11,169,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,1]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem rows196 : ∀ n, 196 ≤ n → n ≤ 220 → cycleClaim n := by
  apply checkedRows 196 220 3 (by decide)
    order196
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply absoluteRows order196 12 10 (by decide +kernel)
  iterate 3 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order1478 : List ℕ := [1155,1365,1575,945,735,525,315,105,1485,825,495,165,975,585,195,1275,765,255,1425,855,285,1035,345,1305,435,1395,465,555,1617,693,231,615,645,705,795,885,915,1005,1065,1095,1185,1245,1335,819,273,1455,1515,1545,1605,1635,1215,1125,675,405,375,225,135,75,45,15,1071,357,1197,399,1449,483,609,651,777,861,903,987,1287,429,1113,1239,1281,1407,1491,1533,1659,561,1323,1029,567,441,189,147,63,21,627,663,759,741,957,1023,897,1221,1353,1419,1551,1131,969,1209,1443,1173,1599,1311,1479,1089,891,363,297,99,33,1581,1653,1521,1053,507,351,117,39,385,1377,867,459,153,51,1539,1083,513,171,57,455,1587,621,207,69,783,261,87,837,279,93,595,999,333,111,665,1107,369,123,1161,387,129,1269,423,141,1431,477,159,1593,531,177,1647,549,183,805,603,201,639,213,657,219,711,237,747,249,801,267,873,291,909,303,927,309,963,321,981,327,1017,339,1143,381,1179,393,1233,411,1251,417,1015,1341,447,1359,453,1413,471,1467,489,1503,501,1557,519,1611,537,1629,543,573,579,591,597,633,1085,669,681,687,699,717,723,753,771,789,807,813,831,843,849,879,921,933,939,951,993,1011,1041,1047,1059,1077,1101,1119,1137,1149,1167,1191,1203,1227,1257,1263,1293,1299,1317,1329,1347,1371,1383,1389,1401,1437,1461,1473,1497,1509,1527,1563,1569,1623,1641,729,243,81,27,9,3,1295,1435,1505,1645,715,935,1225,875,245,175,35,1045,1105,1265,1235,1595,1495,1615,1001,1375,605,275,55,1309,1463,1625,845,325,65,1547,1445,425,85,475,95,575,115,725,145,775,155,925,185,847,539,77,1025,205,1075,215,1175,235,1325,265,1475,295,1525,305,335,355,365,395,415,445,1183,637,91,485,505,515,535,545,565,635,655,685,695,745,755,785,815,835,865,895,905,955,965,985,995,1055,1115,1135,1145,1165,1195,1205,1255,1285,1315,1345,1355,1385,1405,1415,1465,1535,1555,1565,1585,1655,625,125,25,5,833,119,931,133,1127,161,1421,203,1519,217,259,287,301,329,1573,143,371,413,427,469,497,511,553,581,623,679,707,721,749,763,791,889,917,959,973,1043,1057,1099,1141,1169,1211,1253,1267,1337,1351,1379,1393,1477,1561,1589,1603,1631,187,343,49,7,209,221,253,247,319,341,299,407,451,473,517,377,323,583,403,649,671,737,781,803,869,481,913,979,1067,1111,391,1133,533,1177,1199,1243,559,1397,1441,1507,1529,1639,1661,611,689,437,767,793,493,1331,121,11,871,923,949,527,1027,1079,1157,1261,1313,1339,1391,1417,551,1469,629,1651,589,697,731,799,703,169,13,901,667,779,1003,817,713,1037,1139,893,1207,1241,1343,1007,1411,1513,851,1121,1649,1159,943,1273,1349,989,899,1387,1501,1577,1081,1219,1073,1357,1403,289,17,1147,1189,1541,1633,1247,1271,1363,1333,1457,1537,361,19,1517,1643,1591,529,23,841,29,961,31,1369,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers1478 : bits order1478 = bits (oddList 1662) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds1478 : rowData 1662 4 order1478 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders1478 : sortedRatios order1478 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows1478 : ∀ n, 1478 ≤ n → n ≤ 1662 → cycleClaim n := by
  apply checkedRows 1478 1662 4 (by decide) order1478 covers1478 bounds1478 orders1478
  apply absoluteRows order1478 12 70 (by decide +kernel)
  iterate 6 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order221 : List ℕ := [105,165,195,231,225,135,75,45,15,189,147,63,21,99,33,117,39,153,51,171,57,207,69,87,93,111,123,129,141,159,177,183,201,213,219,237,243,81,27,9,3,245,175,35,55,65,85,95,115,145,155,185,77,205,215,235,91,125,25,5,119,133,161,203,217,143,187,49,7,209,221,247,121,11,169,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers221 : bits order221 = bits (oddList 248) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds221 : rowData 248 3 order221 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders221 : sortedRatios order221 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows221 : ∀ n, 221 ≤ n → n ≤ 248 → cycleClaim n := by
  apply checkedRows 221 248 3 (by decide) order221 covers221 bounds221 orders221
  apply absoluteRows order221 12 11 (by decide +kernel)
  iterate 3 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order249 : List ℕ := [105,165,195,255,231,273,225,135,75,45,15,189,147,63,21,99,33,117,39,153,51,171,57,207,69,261,87,279,93,111,123,129,141,159,177,183,201,213,219,237,249,267,243,81,27,9,3,245,175,35,275,55,65,85,95,115,145,155,185,77,205,215,235,265,91,125,25,5,119,133,161,203,217,259,143,187,49,7,209,221,253,247,121,11,169,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers249 : bits order249 = bits (oddList 280) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds249 : rowData 280 3 order249 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders249 : sortedRatios order249 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows249 : ∀ n, 249 ≤ n → n ≤ 280 → cycleClaim n := by
  apply checkedRows 249 280 3 (by decide) order249 covers249 bounds249 orders249
  apply absoluteRows order249 12 12 (by decide +kernel)
  iterate 3 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order281 : List ℕ := [315,105,165,195,255,285,231,273,225,135,75,45,15,189,147,63,21,297,99,33,117,39,153,51,171,57,207,69,261,87,279,93,111,123,129,141,159,177,183,201,213,219,237,249,267,291,303,309,243,81,27,9,3,245,175,35,275,55,65,85,95,115,145,155,185,77,205,215,235,265,295,305,91,125,25,5,119,133,161,203,217,259,287,301,143,187,49,7,209,221,253,247,299,121,11,169,13,289,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers281 : bits order281 = bits (oddList 316) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds281 : rowData 316 3 order281 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders281 : sortedRatios order281 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows281 : ∀ n, 281 ≤ n → n ≤ 316 → cycleClaim n := by
  apply checkedRows 281 316 3 (by decide) order281 covers281 bounds281 orders281
  apply absoluteRows order281 12 14 (by decide +kernel)
  iterate 3 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order317 : List ℕ := [315,105,165,195,255,285,345,231,273,225,135,75,45,15,189,147,63,21,297,99,33,351,117,39,153,51,171,57,207,69,261,87,279,93,333,111,123,129,141,159,177,183,201,213,219,237,249,267,291,303,309,321,327,339,243,81,27,9,3,245,175,35,275,55,325,65,85,95,115,145,155,185,77,205,215,235,265,295,305,335,355,91,125,25,5,119,133,161,203,217,259,287,301,329,143,187,343,49,7,209,221,253,247,319,341,299,323,121,11,169,13,289,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers317 : bits order317 = bits (oddList 356) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds317 : rowData 356 3 order317 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders317 : sortedRatios order317 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows317 : ∀ n, 317 ≤ n → n ≤ 356 → cycleClaim n := by
  apply checkedRows 317 356 3 (by decide) order317 covers317 bounds317 orders317
  apply absoluteRows order317 12 15 (by decide +kernel)
  iterate 3 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order1037 : List ℕ := [1155,945,735,525,315,105,825,495,165,975,585,195,765,255,855,285,1035,345,435,465,555,693,231,615,645,705,795,885,915,1005,1065,1095,819,273,1125,675,405,375,225,135,75,45,15,1071,357,399,483,609,651,777,861,903,987,429,1113,561,1029,567,441,189,147,63,21,627,663,759,741,957,1023,897,1131,969,1089,891,363,297,99,33,1053,507,351,117,39,385,867,459,153,51,1083,513,171,57,455,621,207,69,783,261,87,837,279,93,595,999,333,111,665,1107,369,123,1161,387,129,423,141,477,159,531,177,549,183,805,603,201,639,213,657,219,711,237,747,249,801,267,873,291,909,303,927,309,963,321,981,327,1017,339,1143,381,393,411,417,1015,447,453,471,489,501,519,537,543,573,579,591,597,633,1085,669,681,687,699,717,723,753,771,789,807,813,831,843,849,879,921,933,939,951,993,1011,1041,1047,1059,1077,1101,1119,1137,1149,729,243,81,27,9,3,715,935,875,245,175,35,1045,1105,1001,605,275,55,845,325,65,425,85,475,95,575,115,725,145,775,155,925,185,847,539,77,1025,205,1075,215,235,265,295,305,335,355,365,395,415,445,637,91,485,505,515,535,545,565,635,655,685,695,745,755,785,815,835,865,895,905,955,965,985,995,1055,1115,1135,1145,1165,625,125,25,5,833,119,931,133,1127,161,203,217,259,287,301,329,143,371,413,427,469,497,511,553,581,623,679,707,721,749,763,791,889,917,959,973,1043,1057,1099,1141,187,343,49,7,209,221,253,247,319,341,299,407,451,473,517,377,323,583,403,649,671,737,781,803,869,481,913,979,1067,1111,391,1133,533,559,611,689,437,767,793,493,121,11,871,923,949,527,1027,1079,1157,551,629,589,697,731,799,703,169,13,901,667,779,1003,817,713,1037,1139,893,1007,851,1121,1159,943,989,899,1081,1073,289,17,1147,361,19,529,23,841,29,961,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers1037 : bits order1037 = bits (oddList 1166) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds1037 : rowData 1166 4 order1037 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders1037 : sortedRatios order1037 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows1037 : ∀ n, 1037 ≤ n → n ≤ 1166 → cycleClaim n := by
  apply checkedRows 1037 1166 4 (by decide) order1037 covers1037 bounds1037 orders1037
  apply absoluteRows order1037 12 49 (by decide +kernel)
  iterate 5 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order1167 : List ℕ := [1155,945,735,525,315,105,825,495,165,975,585,195,1275,765,255,855,285,1035,345,1305,435,465,555,693,231,615,645,705,795,885,915,1005,1065,1095,1185,1245,819,273,1215,1125,675,405,375,225,135,75,45,15,1071,357,1197,399,483,609,651,777,861,903,987,1287,429,1113,1239,1281,561,1029,567,441,189,147,63,21,627,663,759,741,957,1023,897,1221,1131,969,1209,1173,1311,1089,891,363,297,99,33,1053,507,351,117,39,385,867,459,153,51,1083,513,171,57,455,621,207,69,783,261,87,837,279,93,595,999,333,111,665,1107,369,123,1161,387,129,1269,423,141,477,159,531,177,549,183,805,603,201,639,213,657,219,711,237,747,249,801,267,873,291,909,303,927,309,963,321,981,327,1017,339,1143,381,1179,393,1233,411,1251,417,1015,447,453,471,489,501,519,537,543,573,579,591,597,633,1085,669,681,687,699,717,723,753,771,789,807,813,831,843,849,879,921,933,939,951,993,1011,1041,1047,1059,1077,1101,1119,1137,1149,1167,1191,1203,1227,1257,1263,1293,1299,729,243,81,27,9,3,1295,715,935,1225,875,245,175,35,1045,1105,1265,1235,1001,605,275,55,1309,845,325,65,425,85,475,95,575,115,725,145,775,155,925,185,847,539,77,1025,205,1075,215,1175,235,265,295,305,335,355,365,395,415,445,1183,637,91,485,505,515,535,545,565,635,655,685,695,745,755,785,815,835,865,895,905,955,965,985,995,1055,1115,1135,1145,1165,1195,1205,1255,1285,625,125,25,5,833,119,931,133,1127,161,203,217,259,287,301,329,143,371,413,427,469,497,511,553,581,623,679,707,721,749,763,791,889,917,959,973,1043,1057,1099,1141,1169,1211,1253,1267,187,343,49,7,209,221,253,247,319,341,299,407,451,473,517,377,323,583,403,649,671,737,781,803,869,481,913,979,1067,1111,391,1133,533,1177,1199,1243,559,611,689,437,767,793,493,121,11,871,923,949,527,1027,1079,1157,1261,551,629,589,697,731,799,703,169,13,901,667,779,1003,817,713,1037,1139,893,1207,1241,1007,851,1121,1159,943,1273,989,899,1081,1219,1073,289,17,1147,1189,1247,1271,361,19,529,23,841,29,961,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers1167 : bits order1167 = bits (oddList 1312) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds1167 : rowData 1312 4 order1167 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders1167 : sortedRatios order1167 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows1167 : ∀ n, 1167 ≤ n → n ≤ 1312 → cycleClaim n := by
  apply checkedRows 1167 1312 4 (by decide) order1167 covers1167 bounds1167 orders1167
  apply absoluteRows order1167 12 55 (by decide +kernel)
  iterate 5 (all_goals apply halfBlocks)
  all_goals decide +kernel

noncomputable def order1313 : List ℕ := [1155,1365,945,735,525,315,105,825,495,165,975,585,195,1275,765,255,1425,855,285,1035,345,1305,435,1395,465,555,693,231,615,645,705,795,885,915,1005,1065,1095,1185,1245,1335,819,273,1455,1215,1125,675,405,375,225,135,75,45,15,1071,357,1197,399,1449,483,609,651,777,861,903,987,1287,429,1113,1239,1281,1407,561,1323,1029,567,441,189,147,63,21,627,663,759,741,957,1023,897,1221,1353,1419,1131,969,1209,1443,1173,1311,1089,891,363,297,99,33,1053,507,351,117,39,385,1377,867,459,153,51,1083,513,171,57,455,621,207,69,783,261,87,837,279,93,595,999,333,111,665,1107,369,123,1161,387,129,1269,423,141,1431,477,159,531,177,549,183,805,603,201,639,213,657,219,711,237,747,249,801,267,873,291,909,303,927,309,963,321,981,327,1017,339,1143,381,1179,393,1233,411,1251,417,1015,1341,447,1359,453,1413,471,1467,489,501,519,537,543,573,579,591,597,633,1085,669,681,687,699,717,723,753,771,789,807,813,831,843,849,879,921,933,939,951,993,1011,1041,1047,1059,1077,1101,1119,1137,1149,1167,1191,1203,1227,1257,1263,1293,1299,1317,1329,1347,1371,1383,1389,1401,1437,1461,1473,729,243,81,27,9,3,1295,1435,715,935,1225,875,245,175,35,1045,1105,1265,1235,1001,1375,605,275,55,1309,1463,845,325,65,1445,425,85,475,95,575,115,725,145,775,155,925,185,847,539,77,1025,205,1075,215,1175,235,1325,265,1475,295,305,335,355,365,395,415,445,1183,637,91,485,505,515,535,545,565,635,655,685,695,745,755,785,815,835,865,895,905,955,965,985,995,1055,1115,1135,1145,1165,1195,1205,1255,1285,1315,1345,1355,1385,1405,1415,1465,625,125,25,5,833,119,931,133,1127,161,1421,203,217,259,287,301,329,143,371,413,427,469,497,511,553,581,623,679,707,721,749,763,791,889,917,959,973,1043,1057,1099,1141,1169,1211,1253,1267,1337,1351,1379,1393,1477,187,343,49,7,209,221,253,247,319,341,299,407,451,473,517,377,323,583,403,649,671,737,781,803,869,481,913,979,1067,1111,391,1133,533,1177,1199,1243,559,1397,1441,611,689,437,767,793,493,1331,121,11,871,923,949,527,1027,1079,1157,1261,1313,1339,1391,1417,551,1469,629,589,697,731,799,703,169,13,901,667,779,1003,817,713,1037,1139,893,1207,1241,1343,1007,1411,851,1121,1159,943,1273,1349,989,899,1387,1081,1219,1073,1357,1403,289,17,1147,1189,1247,1271,1363,1333,1457,361,19,529,23,841,29,961,31,1369,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covers1313 : bits order1313 = bits (oddList 1477) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bounds1313 : rowData 1477 4 order1313 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem orders1313 : sortedRatios order1313 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem rows1313 : ∀ n, 1313 ≤ n → n ≤ 1477 → cycleClaim n := by
  apply checkedRows 1313 1477 4 (by decide) order1313 covers1313 bounds1313 orders1313
  apply absoluteRows order1313 12 62 (by decide +kernel)
  iterate 5 (all_goals apply halfBlocks)
  all_goals decide +kernel

/-- Every admissible odd cycle length occurs for every interval below the analytic cutoff. -/
theorem adjacentRanges {a b c : ℕ}
    (left : ∀ n, a ≤ n → n ≤ b → cycleClaim n)
    (right : ∀ n, b+1 ≤ n → n ≤ c → cycleClaim n) :
    ∀ n, a ≤ n → n ≤ c → cycleClaim n := by
  intro n lower upper
  by_cases split : n ≤ b
  · exact left n lower split
  · exact right n (by omega) upper

theorem finiteRange {n : ℕ} (hn : n < 8000) : cycleClaim n := by
  by_cases h : n < 6
  · exact belowSix h
  · exact (adjacentRanges (adjacentRanges (adjacentRanges (adjacentRanges (adjacentRanges block6 (adjacentRanges block8 block10)) (adjacentRanges (adjacentRanges block12 block14) (adjacentRanges block16 block19))) (adjacentRanges (adjacentRanges block22 (adjacentRanges block25 block29)) (adjacentRanges (adjacentRanges block33 block38) (adjacentRanges block43 block49)))) (adjacentRanges (adjacentRanges (adjacentRanges block56 (adjacentRanges block64 block73)) (adjacentRanges (adjacentRanges block83 block94) (adjacentRanges block106 rows120))) (adjacentRanges (adjacentRanges rows136 (adjacentRanges rows154 rows174)) (adjacentRanges (adjacentRanges rows196 rows221) (adjacentRanges rows249 rows281))))) (adjacentRanges (adjacentRanges (adjacentRanges (adjacentRanges rows317 (adjacentRanges cells357 cells402)) (adjacentRanges (adjacentRanges cells453 cells510) (adjacentRanges cells574 cells646))) (adjacentRanges (adjacentRanges cells727 (adjacentRanges cells818 cells921)) (adjacentRanges (adjacentRanges rows1037 rows1167) (adjacentRanges rows1313 rows1478)))) (adjacentRanges (adjacentRanges (adjacentRanges cells1663 (adjacentRanges cells1871 cells2105)) (adjacentRanges (adjacentRanges cells2369 cells2666) (adjacentRanges cells3000 cells3376))) (adjacentRanges (adjacentRanges cells3799 (adjacentRanges cells4274 cells4809)) (adjacentRanges (adjacentRanges cells5411 cells6088) (adjacentRanges cells6850 cells7707)))))) n (by omega) (by omega)

/-- The remaining obligations are bounds on the cumulative distribution of the arithmetic capacities. -/
theorem allFromTail
    (tail : ∀ n, 8000 ≤ n → ∃ Y, n/6 ≤ Y ∧
      (lowCapacity n (n/2) 0).card = 0 ∧
      (∀ y, 0 < y → y ≤ Y → (lowCapacity n (n/2) y).card < y) ∧
      (∀ j, 0 < j → j ≤ n/6 →
        (lowCapacity n n (n-threshold n+n/6+j-1)).card ≤ Y+1-n/6+j-2)) :
    type_of% @Erdos883.erdos_883.parts.i := by
  intro n
  by_cases hn : n < 8000
  · exact finiteRange hn
  obtain ⟨Y,hm,hz,he,hf⟩ := tail n (by omega)
  exact cycleFromDistributions hm hz he hf

/-- The members of an exact prime signature have a fixed divisor and a coprime cofactor. -/
noncomputable def primeClass (d r n : ℕ) := (Icc 1 n).filter (fun v => d ∣ v ∧ r.Coprime (v/d))

noncomputable def unitsUpTo (r n : ℕ) := (Icc 1 n).filter (fun v => r.Coprime v)

theorem primeClass_eq {d r : ℕ} (hd : 0 < d) (n : ℕ) :
    primeClass d r n = (unitsUpTo r (n/d)).image (d*·) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hn,⟨z,rfl⟩,hc⟩ := mem_filter.mp hv
    obtain ⟨hpos,hu⟩ := mem_Icc.mp hn
    have hz : 0 < z := by
      by_contra! hh
      have : z=0 := by omega
      simp [this] at hpos
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,?_⟩,?_⟩,rfl⟩
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hu)
    · simpa [Nat.mul_div_cancel_left _ hd] using hc
  · intro hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨hn,hc⟩ := mem_filter.mp hz
    obtain ⟨hpos,hu⟩ := mem_Icc.mp hn
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hpos,?_⟩,dvd_mul_right _ _,?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hu
    · simpa [Nat.mul_div_cancel_left _ hd] using hc

theorem primeClass_card {d r : ℕ} (hd : 0 < d) (n : ℕ) :
    (primeClass d r n).card = (unitsUpTo r (n/d)).card := by
  rw [primeClass_eq hd,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]

theorem units_period (r k : ℕ) : (unitsUpTo r (k+r)).card =
    (unitsUpTo r k).card + r.totient := by
  let I := (Ico (k+1) (k+1+r)).filter (fun z => r.Coprime z)
  have eq : unitsUpTo r (k+r) = unitsUpTo r k ∪ I := by
    ext v
    simp only [I,unitsUpTo,mem_union,mem_filter,mem_Icc,mem_Ico]
    omega
  have dis : Disjoint (unitsUpTo r k) I := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    have h₁ := (mem_Icc.mp (mem_filter.mp hv).1).2
    have h₂ := (mem_Ico.mp (mem_filter.mp h).1).1
    omega
  rw [eq,card_union_of_disjoint dis,Nat.filter_coprime_Ico_eq_totient]

/-- Residual discrepancy on one period controls a signature for arbitrarily large intervals. -/
theorem signatureBound {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (err : ℝ)
    (period : ∀ a < r, ((unitsUpTo r a).card : ℝ) ≤ (a:ℝ)*r.totient/r + err) (n : ℕ) :
    ((primeClass d r n).card : ℝ) ≤ (n:ℝ)/d*r.totient/r + err := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have bound (a q : ℕ) (ha : a < r) : ((unitsUpTo r (a+q*r)).card : ℝ) ≤
      ((a+q*r:ℕ):ℝ)*r.totient/r+err := by
    induction q with
    | zero => simpa using period a ha
    | succ q ih =>
      rw [Nat.succ_mul,← Nat.add_assoc a _ r,units_period]
      push_cast at *
      calc
        _ ≤ ((a:ℝ)+(q:ℝ)*r)*r.totient/r+err+r.totient := by linarith
        _ = _ := by field_simp; ring
  have m := bound ((n/d)%r) ((n/d)/r) (Nat.mod_lt _ hr)
  rw [Nat.mod_add_div' _ _] at m
  rw [primeClass_card hd]
  have a : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  exact m.trans (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a
    (Nat.cast_nonneg _)) hr'.le) le_rfl)

/-- A prime outside the signature scales its incidence exactly. -/
theorem signaturePrime {d r p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hpd : p.Coprime d) (hpr : r.Coprime p) (n : ℕ) :
    ((primeClass d r n).filter (fun v => p ∣ v)).card = (primeClass d r (n/p)).card := by
  have eq : (primeClass d r n).filter (fun v => p ∣ v) =
      (primeClass d r (n/p)).image (p*·) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hclass,⟨t,rfl⟩⟩ := mem_filter.mp hv
      obtain ⟨hn,hdt,hc⟩ := mem_filter.mp hclass
      obtain ⟨hpos,hu⟩ := mem_Icc.mp hn
      have ht : d ∣ t := hpd.symm.dvd_of_dvd_mul_left hdt
      obtain ⟨s,hs⟩ := ht
      have hp' : 0 < t := by
        by_contra! hh
        have : t=0 := by omega
        simp [this] at hpos
      refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp',?_⟩,⟨s,hs⟩,?_⟩,rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hu)
      · rw [hs,show p*(d*s)=d*(p*s) by ring,Nat.mul_div_cancel_left _ hd] at hc
        simpa [hs,Nat.mul_div_cancel_left _ hd] using (Nat.coprime_mul_iff_right.mp hc).2
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨hn,⟨s,hs⟩,hc⟩ := mem_filter.mp ht
      obtain ⟨hpos,hu⟩ := mem_Icc.mp hn
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hpos,?_⟩,?_,?_⟩,dvd_mul_right _ _⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hu
      · exact dvd_mul_of_dvd_right ⟨s,hs⟩ _
      · simp only [hs,Nat.mul_div_cancel_left _ hd] at hc
        simpa [hs,show p*(d*s)=d*(p*s) by ring,Nat.mul_div_cancel_left _ hd] using hpr.mul_right hc
  rw [eq,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

end

section
open Finset

/-- A squarefree divisor counts simultaneous prime incidences. -/
theorem product_dvd {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (v : ℕ) :
    (∏ p ∈ P,p) ∣ v ↔ ∀ p ∈ P, p ∣ v := by
  constructor
  · intro h p hP
    exact dvd_trans (dvd_prod_of_mem (fun z : ℕ => z) hP) h
  · exact Finset.prod_primes_dvd v (fun p h => (hp p h).prime)

/-- Expansion over subsets of the prime support bounds a finite Euler product moment. -/
theorem divisorMoment {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (n : ℕ) :
    ∑ v ∈ Icc 1 n, (∏ p ∈ P.filter (fun p => p ∣ v), (1+g p)) ≤
      (n:ℝ)*∏ p ∈ P, (1+g p/p) := by
  classical
  have expand (v : ℕ) :
      (∏ p ∈ P.filter (fun p => p ∣ v), (1+g p)) =
      ∑ s ∈ P.powerset, if (∏ p ∈ s,p) ∣ v then ∏ p ∈ s,g p else 0 := by
    rw [prod_one_add,← sum_filter]
    congr 1
    ext s
    simp only [mem_powerset,mem_filter]
    constructor
    · intro hs
      have sub : s ⊆ P := fun p h => (mem_filter.mp (hs h)).1
      exact ⟨sub,(product_dvd (fun p h => pr p (sub h)) v).mpr (fun p h => (mem_filter.mp (hs h)).2)⟩
    · rintro ⟨hs,h⟩ p hp
      exact mem_filter.mpr ⟨hs hp,((product_dvd (fun p h => pr p (hs h)) v).mp h) p hp⟩
  simp_rw [expand]
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro s hS
  let d := ∏ p ∈ s,p
  have prime (p) (h : p ∈ s) := pr p (mem_powerset.mp hS h)
  have hd : 0 < d := prod_pos (fun p h => (prime p h).pos)
  have hc : ((Icc 1 n).filter (fun z => d ∣ z)).card = n/d := by
    have eq : (Icc 1 n).filter (fun z => d ∣ z) = primeClass d 1 n := by ext z; simp [primeClass]
    rw [eq,primeClass_card hd]
    simp [unitsUpTo]
  have cast : (∏ p ∈ s,(p:ℝ)) = (d:ℝ) := by simp [d]
  have gr : 0 ≤ ∏ p ∈ s,g p := prod_nonneg (fun p h => hg p (mem_powerset.mp hS h))
  have hle : ((n/d : ℕ):ℝ) ≤ (n:ℝ)/d :=
    (le_div_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib,cast]
  change (((Icc 1 n).filter (fun z => d ∣ z)).card:ℝ) * _ ≤ _
  rw [hc]
  calc
    _ ≤ (n/d : ℝ)*(∏ p ∈ s,g p) := mul_le_mul_of_nonneg_right hle gr
    _ = _ := by ring

noncomputable def fourthCost (p : ℕ) : ℝ := ((p:ℝ)/(p-1))^4-1

theorem fourthCost_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ fourthCost p := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : (1:ℝ) ≤ p/(p-1:ℝ) := (one_le_div (by linarith)).mpr (by linarith)
  have h₂ := one_le_pow₀ h₁ (n := 4)
  dsimp [fourthCost]
  linarith

theorem fourthMoment (n : ℕ) :
    let P := (Icc 3 n).filter Nat.Prime
    ∑ v ∈ odds n, (density v.primeFactors)⁻¹^4 ≤
      (n:ℝ)*∏ p ∈ P, (1+fourthCost p/p) := by
  let P := (Icc 3 n).filter Nat.Prime
  have pr (p) (h : p ∈ P) := (mem_filter.mp h).2
  let F (v : ℕ) := ∏ p ∈ P.filter (fun p => p ∣ v), (1+fourthCost p)
  have eq (v : ℕ) (hv : v ∈ odds n) : (density v.primeFactors)⁻¹^4 = F v := by
    obtain ⟨hvr,hvo⟩ := mem_filter.mp hv
    obtain ⟨hvp,hvn⟩ := mem_Icc.mp hvr
    have he : v.primeFactors = P.filter (fun p => p ∣ v) := by
      ext p
      simp only [P,mem_filter,mem_Icc,Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hvp)]
      constructor
      · rintro ⟨hp,hd⟩
        have h₂ := hp.two_le
        have hne : p ≠ 2 := by rintro rfl; omega
        exact ⟨⟨⟨by omega,(Nat.le_of_dvd hvp hd).trans hvn⟩,hp⟩,hd⟩
      · rintro ⟨⟨_,hp⟩,hd⟩; exact ⟨hp,hd⟩
    dsimp only [density,F]
    rw [← he, ← prod_inv_distrib,← prod_pow]
    apply prod_congr rfl
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hx : 1-1/(p:ℝ)=((p:ℝ)-1)/p := by field_simp
    rw [hx,inv_div]
    simp [fourthCost]
  change _ ≤ (n:ℝ)*∏ p ∈ P, (1+fourthCost p/p)
  calc
    _ = ∑ v ∈ odds n,F v := sum_congr rfl eq
    _ ≤ ∑ v ∈ Icc 1 n,F v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun v _ _ => prod_nonneg (fun p hp => by have := fourthCost_nonneg (pr _ (mem_filter.mp hp).1); linarith))
    _ ≤ _ := divisorMoment pr fourthCost (fun p h => fourthCost_nonneg (pr p h)) n

noncomputable def rationalIncrement (p : ℕ) : ℚ := 1+(((p:ℚ)/(p-1))^4-1)/p
noncomputable def realIncrement (p : ℕ) : ℝ := 1+fourthCost p/p

theorem incrementCast (p : ℕ) : (rationalIncrement p:ℝ) = realIncrement p := by
  simp [rationalIncrement,realIncrement,fourthCost]

noncomputable def primeIncrement (p : ℕ) : ℚ := if p.Prime then rationalIncrement p else 1


noncomputable def mulNumerator (p : ℕ) := p*(p-1)^4+p^4-(p-1)^4
noncomputable def mulDenominator (p : ℕ) := p*(p-1)^4

theorem incrementNumerator {p : ℕ} (h : 3 ≤ p) :
    rationalIncrement p = (mulNumerator p:ℚ)/(mulDenominator p:ℚ) := by
  have h1 : 1 ≤ p := by omega
  have hp : (3:ℚ) ≤ p := by exact_mod_cast h
  have le : (p-1)^4 ≤ p*(p-1)^4+p^4 := by
    have hh := Nat.le_mul_of_pos_left ((p-1)^4) (by omega : 0 < p)
    omega
  simp only [rationalIncrement,mulNumerator,mulDenominator,Nat.cast_sub le,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h1,Nat.cast_one]
  field_simp [show (p:ℚ)-1 ≠ 0 by linarith, show (p:ℚ) ≠ 0 by linarith]
  ring

noncomputable def boundStep (p a : ℕ) : ℕ :=
  if p.minFac = p then (a*mulNumerator p + mulDenominator p - 1)/mulDenominator p else a

theorem boundStep_sound {p a : ℕ} (hp : 3 ≤ p) :
    (a:ℚ)*primeIncrement p ≤ (boundStep p a:ℚ) := by
  simp only [primeIncrement,boundStep]
  have prime : p.Prime ↔ p.minFac=p := Nat.prime_def_minFac.trans
    (and_iff_right (show 2 ≤ p by omega))
  by_cases pr : p.Prime
  · simp only [pr,prime.mp pr,if_true,incrementNumerator hp]
    have d : 0 < mulDenominator p := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hb := Nat.lt_div_mul_add (a := a*mulNumerator p+mulDenominator p-1) d
    have le : a*mulNumerator p ≤ ((a*mulNumerator p+mulDenominator p-1)/mulDenominator p)*mulDenominator p := by omega
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast d)]
    exact_mod_cast le
  · simp [pr,mt prime.mpr pr]

noncomputable def blockScan : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k+1, p, a => blockScan k (p+1) (boundStep p a)

theorem blockScan_sound (k p a : ℕ) (hp : 3 ≤ p) :
    (a:ℚ)*(Ico p (p+k)).prod primeIncrement ≤ (blockScan k p a:ℚ) := by
  induction k generalizing p a with
  | zero => simp [blockScan]
  | succ k ih =>
    have he : p+(k+1) = (p+1)+k := by omega
    have eq : Ico p ((p+1)+k) = insert p (Ico (p+1) ((p+1)+k)) := by
      ext z; simp only [mem_Ico,mem_insert]; omega
    rw [he,eq,prod_insert (by simp),← mul_assoc,blockScan]
    apply le_trans _ (ih (p+1) (boundStep p a) (by omega))
    apply mul_le_mul_of_nonneg_right (boundStep_sound hp)
    apply prod_nonneg
    intro i hi
    have hi' := (mem_Ico.mp hi).1
    by_cases pr : i.Prime
    · simp only [primeIncrement,pr,if_true,incrementNumerator (by omega : 3 ≤ i)]
      positivity
    · simp [primeIncrement,pr]

theorem blockScan_add (k t p a : ℕ) :
    blockScan (k+t) p a = blockScan t (p+k) (blockScan k p a) := by
  induction k generalizing p a with
  | zero => simp [blockScan]
  | succ k ih =>
    rw [Nat.succ_add,blockScan,blockScan,ih]
    congr 1
    omega

theorem scanNext {k t p a b c : ℕ} (h : blockScan k p a = b)
    (rest : blockScan t (p+k) b = c) : blockScan (k+t) p a = c := by
  rw [blockScan_add,h,rest]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem firstThousandMoment :
    ((Icc 3 1000).filter Nat.Prime).prod rationalIncrement ≤ 3922/1000 := by
  rw [← Ico_add_one_right_eq_Icc,prod_filter]
  change (Ico 3 1001).prod primeIncrement ≤ _
  have cert : blockScan 998 3 1000000 = 3921328 := by
    refine scanNext (k := 32) (t := 966) (b := 3823377) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 934) (b := 3875997) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 902) (b := 3894413) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 870) (b := 3902461) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 838) (b := 3907119) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 806) (b := 3910656) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 774) (b := 3912141) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 742) (b := 3914084) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 710) (b := 3915353) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 678) (b := 3916189) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 646) (b := 3916862) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 614) (b := 3917435) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 582) (b := 3917835) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 550) (b := 3918426) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 518) (b := 3918793) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 486) (b := 3919114) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 454) (b := 3919285) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 422) (b := 3919585) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 390) (b := 3919807) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 358) (b := 3920012) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 326) (b := 3920235) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 294) (b := 3920370) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 262) (b := 3920493) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 230) (b := 3920662) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 198) (b := 3920740) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 166) (b := 3920884) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 134) (b := 3920995) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 102) (b := 3921078) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 70) (b := 3921155) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 38) (b := 3921227) (by decide +kernel) ?_
    refine scanNext (k := 32) (t := 6) (b := 3921312) (by decide +kernel) ?_
    decide +kernel
  have hh := blockScan_sound 998 3 1000000 (by decide)
  rw [cert] at hh
  change (1000000:ℚ)*(Ico 3 1001).prod primeIncrement ≤ 3921328 at hh
  linarith


theorem incrementTail {k : ℕ} (hk : 1000 ≤ k) :
    (1-5/(k:ℝ))*realIncrement (k+1) ≤ 1-5/((k:ℝ)+1) := by
  let p := (k:ℝ)+1
  have k0 : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have p0 : 0 < p := by dsimp [p]; linarith
  have one : 1/p ≤ 1/1000 := by apply one_div_le_one_div_of_le (by norm_num); dsimp [p]; linarith
  have h := fourth_moment_tail (by positivity : 0 ≤ 1/p) one
  have id1 : 1/(1-1/p)^4 = (p/(p-1))^4 := by
    rw [← one_div_pow]
    congr 1
    field_simp
  have cb : realIncrement (k+1) ≤ 1+5/p^2 := by
    rw [id1] at h
    dsimp only [realIncrement,fourthCost]
    push_cast
    change 1+((p/(p-1))^4-1)/p ≤ 1+5/p^2
    have hh := div_le_div_of_nonneg_right h p0.le
    rw [show 5*(1/p)/p=5/p^2 by ring] at hh
    linarith
  calc
    _ ≤ (1-5/(k:ℝ))*(1+5/p^2) := mul_le_mul_of_nonneg_left cb (by
      have h5 : 5/(k:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith)
    _ ≤ _ := by
      dsimp [p]
      field_simp
      nlinarith

noncomputable def momentProduct (n : ℕ) := ((Icc 3 n).filter Nat.Prime).prod realIncrement

theorem momentProductBound {n : ℕ} (hn : 1000 ≤ n) :
    momentProduct n ≤ 3942/1000*(1-5/(n:ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : momentProduct 1000 ≤ (3922:ℝ)/1000 := by
      have h := firstThousandMoment
      unfold momentProduct
      simp_rw [← incrementCast]
      have hc := (Rat.cast_le (K := ℝ)).2 h
      push_cast at hc
      simpa only [Rat.cast_prod] using hc
    norm_num at *
    linarith
  | succ k hk ih =>
    have eq : Icc 3 (k+1) = insert (k+1) (Icc 3 k) := by
      ext v
      simp only [mem_Icc,mem_insert]
      omega
    have ne : k+1 ∉ (Icc 3 k).filter Nat.Prime := by simp
    by_cases prime : Nat.Prime (k+1)
    · simp only [momentProduct,eq,filter_insert,prime,if_true,prod_insert ne]
      change realIncrement (k+1)*momentProduct k ≤ _
      have inc : 0 ≤ realIncrement (k+1) := by
        unfold realIncrement
        have h := fourthCost_nonneg prime
        positivity
      push_cast
      calc
        _ ≤ realIncrement (k+1)*(3942/1000*(1-5/(k:ℝ))) := mul_le_mul_of_nonneg_left ih inc
        _ = 3942/1000*((1-5/(k:ℝ))*realIncrement (k+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (incrementTail hk) (by norm_num)
    · simp only [momentProduct,eq,filter_insert,prime,if_false]
      change momentProduct k ≤ _
      refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      push_cast
      gcongr
      linarith

theorem uniformFourth {n : ℕ} (hn : 1000 ≤ n) :
    ∑ v ∈ odds n, (density v.primeFactors)⁻¹^4 ≤ (n:ℝ)*(3942/1000) := by
  refine (fourthMoment n).trans (mul_le_mul_of_nonneg_left ((momentProductBound hn).trans ?_) (by positivity))
  have h0 : 0 ≤ 5/(n:ℝ) := by positivity
  linarith

structure MassRow where
  num : ℕ
  den : ℕ
  cap : ℕ
  moment : ℕ

inductive MassTree where
  | leaf (r : MassRow)
  | branch (r : MassRow) (l h : MassTree)

noncomputable def scale : ℕ := 100000000

noncomputable def rowUpper (r : MassRow) (u : ℕ) : ℕ :=
  let k := scale*r.num
  let cost := k-u*r.den
  if cost=0 then r.cap else min r.cap ((r.moment*k+cost-1)/cost)

/-- A mass cap and a first moment give an upper bound at a grid point. The mass,
    cap and moment all use the same integer scale. -/
theorem rowUpper_sound (r : MassRow) (u : ℕ) {mass : ℝ}
    (hc : mass ≤ (r.cap:ℝ)) (hm : u*r.den < scale*r.num →
      mass * ((scale*r.num-u*r.den : ℕ):ℝ) ≤ (r.moment:ℝ) * (scale*r.num:ℕ)) :
    mass ≤ (rowUpper r u:ℝ) := by
  simp only [rowUpper]
  split_ifs with z
  · exact hc
  · rw [Nat.cast_min,le_min_iff]
    refine ⟨hc,?_⟩
    let k := scale*r.num
    let d := k-u*r.den
    have dpos : 0 < d := by omega
    let q := (r.moment*k+d-1)/d
    have natbound : r.moment*k ≤ q*d := by
      have hb := Nat.lt_div_mul_add (a := r.moment*k+d-1) dpos
      change r.moment*k+d-1 < q*d+d at hb
      omega
    have hh := hm (by omega)
    change mass*(d:ℝ) ≤ (r.moment:ℝ)*(k:ℝ) at hh
    have le : (r.moment:ℝ)*(k:ℝ) ≤ (q:ℝ)*(d:ℝ) := by exact_mod_cast natbound
    exact le_of_mul_le_mul_right (hh.trans le) (by exact_mod_cast dpos : 0 < (d:ℝ))

noncomputable def upperTree (u : ℕ) : MassTree → ℕ
  | .leaf r => rowUpper r u
  | .branch r l h => min (rowUpper r u) (upperTree u l + upperTree u h)
noncomputable def forest : List MassTree :=
  [(.branch ⟨24839,25000,45752143,1493189⟩
      (.branch ⟨99407,100000,41621429,1042507⟩
      (.branch ⟨12431,12500,38450325,761210⟩
      (.leaf ⟨99669,100000,36241042,631610⟩)
      (.leaf ⟨49724,53125,2345254,103040⟩))
      (.branch ⟨298221,325000,3259791,110561⟩
      (.leaf ⟨149139,162500,3104803,119647⟩)
      (.leaf ⟨596442,690625,251035,52778⟩)))
      (.branch ⟨24839,27500,4193702,133126⟩
      (.branch ⟨99389,110000,3898032,120881⟩
      (.leaf ⟨6213,6875,3706878,128481⟩)
      (.leaf ⟨99389,116875,287525,52422⟩))
      (.branch ⟨74517,89375,357538,37970⟩
      (.leaf ⟨59619,71500,361506,52504⟩)
      (.leaf ⟨1192272,1519375,56662,30372⟩)))),
   (.branch ⟨94051,150000,22888572,750109⟩
      (.branch ⟨19313,30000,20828247,528317⟩
      (.branch ⟨98207,150000,19256844,398403⟩
      (.leaf ⟨98897,150000,18163584,340791⟩)
      (.leaf ⟨98207,159375,1204308,76169⟩))
      (.branch ⟨19313,32500,1647428,69542⟩
      (.leaf ⟨48777,81250,1588966,88189⟩)
      (.leaf ⟨77252,138125,143050,40290⟩)))
      (.branch ⟨94051,165000,2109351,77359⟩
      (.branch ⟨2903,5000,1974016,80950⟩
      (.leaf ⟨24253,41250,1879391,84037⟩)
      (.leaf ⟨5806,10625,168763,46043⟩))
      (.branch ⟨94051,178750,191269,29596⟩
      (.leaf ⟨94243,178750,199136,40806⟩)
      (.leaf ⟨752408,1519375,40831,25123⟩)))),
   (.branch ⟨48663,62500,11457143,390045⟩
      (.branch ⟨98583,125000,10442858,292761⟩
      (.branch ⟨9921,12500,9660715,228634⟩
      (.leaf ⟨19847,25000,9136154,215478⟩)
      (.leaf ⟨39684,53125,634447,63874⟩))
      (.branch ⟨295749,406250,852448,59454⟩
      (.leaf ⟨148482,203125,825757,69107⟩)
      (.leaf ⟨139176,203125,100259,43004⟩)))
      (.branch ⟨48663,68750,1067533,50818⟩
      (.branch ⟨98271,137500,1000800,52422⟩
      (.leaf ⟨49383,68750,971454,67442⟩)
      (.leaf ⟨393084,584375,98173,33999⟩))
      (.branch ⟨291978,446875,108492,25792⟩
      (.leaf ⟨292926,446875,122698,38810⟩)
      (.leaf ⟨4671648,7596875,33273,22787⟩)))),
   (.branch ⟨36879,43750,7642381,264939⟩
      (.branch ⟨297363,350000,6966559,200036⟩
      (.branch ⟨18621,21875,6456894,166973⟩
      (.leaf ⟨149001,175000,6128640,174297⟩)
      (.leaf ⟨297936,371875,439382,55669⟩))
      (.branch ⟨892089,1137500,572953,43651⟩
      (.leaf ⟨178713,227500,576014,66398⟩)
      (.leaf ⟨3568356,4834375,71493,32372⟩)))
      (.branch ⟨36879,48125,715975,37917⟩
      (.branch ⟨37098,48125,683977,49325⟩
      (.leaf ⟨148851,192500,681978,72319⟩)
      (.leaf ⟨593568,818125,82225,36010⟩))
      (.branch ⟨442548,625625,76614,20859⟩
      (.leaf ⟨126693,178750,91225,33373⟩)
      (.leaf ⟨7080768,10635625,26468,18600⟩)))),
   (.branch ⟨91663,187500,5735715,200470⟩
      (.branch ⟨18449,37500,5230195,152690⟩
      (.branch ⟨46327,93750,4854796,133337⟩
      (.leaf ⟨23224,46875,4598539,130111⟩)
      (.leaf ⟨370616,796875,341662,51262⟩))
      (.branch ⟨18449,40625,434991,37072⟩
      (.leaf ⟨92351,203125,433200,50571⟩)
      (.leaf ⟨295184,690625,58896,28465⟩)))
      (.branch ⟨8333,18750,540910,31891⟩
      (.branch ⟨6133,13750,517158,40356⟩
      (.leaf ⟨2791,6250,509766,52669⟩)
      (.leaf ⟨49064,116875,65845,30316⟩))
      (.branch ⟨1282,3125,61389,18984⟩
      (.leaf ⟨1282,3125,75425,30586⟩)
      (.leaf ⟨587168,1519375,23780,17073⟩)))),
   (.branch ⟨4639,8750,3829524,139663⟩
      (.branch ⟨93281,175000,3499568,113859⟩
      (.branch ⟨93633,175000,3250825,101276⟩
      (.leaf ⟨6761,12500,3096004,111023⟩)
      (.leaf ⟨187266,371875,242069,45553⟩))
      (.branch ⟨279843,568750,302764,35635⟩
      (.leaf ⟨140058,284375,320249,58737⟩)
      (.leaf ⟨2238744,4834375,52035,29133⟩)))
      (.branch ⟨4639,9625,366321,26597⟩
      (.branch ⟨2659,5500,353527,34397⟩
      (.leaf ⟨8469,17500,353840,46259⟩)
      (.leaf ⟨10636,23375,52651,27174⟩))
      (.branch ⟨55668,125125,46641,17538⟩
      (.leaf ⟨55668,125125,61544,29347⟩)
      (.leaf ⟨651072,1519375,21568,15927⟩)))),
   (.branch ⟨71283,109375,1921429,76909⟩
      (.branch ⟨71538,109375,1760390,67068⟩
      (.branch ⟨290769,437500,1642283,65311⟩
      (.leaf ⟨73356,109375,1574422,76785⟩)
      (.leaf ⟨1163076,1859375,137905,36208⟩))
      (.branch ⟨858456,1421875,161989,26896⟩
      (.leaf ⟨862137,1421875,173048,39666⟩)
      (.leaf ⟨13735296,24171875,36624,23002⟩)))
      (.branch ⟨142566,240625,189827,19529⟩
      (.branch ⟨285711,481250,190610,29048⟩
      (.leaf ⟨285903,481250,201570,42756⟩)
      (.leaf ⟨2285688,4090625,40172,24600⟩))
      (.branch ⟨1710792,3128125,29987,14465⟩
      (.leaf ⟨1710792,3128125,42929,24343⟩)
      (.leaf ⟨28202688,53178125,17451,13265⟩)))),
   (.branch ⟨73249,218750,964881,42448⟩
      (.branch ⟨16973,43750,888529,41028⟩
      (.branch ⟨45229,109375,839411,47994⟩
      (.leaf ⟨91069,218750,816505,61424⟩)
      (.leaf ⟨723664,1859375,87222,32617⟩))
      (.branch ⟨101838,284375,89328,20545⟩
      (.leaf ⟨520626,1421875,103191,33067⟩)
      (.leaf ⟨1629408,4834375,26645,18127⟩)))
      (.branch ⟨6659,21875,99081,13620⟩
      (.branch ⟨81184,240625,102998,21070⟩
      (.leaf ⟨83603,240625,114586,32329⟩)
      (.leaf ⟨1298944,4090625,27779,18416⟩))
      (.branch ⟨79908,284375,19161,10789⟩
      (.leaf ⟨79908,284375,29798,18797⟩)
      (.leaf ⟨1634496,4834375,12892,9946⟩))))]

noncomputable def upperGrid (u : ℕ) := (forest.map (upperTree u)).sum

noncomputable def fullGridPoint (i : ℕ) :=
  let num := 24000*1000+7*1000+48000*(i+1)
  Nat.sqrt (num*scale^2/(48000*1000)) + 1

noncomputable def evenCell (i : ℕ) : Bool := decide
  (8000 * upperGrid ((i+1)*(scale/1000)) * 1000000 < 7999*i^2*scale)

noncomputable def fullCell (i : ℕ) : Bool :=
  let t := fullGridPoint i
  decide ((24000*1000+7*1000+48000*(i+1))*scale^2 ≤ t^2*(48000*1000) ∧
    3000*(8000 * upperGrid t + 3*scale) < (1430+6*i)*7999*scale)

/- All upper corners of the even-connector grid pass the integer dual test. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem evenGridVerified {i : ℕ} (ha : 191 ≤ i) (hb : i < 900) : evenCell i = true := by
  apply cellsAll evenCell 191 709 _ ha (by omega)
  refine cellsAppend (a := 16) (b := 693) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 677) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 661) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 645) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 629) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 613) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 597) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 581) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 565) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 549) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 533) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 517) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 501) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 485) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 469) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 453) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 437) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 421) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 405) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 389) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 373) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 357) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 341) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 325) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 309) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 293) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 277) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 261) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 245) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 229) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 213) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 197) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 181) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 165) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 149) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 133) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 117) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 101) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 85) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 69) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 53) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 37) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 21) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 5) (by decide +kernel) ?_
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem fullGridVerified {i : ℕ} (hb : i < 167) : fullCell i = true := by
  apply cellsAll fullCell 0 167 _ (Nat.zero_le i) hb
  refine cellsAppend (a := 16) (b := 151) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 135) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 119) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 103) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 87) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 71) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 55) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 39) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 23) (by decide +kernel) ?_
  refine cellsAppend (a := 16) (b := 7) (by decide +kernel) ?_
  decide +kernel

theorem productExchange (P W : Finset ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ p, 0 ≤ f p) (hc : 0 ≤ c)
    (lo : ∀ p ∈ W \ P, f p ≤ c) (hi : ∀ p ∈ P \ W, c ≤ f p)
    (hpow : (P.card ≤ W.card ∧ c ≤ 1) ∨ (W.card ≤ P.card ∧ 1 ≤ c)) :
    W.prod f ≤ P.prod f := by
  have a : W \ (W ∩ P) = W \ P := by ext p; simp
  have b : P \ (W ∩ P) = P \ W := by ext p; simp
  have e := card_sdiff_add_card_inter P W
  have e' := card_sdiff_add_card_inter W P
  rw [inter_comm W P] at e'
  have powle : c^(W \ P).card ≤ c^(P \ W).card := by
    rcases hpow with h|h
    · exact pow_le_pow_of_le_one hc h.2 (by omega)
    · exact pow_le_pow_right₀ h.2 (by omega)
  have left : (W \ P).prod f ≤ c^(W \ P).card := by
    rw [← prod_const]
    exact prod_le_prod (fun i _ => hf i) lo
  have right : c^(P \ W).card ≤ (P \ W).prod f := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => hc) hi
  rw [← prod_sdiff (s₁ := W ∩ P) (s₂ := W) inter_subset_left,
      ← prod_sdiff (s₁ := W ∩ P) (s₂ := P) inter_subset_right, a, b]
  exact mul_le_mul_of_nonneg_right (left.trans (powle.trans right)) (prod_nonneg (fun i _ => hf i))

noncomputable def primeUnit (p : ℕ) : ℝ := 1-1/(p:ℝ)
noncomputable def primeGain (p : ℕ) : ℝ := (p:ℝ)*(primeUnit p)^2/4

theorem primeUnit_nonneg (p : ℕ) : 0 ≤ primeUnit p := by
  cases p with
  | zero => simp [primeUnit]
  | succ p =>
    have h : (1:ℝ) ≤ (p+1:ℕ) := by exact_mod_cast Nat.succ_pos p
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h)

theorem primeUnit_mono {p q : ℕ} (hp : 0 < p) (h : p ≤ q) : primeUnit p ≤ primeUnit q := by
  exact sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast h)) 1

theorem primeGain_mono {p q : ℕ} (hp : 0 < p) (h : p ≤ q) : primeGain p ≤ primeGain q := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_left₀ (primeUnit_nonneg p)
    (primeUnit_mono hp h) 2) (sq_nonneg _) (Nat.cast_nonneg _)

theorem radDensity (P : Finset ℕ) :
    P.prod primeGain * 4^P.card = (↑(P.prod id):ℝ)*(density P)^2 := by
  change (∏ p ∈ P, (p:ℝ)*(1-1/(p:ℝ))^2/4)*4^P.card = _
  rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_pow]
  simp [density]

/-- A bound for a small number of prime factors uses the interval size alone. -/
theorem adjustmentSmall (P W : Finset ℕ) {t x : ℕ} {g : ℝ}
    (hw : ∀ p ∈ W \ P, 0 < p ∧ p ≤ t) (hp : ∀ p ∈ P \ W, t ≤ p)
    (ht : 0 < t) (hs : P.card ≤ W.card) (hg : 0 ≤ g)
    (check : (4:ℝ)^W.card ≤ g*(2*x)*(density W)^2) :
    (4:ℝ)^P.card ≤ g*(2*x)*(density P)^2 := by
  have hu : density W ≤ density P := productExchange P W primeUnit (primeUnit t)
    primeUnit_nonneg (primeUnit_nonneg t) (fun p h => primeUnit_mono (hw p h).1 (hw p h).2)
    (fun p h => primeUnit_mono ht (hp p h)) (Or.inl ⟨hs,by dsimp [primeUnit]; linarith [show (0:ℝ) ≤ 1/t by positivity]⟩)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hs).trans
    (check.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prod_nonneg
      (fun p _ => primeUnit_nonneg p) : 0 ≤ density W) hu 2) (by positivity)))

/-- Past the primorial crossing, the radical pays for the loss in capacity. -/
theorem adjustmentLarge (P W : Finset ℕ) {t x : ℕ} {g : ℝ}
    (hw : ∀ p ∈ W \ P, 0 < p ∧ p ≤ t) (hp : ∀ p ∈ P \ W, t ≤ p)
    (ht : 0 < t) (hs : W.card ≤ P.card) (hg : 0 ≤ g) (htg : 1 ≤ primeGain t)
    (hcut : 1 < W.prod id) (hx : P.prod id ≤ 2*x+1)
    (check : ((W.prod id:ℕ):ℝ) ≤ g*(((W.prod id:ℕ):ℝ)-1)*W.prod primeGain) :
    (4:ℝ)^P.card ≤ g*(2*x)*(density P)^2 := by
  have hwf := productExchange P W (fun p : ℕ => (p:ℝ)) (t:ℝ)
    Nat.cast_nonneg (Nat.cast_nonneg _) (fun p h => by exact_mod_cast (hw p h).2)
    (fun p h => by exact_mod_cast hp p h) (Or.inr ⟨hs,by exact_mod_cast ht⟩)
  have rd : ((W.prod id:ℕ):ℝ) ≤ ((P.prod id:ℕ):ℝ) := by simpa using hwf
  have gn (p : ℕ) : 0 ≤ primeGain p := by unfold primeGain; positivity
  have ge := productExchange P W primeGain (primeGain t) gn (gn t)
    (fun p h => primeGain_mono (hw p h).1 (hw p h).2)
    (fun p h => primeGain_mono ht (hp p h)) (Or.inr ⟨hs,htg⟩)
  have wpos : (1:ℝ) < ((W.prod id:ℕ):ℝ) := by exact_mod_cast hcut
  have ppos : 0 < ((P.prod id:ℕ):ℝ) := by linarith
  have hcast : ((P.prod id:ℕ):ℝ) ≤ 2*(x:ℝ)+1 := by exact_mod_cast hx
  have up : ((W.prod id:ℕ):ℝ) ≤ g*(((W.prod id:ℕ):ℝ)-1)*P.prod primeGain := check.trans
    (mul_le_mul_of_nonneg_left ge (mul_nonneg hg (by linarith)))
  have hbig : 1 ≤ g*P.prod primeGain := by
    by_contra! h
    nlinarith only [up,mul_lt_mul_of_pos_right h (sub_pos.mpr wpos)]
  have up' : ((P.prod id:ℕ):ℝ) ≤ g*(2*x)*P.prod primeGain := by
    nlinarith only [up, mul_nonneg (sub_nonneg.mpr rd) (sub_nonneg.mpr hbig),
      mul_nonneg (sub_nonneg.mpr hcast) (le_trans zero_le_one hbig)]
  have e := radDensity P
  apply le_of_mul_le_mul_left (a := ((P.prod id:ℕ):ℝ)) _ ppos
  calc
    _ ≤ (g*(2*x)*P.prod primeGain)*(4:ℝ)^P.card := mul_le_mul_of_nonneg_right up' (by positivity)
    _ = _ := by rw [mul_assoc (g*(2*x)),e]; ring

theorem globalAdjustment {n x v : ℕ} (hn : 8000 ≤ n) (hx : n/2 ≤ x) (hv : v ∈ odds n) :
    (4:ℝ)^v.primeFactors.card ≤ (1-(73249/100000:ℝ)^2)*(2*x)*(density v.primeFactors)^2 := by
  let P := v.primeFactors
  let A : Finset ℕ := {3,5,7,11}
  let B : Finset ℕ := {3,5,7,11,13}
  let g : ℝ := 1-(73249/100000:ℝ)^2
  have gx : 0 ≤ g := by norm_num [g]
  obtain ⟨hvr,odd⟩ := mem_filter.mp hv
  obtain ⟨vpos,vn⟩ := mem_Icc.mp hvr
  have oddPrime {p : ℕ} (h : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h' := (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt vpos)).mp h
    exact ⟨h'.1,by rintro rfl; have := Nat.mod_eq_zero_of_dvd h'.2; omega⟩
  have boundX : (7999:ℝ) ≤ 2*(x:ℝ) := by exact_mod_cast (show 7999 ≤ 2*x by omega)
  by_cases size : P.card ≤ 4
  · refine adjustmentSmall P A (t := 11) (g := g) ?_ ?_ (by decide) (by simpa [A] using size) gx ?_
    · intro p h
      have := (mem_sdiff.mp h).1
      simp only [A, mem_insert, mem_singleton] at this
      omega
    · intro p h
      obtain ⟨inP,out⟩ := mem_sdiff.mp h
      obtain ⟨pr,odd'⟩ := oddPrime inP
      by_contra! lt
      interval_cases p <;> norm_num [A] at *
    · have c : (4:ℝ)^A.card ≤ g*7999*(density A)^2 := by
        norm_num [A,density,g]
      exact c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left boundX gx) (sq_nonneg _))
  · have rad : P.prod id ≤ v :=
      Nat.le_of_dvd vpos (Finset.prod_primes_dvd v (fun p h => (oddPrime h).1.prime)
        (fun p h => Nat.dvd_of_mem_primeFactors h))
    refine adjustmentLarge P B (t := 13) (g := g) ?_ ?_ (by decide) (by simp [B]; omega) gx
      (by norm_num [primeGain,primeUnit]) (by decide) (by omega) ?_
    · intro p h
      have := (mem_sdiff.mp h).1
      simp only [B,mem_insert,mem_singleton] at this
      omega
    · intro p h
      obtain ⟨inP,out⟩ := mem_sdiff.mp h
      obtain ⟨pr,odd'⟩ := oddPrime inP
      by_contra! lt
      interval_cases p <;> norm_num [B] at *
    · norm_num [B,g,primeGain,primeUnit]

theorem capacityFloor {n x v : ℕ} (hn : 8000 ≤ n) (hx : n/2 ≤ x) (hv : v ∈ odds n) :
    (x:ℝ)*(73249/100000:ℝ)^2*(density v.primeFactors)^2 ≤ capacity x v := by
  unfold capacity
  linarith [globalAdjustment hn hx hv]

theorem noZeroCapacity {n : ℕ} (hn : 8000 ≤ n) :
    (lowCapacity n (n/2) 0).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  obtain ⟨hv,cap⟩ := mem_filter.mp h
  have lo := capacityFloor hn (le_refl (n/2)) hv
  have dx : 0 < density v.primeFactors := by
    apply prod_pos
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hz : 0 < (p:ℝ) := by linarith
    exact sub_pos.mpr ((div_lt_one hz).mpr (by linarith))
  have q : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  exact (not_lt_of_ge cap) (by push_cast; exact lt_of_lt_of_le (by positivity) lo)

theorem lowRanks {n y : ℕ} (hn : 8000 ≤ n) (hy : 0 < y)
    (hcut : 1000000*y ≤ 36481*(n/2)) : (lowCapacity n (n/2) y).card < y := by
  let q : ℝ := ((n/2:ℕ):ℝ)
  let c : ℝ := 73249/100000
  let L := lowCapacity n (n/2) y
  have hq : 4000 ≤ q := by dsimp only [q]; exact_mod_cast (show 4000 ≤ n/2 by omega)
  have qpos : 0 < q := by linarith
  have ypos : 0 < (y:ℝ) := by exact_mod_cast hy
  have cp : 0 < c := by norm_num [c]
  have w (v : ℕ) (hv : v ∈ L) :
      q^2*c^4 ≤ (y:ℝ)^2*(density v.primeFactors)⁻¹^4 := by
    obtain ⟨ho,le⟩ := mem_filter.mp hv
    have cap := (capacityFloor hn (le_refl (n/2)) ho).trans le
    let d := density v.primeFactors
    have hd : 0 < d := by
      apply prod_pos
      intro p h
      have hh : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    change q*c^2*d^2 ≤ (y:ℝ) at cap
    change q^2*c^4 ≤ (y:ℝ)^2*d⁻¹^4
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hd 4)]
    calc
      _ = (q*c^2*d^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) cap 2
  have sm := sum_le_sum w
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at sm
  have mono : ∑ v ∈ L, (density v.primeFactors)⁻¹^4 ≤
      ∑ v ∈ odds n, (density v.primeFactors)⁻¹^4 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by positivity)
  have tot := sm.trans (mul_le_mul_of_nonneg_left (mono.trans (uniformFourth (by omega))) (sq_nonneg _))
  by_contra! fail
  have low : (y:ℝ) ≤ L.card := by exact_mod_cast fail
  have tot' := (mul_le_mul_of_nonneg_right low (show 0 ≤ q^2*c^4 by positivity)).trans tot
  have yc : (y:ℝ) ≤ 36481/1000000*q := by
    have hh : (1000000:ℝ)*y ≤ 36481*q := by dsimp only [q]; exact_mod_cast hcut
    linarith
  have nc : (n:ℝ) ≤ 8001/4000*q := by
    have hh : (n:ℝ) ≤ 2*q+1 := by dsimp only [q]; exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    linarith
  have yn := mul_le_mul yc nc (Nat.cast_nonneg _) (show 0 ≤ 36481/1000000*q by positivity)
  have lowerEstimate : q^2*c^4 ≤ (y:ℝ)*n*(3942/1000) := by
    apply le_of_mul_le_mul_left (a := (y:ℝ)) _ ypos
    linarith only [tot']
  have under := mul_le_mul_of_nonneg_right yn (by norm_num : (0:ℝ) ≤ 3942/1000)
  dsimp only [c] at lowerEstimate
  nlinarith only [lowerEstimate,under,sq_pos_of_pos qpos]

noncomputable def massBound (n x : ℕ) : Prop := ∀ y u : ℕ, y*scale^2 ≤ x*u^2 →
    2*scale*(lowCapacity n x y).card ≤ n*upperGrid u

theorem normalizedMass {n x y u : ℕ} (hn : 8000 ≤ n) (bound : massBound n x)
    (cut : y*scale^2 ≤ x*u^2) :
    7999*scale*(lowCapacity n x y).card ≤ (n/2)*8000*upperGrid u := by
  have rn : 7999*n ≤ 16000*(n/2) := by omega
  have h := Nat.mul_le_mul_left 7999 (bound y u cut)
  have g := Nat.mul_le_mul_right (upperGrid u) rn
  nlinarith only [h,g]

theorem evenGridRank {n y : ℕ} (hn : 8000 ≤ n) (bound : massBound n (n/2))
    (hy : 0 < y) (hY : y ≤ 81*(n/2)/100) :
    (lowCapacity n (n/2) y).card < y := by
  by_cases small : 1000000*y ≤ 36481*(n/2)
  · exact lowRanks hn hy small
  let q := n/2
  let d := 1000000*y/q
  let r := d.sqrt
  have qpos : 0 < q := by dsimp [q]; omega
  have divLo : d*q ≤ 1000000*y := Nat.div_mul_le_self _ _
  have divHi : 1000000*y < (d+1)*q := by have h := Nat.lt_div_mul_add (a := 1000000*y) qpos; simpa only [Nat.add_mul,Nat.one_mul] using h
  have sLo : r*r ≤ d := Nat.sqrt_le _
  have sHi : d < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have small' : 36481*q < 1000000*y := Nat.lt_of_not_ge small
  have rlo : 191 ≤ r := by
    by_contra! hh
    have e := Nat.mul_le_mul (show r+1 ≤ 191 by omega) (show r+1 ≤ 191 by omega)
    have hh' : d+1 ≤ 36481 := by omega
    exact (not_lt_of_ge (Nat.mul_le_mul_right q hh')) (small'.trans divHi)
  have ycap : 1000000*y ≤ 810000*q := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mp hY
    change y*100 ≤ 81*q at hh
    omega
  let i := min r 899
  have il : 191 ≤ i := le_min rlo (by decide)
  have iu : i < 900 := (min_le_right _ _).trans_lt (by decide)
  have lower : i^2*q ≤ 1000000*y := by
    have h := Nat.mul_le_mul (min_le_left r 899) (min_le_left r 899)
    exact (Nat.mul_le_mul_right q (by simpa only [pow_two] using h.trans sLo)).trans divLo
  have upper : 1000000*y ≤ (i+1)^2*q := by
    by_cases e : r ≤ 899
    · rw [show i=r from min_eq_left e,pow_two]
      exact divHi.le.trans (Nat.mul_le_mul_right q sHi)
    · simpa [i,min_eq_right (by omega : 899 ≤ r)] using ycap
  let u := (i+1)*(scale/1000)
  have cut : y*scale^2 ≤ q*u^2 := by
    dsimp [u,scale]
    nlinarith only [upper]
  have mass := normalizedMass hn bound cut
  have cell := of_decide_eq_true (evenGridVerified il iu)
  change 8000*upperGrid u*1000000 < 7999*i^2*scale at cell
  have h := Nat.mul_lt_mul_of_pos_left cell qpos
  have lo := Nat.mul_le_mul_right (7999*scale) lower
  change 7999*scale*(lowCapacity n (n/2) y).card ≤ q*8000*upperGrid u at mass
  dsimp only [scale] at mass h lo
  nlinarith only [mass,h,lo]

theorem fullGridRank {n j : ℕ} (hn : 8000 ≤ n) (bound : massBound n n)
    (hj : 0 < j) (hjm : j ≤ n/6) :
    (lowCapacity n n (n-threshold n+n/6+j-1)).card ≤ 81*(n/2)/100+1-n/6+j-2 := by
  let i := 1000*(j-1)/n
  let t := fullGridPoint i
  let y := n-threshold n+n/6+j-1
  let q := n/2
  let Y := 81*q/100
  let m := n/6
  have npos : 0 < n := by omega
  have qp : 0 < q := by dsimp [q]; omega
  have qi : 2*q ≤ n := by dsimp [q]; omega
  have il : i*n ≤ 1000*(j-1) := Nat.div_mul_le_self _ _
  have iu : 1000*(j-1) < (i+1)*n := by have h := Nat.lt_div_mul_add (a := 1000*(j-1)) npos; simpa only [Nat.add_mul,Nat.one_mul] using h
  have hi : i < 167 := by
    by_contra! hh
    have h := Nat.mul_le_mul_right n hh
    omega
  obtain ⟨corner,cell⟩ := of_decide_eq_true (fullGridVerified hi)
  let a := 24000*1000+7*1000+48000*(i+1)
  change a*scale^2 ≤ t^2*(48000*1000) at corner
  change 3000*(8000*upperGrid t+3*scale) < (1430+6*i)*7999*scale at cell
  have ya : 6*y ≤ 3*n+7+6*(j-1) := by dsimp [y,threshold]; omega
  have ub : y*(48000*1000) ≤ n*a := by dsimp only [a]; nlinarith only [ya,iu,hn]
  have cut : y*scale^2 ≤ n*t^2 := by
    have h := Nat.mul_le_mul_right (scale^2) ub
    have g := Nat.mul_le_mul_left n corner
    nlinarith only [h,g]
  have mass := normalizedMass hn bound cut
  change 7999*scale*(lowCapacity n n y).card ≤ q*8000*upperGrid t at mass
  have hh := Nat.mul_lt_mul_of_pos_left cell qp
  have cc := (Nat.mul_le_mul_left i qi).trans il
  have hfloor : 81*q < 100*(Y+1) := by dsimp [Y]; omega
  have hm : 3*m ≤ q := by dsimp [q,m]; omega
  have hj' : j-1+1=j := by omega
  have q4 : 4000 ≤ q := by dsimp [q]; omega
  have budget : Y+1-m+j-2+1+m = Y+j := by omega
  change (lowCapacity n n y).card ≤ Y+1-m+j-2
  dsimp only [scale] at mass hh
  nlinarith only [mass,hh,cc,hfloor,hm,hj',q4,budget]

theorem allFromMass (h : ∀ n, 8000 ≤ n → massBound n (n/2) ∧ massBound n n) :
    type_of% @Erdos883.erdos_883.parts.i := by
  apply allFromTail
  intro n hn
  exact ⟨81*(n/2)/100,by omega,noZeroCapacity hn,
    fun _ hy hY => evenGridRank hn (h n hn).1 hy hY,
    fun _ hj hjm => fullGridRank hn (h n hn).2 hj hjm⟩

noncomputable def liability (cut v : ℕ) : ℝ :=
  ∑ p ∈ v.primeFactors.filter (cut < ·), 1/(p:ℝ)

theorem classMultipleBound {d r p n : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hpd : p.Coprime d) (hpr : r.Coprime p) :
    (((primeClass d r n).filter (fun v => p ∣ v)).card:ℝ) ≤ (n:ℝ)/(d*p) := by
  rw [signaturePrime hd hp hpd hpr,primeClass_card hd]
  have h := card_le_card (filter_subset (fun v => r.Coprime v) (Icc 1 (n/p/d)))
  have h' : (unitsUpTo r (n/p/d)).card ≤ n/p/d := by simpa [unitsUpTo] using h
  apply le_trans (by exact_mod_cast h' : ((unitsUpTo r (n/p/d)).card:ℝ) ≤ (n/p/d:ℕ)) _
  rw [Nat.div_div_eq_div_mul]
  apply (le_div_iff₀ (mul_pos (by exact_mod_cast hd) (by exact_mod_cast hp.pos))).mpr
  exact_mod_cast (show n/(p*d)*(d*p) ≤ n by simpa only [Nat.mul_comm d p] using Nat.div_mul_le_self n (p*d))

theorem liabilitySwap {d r n cut : ℕ} (U : Finset ℕ) (hU : U ⊆ primeClass d r n) :
    ∑ v ∈ U, liability cut v =
      ∑ p ∈ (Ioc cut n).filter Nat.Prime, ((U.filter (fun v => p ∣ v)).card:ℝ)/p := by
  classical
  have localForm (v : ℕ) (hv : v ∈ U) : liability cut v =
      ∑ p ∈ (Ioc cut n).filter Nat.Prime, if p ∣ v then 1/(p:ℝ) else 0 := by
    obtain ⟨h₁,_⟩ := mem_filter.mp (hU hv)
    obtain ⟨vpos,vn⟩ := mem_Icc.mp h₁
    unfold liability
    rw [← sum_filter]
    congr 1
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt vpos)]
    constructor
    · rintro ⟨⟨pr,dv⟩,lb⟩
      exact ⟨⟨⟨lb,(Nat.le_of_dvd vpos dv).trans vn⟩,pr⟩,dv⟩
    · tauto
  rw [sum_congr rfl localForm,sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

theorem periodTail (b k : ℕ) (hk : 1 < k) :
    ∑ j ∈ range b, 1/(k+j:ℝ)^2 ≤ 1/((k:ℝ)-1) - 1/((k:ℝ)+b-1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    push_cast
    have hr : (1:ℝ) < k := by exact_mod_cast hk
    have h : 0 < (k:ℝ)+b-1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
    have h' : 0 < (k:ℝ)+b := by positivity
    have step : 1/(k+b:ℝ)^2 ≤ 1/((k:ℝ)+b-1)-1/((k:ℝ)+b) := by
      field_simp
      nlinarith
    rw [show (k:ℝ)+(b+1)-1=k+b by ring]
    linarith

/- For primes above 1000, each block modulo 30 contributes at most eight terms. -/
set_option maxHeartbeats 1000000 in
theorem reciprocalSquareTail (T : Finset ℕ)
    (ht : ∀ p ∈ T, 1000 < p ∧ p.Prime) :
    ∑ p ∈ T, 1/(p:ℝ)^2 ≤ 8/(900*32) := by
  classical
  let R : Finset ℕ := {1,7,11,13,17,19,23,29}
  have residues (p : ℕ) (hp : p ∈ T) : p%30 ∈ R := by
    obtain ⟨big,pr⟩ := ht p hp
    have cp : p.Coprime 30 := pr.coprime_iff_not_dvd.mpr (fun dv => by
      have hh := Nat.le_of_dvd (by decide : 0 < 30) dv
      omega)
    have ee : Nat.Coprime (p%30) 30 := by simpa [Nat.Coprime,Nat.gcd_rec 30 p] using cp.symm
    have lim := Nat.mod_lt p (by decide : 0 < 30)
    generalize p%30 = a at lim ee ⊢
    revert ee
    interval_cases a <;> decide
  let K := T.sup (·/30)
  have row (a : ℕ) : ∑ p ∈ T.filter (fun p => p%30=a), 1/(p:ℝ)^2 ≤ 1/(900*32) := by
    let U := T.filter (fun p => p%30=a)
    let f (p : ℕ) := p/30-33
    have inj : Set.InjOn f U := by
      intro p hp q hq he
      obtain ⟨pT,pa⟩ := mem_filter.mp hp
      obtain ⟨qT,qa⟩ := mem_filter.mp hq
      have hp' := (ht p pT).1
      have hq' := (ht q qT).1
      dsimp [f] at he
      omega
    have sub : U.image f ⊆ range (K+1) := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      have hh : p/30 ≤ K := le_sup (f := (·/30)) (mem_filter.mp hp).1
      apply mem_range.mpr
      dsimp [f]; omega
    have bound (p : ℕ) (hp : p ∈ U) : 1/(p:ℝ)^2 ≤ (1/900)*(1/(33+f p:ℝ)^2) := by
      have h := (ht p (mem_filter.mp hp).1).1
      have b : 30*(33+f p) ≤ p := by dsimp [f]; omega
      have hr : 30*(33+(f p:ℝ)) ≤ p := by exact_mod_cast b
      calc
        _ ≤ 1/(30*(33+(f p:ℝ)))^2 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) hr 2)
        _ = _ := by rw [mul_pow,one_div_mul_one_div_rev]; norm_num; ring
    change ∑ p ∈ U, _ ≤ _
    calc
      _ ≤ ∑ p ∈ U,(1/900:ℝ)*(1/(33+f p:ℝ)^2) := sum_le_sum bound
      _ = ∑ z ∈ U.image f,(1/900:ℝ)*(1/(33+z:ℝ)^2) := (sum_image (f := fun z : ℕ => (1/900:ℝ)*(1/(33+(z:ℝ))^2)) inj).symm
      _ ≤ ∑ z ∈ range (K+1),(1/900:ℝ)*(1/(33+z:ℝ)^2) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        have hh := periodTail (K+1) 33 (by decide)
        push_cast at hh
        have hz : 0 ≤ 1/((33:ℝ)+(K+1)-1) := by apply one_div_nonneg.mpr; linarith [Nat.cast_nonneg (α := ℝ) K]
        linarith
  have eq := sum_fiberwise_of_maps_to residues (fun p : ℕ => 1/(p:ℝ)^2)
  have hh := sum_le_sum (s := R) (fun a _ => row a)
  rw [eq] at hh
  norm_num [R] at hh ⊢
  exact hh

/-- A discrepancy estimate for a class also bounds its total reciprocal-prime liability. -/
theorem liabilityBound {d r n cut : ℕ} {freq err S₂ S₁ : ℝ}
    (hd : 0 < d) (hf : 0 ≤ freq) (he : 0 ≤ err)
    (cop : ∀ p, p.Prime → cut < p → p.Coprime d ∧ r.Coprime p)
    (mass : ∀ k, ((primeClass d r k).card:ℝ) ≤ k*freq+err)
    (small₂ : ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, 1/(p:ℝ)^2 ≤ S₂)
    (small₁ : ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, 1/(p:ℝ) ≤ S₁) :
    ∑ v ∈ primeClass d r n, liability cut v ≤
      (n:ℝ)*freq*S₂+err*S₁+(n:ℝ)/d*(8/(900*32)) := by
  classical
  let U := primeClass d r n
  let T := (Ioc cut n).filter Nat.Prime
  let I := (Ioc cut 1000).filter Nat.Prime
  let cost (p : ℕ) := ((U.filter (fun v => p ∣ v)).card:ℝ)/p
  have split : T = (T.filter (· ≤ 1000)) ∪ (T.filter (1000 < ·)) := by
    ext p; simp only [mem_union,mem_filter]; by_cases h : p ≤ 1000 <;> simp [h,show (1000 < p) ↔ ¬ p ≤ 1000 by omega]
  have dis : Disjoint (T.filter (· ≤ 1000)) (T.filter (1000 < ·)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact (not_lt_of_ge (mem_filter.mp h₁).2) (mem_filter.mp h₂).2
  have inc (p : ℕ) (hp : p ∈ T) : p.Prime ∧ cut < p := by
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact ⟨pr,(mem_Ioc.mp h).1⟩
  have small (p : ℕ) (hp : p ∈ T) : cost p ≤
      (n:ℝ)*freq*(1/(p:ℝ)^2)+err*(1/(p:ℝ)) := by
    obtain ⟨pr,hcut⟩ := inc p hp
    obtain ⟨pd,rp⟩ := cop p pr hcut
    have ppos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    change ((U.filter (fun v => p ∣ v)).card:ℝ)/p ≤ _
    dsimp only [U]
    rw [signaturePrime hd pr pd rp,div_le_iff₀ ppos]
    have b : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ ppos).mpr (by exact_mod_cast Nat.div_mul_le_self n p)
    calc
      _ ≤ ((n/p:ℕ):ℝ)*freq+err := mass _
      _ ≤ (n:ℝ)/p*freq+err := add_le_add (mul_le_mul_of_nonneg_right b hf) le_rfl
      _ = _ := by field_simp
  have high (p : ℕ) (hp : p ∈ T) : cost p ≤ (n:ℝ)/d*(1/(p:ℝ)^2) := by
    obtain ⟨pr,hcut⟩ := inc p hp
    obtain ⟨pd,rp⟩ := cop p pr hcut
    have ppos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    calc
      _ ≤ ((n:ℝ)/(d*p))/p := div_le_div_of_nonneg_right (classMultipleBound hd pr pd rp) ppos.le
      _ = _ := by ring
  have sub : T.filter (· ≤ 1000) ⊆ I := by
    intro p hp
    obtain ⟨pT,hi⟩ := mem_filter.mp hp
    obtain ⟨pr,hcut⟩ := inc p pT
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hcut,hi⟩,pr⟩
  rw [liabilitySwap U (Subset.rfl : U ⊆ primeClass d r n)]
  change ∑ p ∈ T, cost p ≤ _
  rw [split,sum_union dis]
  apply add_le_add
  · calc
      _ ≤ ∑ p ∈ T.filter (· ≤ 1000), ((n:ℝ)*freq*(1/(p:ℝ)^2)+err*(1/(p:ℝ))) :=
        sum_le_sum (fun p h => small p (mem_filter.mp h).1)
      _ ≤ ∑ p ∈ I, ((n:ℝ)*freq*(1/(p:ℝ)^2)+err*(1/(p:ℝ))) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left small₂ (by positivity)) (mul_le_mul_of_nonneg_left small₁ he)
  · calc
      _ ≤ ∑ p ∈ T.filter (1000 < ·), ((n:ℝ)/d*(1/(p:ℝ)^2)) :=
        sum_le_sum (fun p h => high p (mem_filter.mp h).1)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply reciprocalSquareTail
        intro p h
        exact ⟨(mem_filter.mp h).2,(inc p (mem_filter.mp h).1).1⟩

noncomputable def signature (U : Finset ℕ) (yes no : List ℕ) : Finset ℕ :=
  U.filter (fun v => yes.all (fun p => decide (p ∣ v)) && no.all (fun p => decide (¬p ∣ v)))

theorem sigMem {U : Finset ℕ} {yes no : List ℕ} {v : ℕ} :
    v ∈ signature U yes no ↔ v ∈ U ∧ (∀ p ∈ yes, p ∣ v) ∧ ∀ p ∈ no, ¬p ∣ v := by
  simp [signature]

theorem sigSplit (U : Finset ℕ) (yes no : List ℕ) (p : ℕ) :
    (signature U yes no).card =
      (signature U yes (p::no)).card + (signature U (p::yes) no).card := by
  have e : signature U yes no = signature U yes (p::no) ∪ signature U (p::yes) no := by
    ext v
    simp only [sigMem,mem_union,List.forall_mem_cons]
    tauto
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro v hv hv'
  exact (sigMem.mp hv).2.2 p List.mem_cons_self ((sigMem.mp hv').2.1 p List.mem_cons_self)

theorem sigClass {n : ℕ} {U : Finset ℕ} (ho : U ⊆ odds n) (yes no : List ℕ)
    (pr : ∀ p ∈ yes, p.Prime) (pn : ∀ p ∈ no, p.Prime) :
    signature U yes no ⊆ primeClass (yes.toFinset.prod id) (2*no.prod) n := by
  intro v hv
  obtain ⟨hU,hy,hn⟩ := sigMem.mp hv
  obtain ⟨iv,odd⟩ := mem_filter.mp (ho hU)
  have hd : yes.toFinset.prod id ∣ v := Finset.prod_primes_dvd v
    (fun p hp => (pr _ (List.mem_toFinset.mp hp)).prime) (fun p hp => hy p (List.mem_toFinset.mp hp))
  have hno : no.prod.Coprime v := by
    clear hv
    induction no with
    | nil => simp
    | cons p ps ih =>
      rw [List.prod_cons,Nat.coprime_mul_iff_left]
      refine ⟨(pn p List.mem_cons_self).coprime_iff_not_dvd.mpr (hn p List.mem_cons_self),?_⟩
      exact ih (fun t ht => pn t (List.mem_cons_of_mem p ht)) (fun t ht => hn t (List.mem_cons_of_mem p ht))
  have two : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.mod_eq_zero_of_dvd h; omega)
  exact mem_filter.mpr ⟨iv,hd,(two.mul_left hno).coprime_dvd_right (Nat.div_dvd_of_dvd hd)⟩

theorem costFromDensity (S : Finset ℕ) (v cut : ℕ) (hs : S ⊆ v.primeFactors)
    (cover : ∀ p ∈ v.primeFactors, p ∉ S ↔ cut < p) :
    density S * (1-liability cut v) ≤ density v.primeFactors := by
  let P := v.primeFactors \ S
  have nz (T : Finset ℕ) : 0 ≤ density T := prod_nonneg (fun p _ => primeUnit_nonneg p)
  have defect (T : Finset ℕ) :
      1-(∑ p ∈ T,1/(p:ℝ)) ≤ density T := by
    induction T using Finset.induction_on with
    | empty => simp [density]
    | @insert p T hp ih =>
      rw [sum_insert hp,density,prod_insert hp]
      change _ ≤ (1-1/(p:ℝ))*density T
      have one : 0 ≤ 1/(p:ℝ) := by positivity
      have sm : 0 ≤ ∑ p ∈ T, 1/(p:ℝ) := by positivity
      have h := mul_nonneg (sub_nonneg.mpr ih) (primeUnit_nonneg p)
      unfold primeUnit at h
      nlinarith [mul_nonneg one sm]
  have es : v.primeFactors.filter (cut < ·) = P := by
    ext p; simp only [mem_filter,mem_sdiff,P]
    exact and_congr_right (fun h => (cover p h).symm)
  unfold liability
  rw [es]
  have he : density P*density S = density v.primeFactors := prod_sdiff hs
  rw [← he,mul_comm (density P)]
  exact mul_le_mul_of_nonneg_left (defect P) (nz S)

theorem classCharge {U : Finset ℕ} {u cut : ℕ} {k rho : ℝ}
    (hp : 0 < rho)
    (vertex : ∀ v ∈ U, rho*(1-liability cut v) ≤ (u:ℝ)/scale)
    (budget : ∑ v ∈ U, liability cut v ≤ k) :
    (U.card:ℝ)*((scale:ℝ)*rho-u) ≤ (k:ℝ)*((scale:ℝ)*rho) := by
  have s : (0:ℝ) < scale := by norm_num [scale]
  have each (v : ℕ) (h : v ∈ U) : ((scale:ℝ)*rho-u) ≤ ((scale:ℝ)*rho)*liability cut v := by
    have h := (le_div_iff₀ s).mp (vertex v h)
    linarith only [h]
  have sum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sum
  exact sum.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left budget (mul_pos s hp).le)

noncomputable def unitBit (ps : List ℕ) (v : ℕ) : Bool := ps.all (fun p => v%p != 0)

theorem unitBit_correct {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (v : ℕ) :
    unitBit ps v = true ↔ ps.prod.Coprime v := by
  induction ps with
  | nil => simp [unitBit]
  | cons p ps ih =>
    simp only [unitBit,List.all_cons,Bool.and_eq_true_iff,bne_iff_ne,List.prod_cons,
      Nat.coprime_mul_iff_left,(hp p List.mem_cons_self).coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
    exact and_congr_right (fun _ => ih (fun q h => hp q (List.mem_cons_of_mem _ h)))

theorem unitSieve {ps : List ℕ} (hn : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (v : ℕ) :
    sieveNat ps v = (unitsUpTo ps.prod v).card := by
  rw [sieveNat_correct ps hn hp]
  congr 1
  unfold survivors unitsUpTo
  apply filter_congr
  intro x _
  rw [← unitBit_correct hp]
  simp [unitBit,Nat.dvd_iff_mod_eq_zero]

theorem unitSucc (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (i : ℕ) :
    (unitsUpTo ps.prod (i+1)).card = (unitsUpTo ps.prod i).card + (unitBit ps (i+1)).toNat := by
  have h : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
    ext v; simp only [mem_Icc,mem_insert]; omega
  have no : i+1 ∉ unitsUpTo ps.prod i := by simp [unitsUpTo]
  unfold unitsUpTo at *
  rw [h,filter_insert]
  cases hb : unitBit ps (i+1) with
  | false =>
    have hn : ¬ps.prod.Coprime (i+1) := fun h => by simpa [hb] using (unitBit_correct hp _).mpr h
    simp [hn]
  | true =>
    have h := (unitBit_correct hp _).mp hb
    rw [if_pos h, card_insert_of_notMem no]
    rfl

noncomputable def prefixSteps (ps : List ℕ) (r tot e : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, c => decide (c*r ≤ i*tot+e)
  | k+1, i, c => decide (c*r ≤ i*tot+e) &&
      prefixSteps ps r tot e k (i+1) (c+(unitBit ps (i+1)).toNat)

theorem prefixSteps_sound {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (r tot e k i c : ℕ)
    (hc : (unitsUpTo ps.prod i).card=c) (ok : prefixSteps ps r tot e k i c=true) :
    ∀ a, i ≤ a → a ≤ i+k → (unitsUpTo ps.prod a).card*r ≤ a*tot+e := by
  induction k generalizing i c with
  | zero =>
    intro a ha hb
    have eq : a=i := by omega
    simpa [eq,hc] using of_decide_eq_true ok
  | succ k ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    intro a ha hb
    by_cases h : a=i
    · simpa [h,hc] using of_decide_eq_true now
    · apply ih (i+1) _ (by rw [unitSucc ps hp,hc]) later a <;> omega

noncomputable def periodBlock (ps : List ℕ) (r tot e z : ℕ) : Bool :=
  prefixSteps ps r tot e 63 (64*z) (sieveNat ps (64*z))

theorem checkedDiscrepancy {ps : List ℕ} (distinct : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    {r tot e : ℕ} (hr : r=ps.prod) (ht : sieveNat ps r=tot)
    (pass : ∀ z, z < (r+63)/64 → periodBlock ps r tot e z=true) :
    r.totient=tot ∧ ∀ a < r, (unitsUpTo r a).card*r ≤ a*tot+e := by
  have h : (unitsUpTo r r).card=r.totient := by simpa [unitsUpTo] using units_period r 0
  have eq : (unitsUpTo r r).card=tot := by rw [← ht,unitSieve distinct hp,← hr]
  refine ⟨?_,?_⟩
  · exact h.symm.trans eq
  · intro a ha
    let z := a/64
    have chk := pass z (by dsimp [z]; omega)
    simpa only [← hr] using prefixSteps_sound hp r tot e 63 (64*z) _ (unitSieve distinct hp _).symm chk a
      (by dsimp [z]; omega) (by dsimp [z]; omega)

theorem liability_nonneg (cut v : ℕ) : 0 ≤ liability cut v :=
  sum_nonneg (fun p _ => by positivity)

theorem signatureWeight {n x y u cut : ℕ} (yes no : List ℕ) (rho c : ℝ)
    (hc : 0 < c) (hr : rho=c*density yes.toFinset)
    (bound : ∀ v ∈ signature (lowCapacity n x y) yes no,
      (4:ℝ)^v.primeFactors.card ≤ (1-c^2)*(2*x)*(density v.primeFactors)^2)
    (pr : ∀ p ∈ yes, p.Prime) (cover : ∀ v ∈ signature (lowCapacity n x y) yes no,
      ∀ p ∈ v.primeFactors, p ∉ yes.toFinset ↔ cut < p)
    (xp : 0 < x) (cutoff : y*scale^2 ≤ x*u^2) :
    ∀ v ∈ signature (lowCapacity n x y) yes no, rho*(1-liability cut v) ≤ (u:ℝ)/scale := by
  intro v hv
  obtain ⟨low,hy,_⟩ := sigMem.mp hv
  obtain ⟨odd,capac⟩ := mem_filter.mp low
  have vp := (mem_Icc.mp (mem_filter.mp odd).1).1
  have inc : yes.toFinset ⊆ v.primeFactors := by
    intro p hp
    have hm := List.mem_toFinset.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨pr p hm,hy p hm⟩
  have ch := costFromDensity yes.toFinset v cut inc (cover v hv)
  rw [hr,mul_assoc]
  apply (mul_le_mul_of_nonneg_left ch hc.le).trans
  let d := density v.primeFactors
  have adj := bound v hv
  change (x:ℝ)*d^2-4^v.primeFactors.card/2 ≤ y at capac
  change (4:ℝ)^v.primeFactors.card ≤ (1-c^2)*(2*x)*d^2 at adj
  have cap : (x:ℝ)*(c*d)^2 ≤ y := by linarith only [adj,capac]
  have s : (0:ℝ) < scale := by norm_num [scale]
  have x0 : (0:ℝ) < x := by exact_mod_cast xp
  have cut' : (y:ℝ)*(scale:ℝ)^2 ≤ x*(u:ℝ)^2 := by exact_mod_cast cutoff
  have le := (mul_le_mul_of_nonneg_right cap (sq_nonneg (scale:ℝ))).trans cut'
  have sq : (c*d*(scale:ℝ))^2 ≤ (u:ℝ)^2 := by
    apply le_of_mul_le_mul_left (a := (x:ℝ)) _ x0
    linarith only [le]
  change c*d ≤ (u:ℝ)/scale
  apply (le_div_iff₀ s).mpr
  nlinarith only [sq,Nat.cast_nonneg (α := ℝ) u,sq_nonneg (c*d*(scale:ℝ)-(u:ℝ))]

theorem classNormalized {d r n cut : ℕ} {U : Finset ℕ} (inc : U ⊆ primeClass d r n)
    (hn : 8000 ≤ n) (hd : 0 < d) {freq err S₂ S₁ : ℝ}
    (hf : 0 ≤ freq) (he : 0 ≤ err) (hs : 0 ≤ S₁)
    (cop : ∀ p, p.Prime → cut < p → p.Coprime d ∧ r.Coprime p)
    (mass : ∀ k, ((primeClass d r k).card:ℝ) ≤ k*freq+err)
    (small₂ : ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, 1/(p:ℝ)^2 ≤ S₂)
    (small₁ : ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, 1/(p:ℝ) ≤ S₁) :
    (U.card:ℝ) ≤ n*(freq+err/8000) ∧
    ∑ v ∈ U, liability cut v ≤ n*(freq*S₂+err/8000*S₁+1/d*(8/(900*32))) := by
  have n0 : (8000:ℝ) ≤ n := by exact_mod_cast hn
  have er := mul_nonneg (sub_nonneg.mpr n0) he
  constructor
  · have h : (U.card:ℝ) ≤ (primeClass d r n).card := by exact_mod_cast card_le_card inc
    linarith only [h,mass n,er]
  · have h := (sum_le_sum_of_subset_of_nonneg (f := liability cut) inc
        (fun v _ _ => liability_nonneg cut v)).trans
        (liabilityBound hd hf he cop mass small₂ small₁)
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,mul_nonneg er hs]

theorem rowMassSound {U : Finset ℕ} (r : MassRow) (u n cut : ℕ) (hn : 0 < n)
    (den : 0 < r.den) (num : 0 < r.num)
    (freq J : ℝ) (cap : (U.card:ℝ) ≤ n*freq) (liab : ∑ v ∈ U, liability cut v ≤ n*J)
    (capCheck : 2*scale*freq ≤ (r.cap:ℝ)) (momCheck : 2*scale*J ≤ (r.moment:ℝ))
    (point : ∀ v ∈ U, ((r.num:ℝ)/r.den)*(1-liability cut v) ≤ (u:ℝ)/scale) :
    (2*scale*U.card:ℕ) ≤ n*rowUpper r u := by
  let z := 2*(scale:ℝ)/n*(U.card:ℝ)
  have ns : 0 < (n:ℝ) := by exact_mod_cast hn
  have sc : (0:ℝ) < scale := by norm_num [scale]
  have den' : (0:ℝ) < r.den := by exact_mod_cast den
  have nr : 0 < (r.num:ℝ)/r.den := div_pos (by exact_mod_cast num) den'
  have cap' : z ≤ r.cap := by
    dsimp only [z]
    rw [div_mul_eq_mul_div,div_le_iff₀ ns]
    linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*(scale:ℝ) by positivity),
      mul_le_mul_of_nonneg_left capCheck ns.le]
  have H := rowUpper_sound r u cap' (fun hi => by
    have h := classCharge (k := n*J) nr point liab
    have hr : (u:ℝ)*r.den < scale*r.num := by exact_mod_cast hi
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)]
    dsimp only [z]
    field_simp [ne_of_gt ns]
    have h' := mul_le_mul_of_nonneg_right h den'.le
    field_simp [ne_of_gt den'] at h'
    linarith only [h',mul_le_mul_of_nonneg_right momCheck
      (show 0 ≤ (n:ℝ)*r.num by positivity)])
  dsimp only [z] at H
  rw [div_mul_eq_mul_div,div_le_iff₀ ns] at H
  exact_mod_cast (by linarith only [H] : 2*(scale:ℝ)*U.card ≤ n*(rowUpper r u:ℝ))

noncomputable def allowedPrefix (no : List ℕ) (t : ℕ) :=
  (Icc 3 t).filter (fun p => p.Prime ∧ p ∉ no)

theorem signatureAdjustment {n x v : ℕ} {U : Finset ℕ} {yes no : List ℕ}
    (incl : U ⊆ odds n) (sig : v ∈ signature U yes no) (hn : 8000 ≤ n) (hx : n/2 ≤ x)
    (pr : ∀ p ∈ yes, p.Prime) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ} (hg : 0 ≤ g)
    (counts : (allowedPrefix no b).card ≤ (allowedPrefix no a).card+1)
    (small : (allowedPrefix no a).card < yes.toFinset.card ∨
      (4:ℝ)^(allowedPrefix no a).card ≤ g*7999*(density (allowedPrefix no a))^2)
    (gain : 1 ≤ primeGain b)
    (cross : 1 < (allowedPrefix no b).prod id)
    (large : (((allowedPrefix no b).prod id:ℕ):ℝ) ≤
      g*((((allowedPrefix no b).prod id:ℕ):ℝ)-1)*(allowedPrefix no b).prod primeGain) :
    (4:ℝ)^v.primeFactors.card ≤ g*(2*x)*(density v.primeFactors)^2 := by
  obtain ⟨vU,yesV,noV⟩ := sigMem.mp sig
  obtain ⟨iv,odd⟩ := mem_filter.mp (incl vU)
  obtain ⟨vpos,vn⟩ := mem_Icc.mp iv
  have inc : yes.toFinset ⊆ v.primeFactors := by
    intro p hp
    have h := List.mem_toFinset.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨pr p h,yesV _ h⟩
  have lo (t : ℕ) (p : ℕ) (h : p ∈ allowedPrefix no t \ v.primeFactors) : 0 < p ∧ p ≤ t := by
    have e := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp h).1).1
    omega
  have hi (t : ℕ) (p : ℕ) (h : p ∈ v.primeFactors \ allowedPrefix no t) : t ≤ p := by
    obtain ⟨pP,out⟩ := mem_sdiff.mp h
    obtain ⟨pPr,dv⟩ := (Nat.mem_primeFactors_of_ne_zero (by omega)).mp pP
    have hn2 : p ≠ 2 := by rintro rfl; have hh := Nat.mod_eq_zero_of_dvd dv; omega
    have p2 := pPr.two_le
    have hno : p ∉ no := fun h => noV p h dv
    by_contra! h
    exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h.le⟩,pPr,hno⟩)
  by_cases size : v.primeFactors.card ≤ (allowedPrefix no a).card
  · apply adjustmentSmall _ _ (lo a) (hi a) ha size hg
    have h := small.resolve_left (not_lt_of_ge ((card_le_card inc).trans size))
    have xb : (7999:ℝ) ≤ 2*x := by exact_mod_cast (show 7999 ≤ 2*x by omega)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xb hg) (sq_nonneg _))
  · have rad : v.primeFactors.prod id ≤ v := Nat.le_of_dvd vpos (Finset.prod_primes_dvd v
        (fun p h => (Nat.prime_of_mem_primeFactors h).prime) (fun _ h => Nat.dvd_of_mem_primeFactors h))
    exact adjustmentLarge _ _ (lo b) (hi b) hb (by omega) hg gain cross (by omega) large

noncomputable def primeSum (cut k : ℕ) :=
  ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, (scale+p^k-1)/p^k

theorem primeSum_upper (cut k : ℕ) :
    ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, 1/(p:ℝ)^k ≤ (primeSum cut k:ℝ)/scale := by
  have sc : (0:ℝ) < scale := by norm_num [scale]
  rw [le_div_iff₀ sc,sum_mul]
  unfold primeSum
  push_cast
  apply sum_le_sum
  intro p hp
  have pos := pow_pos (mem_filter.mp hp).2.pos k
  have q := Nat.lt_div_mul_add (a := scale+p^k-1) pos
  have le : scale ≤ ((scale+p^k-1)/p^k)*p^k := by omega
  have h : (0:ℝ) < (p:ℝ)^k := by exact_mod_cast pos
  rw [one_div_mul_eq_div,div_le_iff₀ h]
  exact_mod_cast le

noncomputable def reciprocalNat (k p : ℕ) :=
  if p.minFac=p then (scale+p^k-1)/p^k else 0

theorem sumAsInterval {cut k : ℕ} (hc : 2 ≤ cut) :
    primeSum cut k = (Ico (cut+1) 1001).sum (reciprocalNat k) := by
  unfold primeSum
  have eq : Ioc cut 1000 = Ico (cut+1) 1001 := by ext p; simp; omega
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro p hp
  have h := (mem_Ico.mp hp).1
  have iff : p.Prime ↔ p.minFac=p := Nat.prime_def_minFac.trans (and_iff_right (by omega))
  simp only [reciprocalNat,iff]

theorem joinSum {a b k c left right : ℕ} (lo : a ≤ b) (hi : b ≤ 1001)
    (h : (Ico a b).sum (reciprocalNat k) = left)
    (add : left+right=c) (ht : (Ico b 1001).sum (reciprocalNat k)=right) :
    (Ico a 1001).sum (reciprocalNat k)=c := by
  rw [← sum_Ico_consecutive (reciprocalNat k) lo hi,h,ht,add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reciprocalTotal1 : (Ico 18 1001).sum (reciprocalNat 1)=79523471 := by
  refine joinSum (b := 50) (left := 25880038) (right := 53643433) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 82) (left := 10757730) (right := 42885703) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 114) (left := 8057286) (right := 34828417) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 146) (left := 3000114) (right := 31828303) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 178) (left := 3760671) (right := 28067632) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 210) (left := 3162971) (right := 24904661) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 242) (left := 3062110) (right := 21842551) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 274) (left := 1908494) (right := 19934057) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 306) (left := 1411537) (right := 18522520) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 338) (left := 1881075) (right := 16641445) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 370) (left := 1409037) (right := 15232408) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 402) (left := 1551384) (right := 13681024) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 434) (left := 1183659) (right := 12497365) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 466) (left := 1327965) (right := 11169400) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 498) (left := 831907) (right := 10337493) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 530) (left := 978817) (right := 9358676) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 562) (left := 547193) (right := 8811483) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 594) (left := 1040803) (right := 7770680) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 626) (left := 984839) (right := 6785841) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 658) (left := 777707) (right := 6008134) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 690) (left := 745745) (right := 5262389) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 722) (left := 567499) (right := 4694890) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 754) (left := 677042) (right := 4017848) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 786) (left := 522915) (right := 3494933) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 818) (left := 499451) (right := 2995482) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 850) (left := 604047) (right := 2391435) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 882) (left := 693745) (right := 1697690) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 914) (left := 446015) (right := 1251675) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 946) (left := 429451) (right := 822224) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 978) (left := 519284) (right := 302940) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 1001) (left := 302940) (right := 0) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reciprocalTotal2 : (Ico 18 1001).sum (reciprocalNat 2)=1296012 := by
  refine joinSum (b := 50) (left := 920901) (right := 375111) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 82) (left := 168108) (right := 207003) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 114) (left := 81983) (right := 125020) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 146) (left := 22533) (right := 102487) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 178) (left := 23640) (right := 78847) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 210) (left := 16705) (right := 62142) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 242) (left := 13421) (right := 48721) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 274) (left := 7293) (right := 41428) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 306) (left := 4985) (right := 36443) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 338) (left := 5907) (right := 30536) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 370) (left := 3975) (right := 26561) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 402) (left := 4016) (right := 22545) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 434) (left := 2806) (right := 19739) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 466) (left := 2943) (right := 16796) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 498) (left := 1732) (right := 15064) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 530) (left := 1919) (right := 13145) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 562) (left := 1000) (right := 12145) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 594) (left := 1809) (right := 10336) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 626) (left := 1619) (right := 8717) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 658) (left := 1212) (right := 7505) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 690) (left := 1115) (right := 6390) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 722) (left := 807) (right := 5583) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 754) (left := 921) (right := 4662) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 786) (left := 686) (right := 3976) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 818) (left := 626) (right := 3350) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 850) (left := 733) (right := 2617) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 882) (left := 806) (right := 1811) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 914) (left := 500) (right := 1311) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 946) (left := 462) (right := 849) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 978) (left := 542) (right := 307) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  refine joinSum (b := 1001) (left := 307) (right := 0) (by decide) (by decide) (by decide +kernel) (by decide) ?_
  simp

theorem sums7 : primeSum 7 1 = 102189042 ∧ primeSum 7 2 = 3060196 := by
  simp only [sumAsInterval (by decide : 2 ≤ 7)]
  constructor
  · exact joinSum (b := 18) (left := 22665571) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal1
  · exact joinSum (b := 18) (left := 1764184) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal2

theorem sums11 : primeSum 11 1 = 93098132 ∧ primeSum 11 2 = 2233749 := by
  simp only [sumAsInterval (by decide : 2 ≤ 11)]
  constructor
  · exact joinSum (b := 18) (left := 13574661) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal1
  · exact joinSum (b := 18) (left := 937737) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal2

theorem sums13 : primeSum 13 1 = 85405824 ∧ primeSum 13 2 = 1642033 := by
  simp only [sumAsInterval (by decide : 2 ≤ 13)]
  constructor
  · exact joinSum (b := 18) (left := 5882353) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal1
  · exact joinSum (b := 18) (left := 346021) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal2

theorem sums17 : primeSum 17 1 = 79523471 ∧ primeSum 17 2 = 1296012 := by
  simp only [sumAsInterval (by decide : 2 ≤ 17)]
  constructor
  · exact joinSum (b := 18) (left := 0) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal1
  · exact joinSum (b := 18) (left := 0) (by decide) (by decide) (by decide +kernel) (by decide) reciprocalTotal2

noncomputable def rhoRat (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1-1/(p:ℚ))
noncomputable def gainRat (p : ℕ) : ℚ := (p:ℚ)*(1-1/(p:ℚ))^2/4

theorem rhoRat_cast (P : Finset ℕ) : (rhoRat P:ℝ) = density P := by simp [rhoRat,density]
theorem gainRat_cast (p : ℕ) : (gainRat p:ℝ) = primeGain p := by simp [gainRat,primeGain,primeUnit]
theorem prodGain_cast (P : Finset ℕ) : ((P.prod gainRat:ℚ):ℝ) = P.prod primeGain := by
  change ((∏ p ∈ P,gainRat p : ℚ):ℝ) = _
  simp [gainRat_cast]

noncomputable def validRow (yes no : List ℕ) (cut a b c tot e s₁ s₂ : ℕ) (row : MassRow) : Bool :=
  let S := yes.toFinset
  let A := allowedPrefix no a
  let B := allowedPrefix no b
  let d := S.prod id
  let r := 2*no.prod
  let f := (c:ℚ)/100000
  let g := 1-f^2
  let freq := (tot:ℚ)/(r*d)
  let err := (e:ℚ)/r
  decide (2 ≤ cut ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < r ∧ 0 < f ∧ 0 ≤ g ∧
    0 < row.den ∧ 0 < row.num ∧
    (∀ p ∈ yes, p.Prime ∧ p ≤ cut) ∧ (∀ p ∈ no, p.Prime ∧ p ≤ cut) ∧
    (∀ p ∈ (Icc 3 cut).filter Nat.Prime, p ∈ yes ∨ p ∈ no) ∧
    B.card ≤ A.card+1 ∧
    (A.card < S.card ∨ (4:ℚ)^A.card ≤ g*7999*(rhoRat A)^2) ∧
    1 ≤ gainRat b ∧ 1 < B.prod id ∧
    ((B.prod id:ℕ):ℚ) ≤ g*(((B.prod id:ℕ):ℚ)-1)*B.prod gainRat ∧
    (row.num:ℚ)/row.den = f*rhoRat S ∧
    2*scale*(freq+err/8000) ≤ (row.cap:ℚ) ∧
    2*scale*(freq*((s₂:ℚ)/scale)+err/8000*((s₁:ℚ)/scale)+1/d*(8/(900*32))) ≤ (row.moment:ℚ))

noncomputable def validPeriod (r tot e : ℕ) : Prop :=
  r.totient=tot ∧ ∀ a < r, (unitsUpTo r a).card*r ≤ a*tot+e

noncomputable def boundsSignature (yes no : List ℕ) (row : MassRow) : Prop :=
  ∀ n x y u, 8000 ≤ n → n/2 ≤ x → y*scale^2 ≤ x*u^2 →
    2*scale*(signature (lowCapacity n x y) yes no).card ≤ n*rowUpper row u

theorem checkedSignature (yes no : List ℕ) (cut a b c tot e s₁ s₂ : ℕ) (row : MassRow)
    (period : validPeriod (2*no.prod) tot e) (sum₁ : primeSum cut 1=s₁) (sum₂ : primeSum cut 2=s₂)
    (valid : validRow yes no cut a b c tot e s₁ s₂ row=true) : boundsSignature yes no row := by
  intro n x y u hn hx hu
  let S := yes.toFinset
  let d := S.prod id
  let r := 2*no.prod
  let A := allowedPrefix no a
  let B := allowedPrefix no b
  let f : ℚ := (c:ℚ)/100000
  let g := 1-f^2
  let freq : ℚ := (tot:ℚ)/(r*d)
  let err : ℚ := (e:ℚ)/r
  let Z := signature (lowCapacity n x y) yes no
  obtain ⟨hcut,ha,hb,hd,hr,hf,hg,hden,hnum,yp,np,allp,hCard,small,grow,cross,large,
    ratio,cap,moment⟩ := of_decide_eq_true valid
  have py (p : ℕ) (hp : p ∈ yes) := (yp p hp).1
  have pn (p : ℕ) (hp : p ∈ no) := (np p hp).1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have fm : 0 ≤ (freq:ℝ) := by dsimp [freq]; positivity
  have ep : 0 ≤ (err:ℝ) := by dsimp [err]; positivity
  have fr : (freq:ℝ)=(tot:ℝ)/(r*d) := by simp [freq]
  have er : (err:ℝ)=(e:ℝ)/r := by simp [err]
  have classBound (k : ℕ) : ((primeClass d r k).card:ℝ) ≤ k*(freq:ℝ)+(err:ℝ) := by
    have h := signatureBound hd hr (err:ℝ) (r := r) (d := d) (fun j hj => by
      have le := period.2 j hj
      have le' : ((unitsUpTo r j).card:ℝ)*r ≤ (j:ℝ)*tot+e := by exact_mod_cast le
      rw [period.1,er,← add_div,le_div_iff₀ hr']
      exact le') k
    rw [period.1] at h
    rw [fr]
    convert h using 1
    ring
  have cp (p : ℕ) (pr : p.Prime) (h : cut < p) : p.Coprime d ∧ r.Coprime p := by
    constructor
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have l := yp q (List.mem_toFinset.mp hq)
      exact (Nat.coprime_primes pr l.1).mpr (by dsimp; omega)
    · apply Nat.Coprime.mul_left
      · exact (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      · apply Nat.coprime_list_prod_left_iff.mpr
        intro q hq
        have l := np q hq
        exact (Nat.coprime_primes l.1 pr).mpr (by omega)
  have s1 : ∑ p ∈ (Ioc cut 1000).filter Nat.Prime, 1/(p:ℝ) ≤ (s₁:ℝ)/scale := by
    simpa only [sum₁,pow_one] using primeSum_upper cut 1
  have s2 := primeSum_upper cut 2
  rw [sum₂] at s2
  have incl := sigClass (filter_subset _ _ : lowCapacity n x y ⊆ odds n) yes no py pn
  have main := classNormalized incl hn hd fm ep (show (0:ℝ) ≤ s₁/scale by positivity) cp classBound s2 s1
  refine rowMassSound row u n cut (by omega) hden hnum _ _ main.1 main.2 ?_ ?_ ?_
  · change (2:ℚ)*scale*(freq+err/8000) ≤ row.cap at cap
    exact_mod_cast cap
  · change (2:ℝ)*scale*((freq:ℝ)*(s₂/scale)+(err:ℝ)/8000*(s₁/scale)+1/d*(8/(900*32))) ≤ row.moment
    change (2:ℚ)*scale*(freq*(s₂/scale)+err/8000*(s₁/scale)+1/d*(8/(900*32))) ≤ row.moment at moment
    have hh := (Rat.cast_le (K := ℝ)).mpr moment
    push_cast at hh
    exact hh
  apply signatureWeight yes no _ (f:ℝ) (by exact_mod_cast hf) ?_ ?_ py ?_ (by omega) hu
  · rw [← rhoRat_cast]
    change (row.num:ℚ)/row.den = f*rhoRat S at ratio
    have hh := congrArg (fun q : ℚ => (q:ℝ)) ratio
    push_cast at hh
    exact hh
  · intro v hv
    apply signatureAdjustment (filter_subset _ _) hv hn hx py ha hb (by exact_mod_cast hg) hCard
    · rcases small with h|h
      · exact Or.inl h
      · right
        rw [← rhoRat_cast]
        exact_mod_cast h
    · rw [← gainRat_cast]
      exact_mod_cast grow
    · exact cross
    · rw [← prodGain_cast]
      exact_mod_cast large
  · intro v hv p hp
    obtain ⟨low,_,none⟩ := sigMem.mp hv
    obtain ⟨odd,_⟩ := mem_filter.mp low
    have o := (mem_filter.mp odd).2
    have pr := Nat.prime_of_mem_primeFactors hp
    have dd := Nat.dvd_of_mem_primeFactors hp
    have p2 := pr.two_le
    have p3 : 3 ≤ p := by
      by_contra! h
      have hp' : p=2 := by omega
      subst p
      have zz := Nat.mod_eq_zero_of_dvd dd
      omega
    simp only [List.mem_toFinset]
    constructor
    · intro hy
      by_contra! h
      exact none p ((allp p (mem_filter.mpr ⟨mem_Icc.mpr ⟨p3,h⟩,pr⟩)).resolve_left hy) dd
    · intro h hY
      exact (not_lt_of_ge (yp p hY).2) h

noncomputable def controls (yes no : List ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ n x y u, 8000 ≤ n → n/2 ≤ x → y*scale^2 ≤ x*u^2 →
    2*scale*(signature (lowCapacity n x y) yes no).card ≤ n*F u

theorem splitControl {yes no : List ℕ} (p : ℕ) {F H : ℕ → ℕ}
    (a : controls yes (p::no) F) (b : controls (p::yes) no H) :
    controls yes no (fun u => F u + H u) := by
  intro n x y u hn hx hy
  rw [sigSplit _ _ _ p,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (a n x y u hn hx hy) (b n x y u hn hx hy)

noncomputable def coversTree (yes no : List ℕ) (T : MassTree) := controls yes no (fun u => upperTree u T)

theorem leafControl {yes no : List ℕ} {r : MassRow} (h : boundsSignature yes no r) :
    coversTree yes no (.leaf r) := h

theorem nodeControl {yes no : List ℕ} (p : ℕ) {r : MassRow} {L H : MassTree}
    (h : boundsSignature yes no r) (l : coversTree yes (p::no) L)
    (b : coversTree (p::yes) no H) : coversTree yes no (.branch r L H) := by
  intro n x y u hn hx hy
  change _ ≤ n * min _ _
  rcases le_total (rowUpper r u) (upperTree u L+upperTree u H) with e|e
  · rw [min_eq_left e]
    exact h n x y u hn hx hy
  · rw [min_eq_right e]
    exact splitControl p l b n x y u hn hx hy

theorem replayPeriod (ps : List ℕ) (r tot e : ℕ) (hd : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) (hr : r=ps.prod) (ht : sieveNat ps r = tot)
    (h : (List.range' 0 ((r+63)/64)).all (periodBlock ps r tot e)=true) :
    r.totient=tot ∧ ∀ a < r, (unitsUpTo r a).card*r ≤ a*tot+e := by
  apply checkedDiscrepancy hd hp hr ht
  intro z hz
  exact cellsAll _ _ _ h (Nat.zero_le _) (by simpa using hz)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel2part0 : (List.range' 0 1).all (periodBlock [2] 2 1 1)=true := by
  all_goals decide +kernel


theorem wheel2 : Nat.totient 2=1 ∧ ∀ a < 2, (unitsUpTo 2 a).card*2 ≤ a*1+1 := by
  apply replayPeriod [2] 2 1 1 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel2part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel6part0 : (List.range' 0 1).all (periodBlock [2,3] 6 2 4)=true := by
  all_goals decide +kernel


theorem wheel6 : Nat.totient 6=2 ∧ ∀ a < 6, (unitsUpTo 6 a).card*6 ≤ a*2+4 := by
  apply replayPeriod [2,3] 6 2 4 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel6part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel10part0 : (List.range' 0 1).all (periodBlock [2,5] 10 4 8)=true := by
  all_goals decide +kernel


theorem wheel10 : Nat.totient 10=4 ∧ ∀ a < 10, (unitsUpTo 10 a).card*10 ≤ a*4+8 := by
  apply replayPeriod [2,5] 10 4 8 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel10part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel14part0 : (List.range' 0 1).all (periodBlock [2,7] 14 6 12)=true := by
  all_goals decide +kernel


theorem wheel14 : Nat.totient 14=6 ∧ ∀ a < 14, (unitsUpTo 14 a).card*14 ≤ a*6+12 := by
  apply replayPeriod [2,7] 14 6 12 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel14part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel22part0 : (List.range' 0 1).all (periodBlock [2,11] 22 10 20)=true := by
  all_goals decide +kernel


theorem wheel22 : Nat.totient 22=10 ∧ ∀ a < 22, (unitsUpTo 22 a).card*22 ≤ a*10+20 := by
  apply replayPeriod [2,11] 22 10 20 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel22part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel26part0 : (List.range' 0 1).all (periodBlock [2,13] 26 12 24)=true := by
  all_goals decide +kernel


theorem wheel26 : Nat.totient 26=12 ∧ ∀ a < 26, (unitsUpTo 26 a).card*26 ≤ a*12+24 := by
  apply replayPeriod [2,13] 26 12 24 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel26part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30part0 : (List.range' 0 1).all (periodBlock [2,5,3] 30 8 28)=true := by
  all_goals decide +kernel


theorem wheel30 : Nat.totient 30=8 ∧ ∀ a < 30, (unitsUpTo 30 a).card*30 ≤ a*8+28 := by
  apply replayPeriod [2,5,3] 30 8 28 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel30part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34part0 : (List.range' 0 1).all (periodBlock [2,17] 34 16 32)=true := by
  all_goals decide +kernel


theorem wheel34 : Nat.totient 34=16 ∧ ∀ a < 34, (unitsUpTo 34 a).card*34 ≤ a*16+32 := by
  apply replayPeriod [2,17] 34 16 32 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel34part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel42part0 : (List.range' 0 1).all (periodBlock [2,7,3] 42 12 48)=true := by
  all_goals decide +kernel


theorem wheel42 : Nat.totient 42=12 ∧ ∀ a < 42, (unitsUpTo 42 a).card*42 ≤ a*12+48 := by
  apply replayPeriod [2,7,3] 42 12 48 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel42part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel66part0 : (List.range' 0 2).all (periodBlock [2,11,3] 66 20 76)=true := by
  all_goals decide +kernel


theorem wheel66 : Nat.totient 66=20 ∧ ∀ a < 66, (unitsUpTo 66 a).card*66 ≤ a*20+76 := by
  apply replayPeriod [2,11,3] 66 20 76 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel66part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel70part0 : (List.range' 0 2).all (periodBlock [2,7,5] 70 24 88)=true := by
  all_goals decide +kernel


theorem wheel70 : Nat.totient 70=24 ∧ ∀ a < 70, (unitsUpTo 70 a).card*70 ≤ a*24+88 := by
  apply replayPeriod [2,7,5] 70 24 88 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel70part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel78part0 : (List.range' 0 2).all (periodBlock [2,13,3] 78 24 96)=true := by
  all_goals decide +kernel


theorem wheel78 : Nat.totient 78=24 ∧ ∀ a < 78, (unitsUpTo 78 a).card*78 ≤ a*24+96 := by
  apply replayPeriod [2,13,3] 78 24 96 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel78part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102part0 : (List.range' 0 2).all (periodBlock [2,17,3] 102 32 124)=true := by
  all_goals decide +kernel


theorem wheel102 : Nat.totient 102=32 ∧ ∀ a < 102, (unitsUpTo 102 a).card*102 ≤ a*32+124 := by
  apply replayPeriod [2,17,3] 102 32 124 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel102part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel110part0 : (List.range' 0 2).all (periodBlock [2,11,5] 110 40 160)=true := by
  all_goals decide +kernel


theorem wheel110 : Nat.totient 110=40 ∧ ∀ a < 110, (unitsUpTo 110 a).card*110 ≤ a*40+160 := by
  apply replayPeriod [2,11,5] 110 40 160 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel110part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel130part0 : (List.range' 0 3).all (periodBlock [2,13,5] 130 48 176)=true := by
  all_goals decide +kernel


theorem wheel130 : Nat.totient 130=48 ∧ ∀ a < 130, (unitsUpTo 130 a).card*130 ≤ a*48+176 := by
  apply replayPeriod [2,13,5] 130 48 176 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel130part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel154part0 : (List.range' 0 3).all (periodBlock [2,11,7] 154 60 218)=true := by
  all_goals decide +kernel


theorem wheel154 : Nat.totient 154=60 ∧ ∀ a < 154, (unitsUpTo 154 a).card*154 ≤ a*60+218 := by
  apply replayPeriod [2,11,7] 154 60 218 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel154part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170part0 : (List.range' 0 3).all (periodBlock [2,17,5] 170 64 248)=true := by
  all_goals decide +kernel


theorem wheel170 : Nat.totient 170=64 ∧ ∀ a < 170, (unitsUpTo 170 a).card*170 ≤ a*64+248 := by
  apply replayPeriod [2,17,5] 170 64 248 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel170part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel182part0 : (List.range' 0 3).all (periodBlock [2,13,7] 182 72 274)=true := by
  all_goals decide +kernel


theorem wheel182 : Nat.totient 182=72 ∧ ∀ a < 182, (unitsUpTo 182 a).card*182 ≤ a*72+274 := by
  apply replayPeriod [2,13,7] 182 72 274 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel182part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel210part0 : (List.range' 0 4).all (periodBlock [2,7,5,3] 210 48 318)=true := by
  all_goals decide +kernel


theorem wheel210 : Nat.totient 210=48 ∧ ∀ a < 210, (unitsUpTo 210 a).card*210 ≤ a*48+318 := by
  apply replayPeriod [2,7,5,3] 210 48 318 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel210part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel238part0 : (List.range' 0 4).all (periodBlock [2,17,7] 238 96 360)=true := by
  all_goals decide +kernel


theorem wheel238 : Nat.totient 238=96 ∧ ∀ a < 238, (unitsUpTo 238 a).card*238 ≤ a*96+360 := by
  apply replayPeriod [2,17,7] 238 96 360 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel238part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel286part0 : (List.range' 0 5).all (periodBlock [2,13,11] 286 120 460)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel286 : Nat.totient 286=120 ∧ ∀ a < 286, (unitsUpTo 286 a).card*286 ≤ a*120+460 := by
  apply replayPeriod [2,13,11] 286 120 460 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel286part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel330part0 : (List.range' 0 6).all (periodBlock [2,11,5,3] 330 80 530)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel330 : Nat.totient 330=80 ∧ ∀ a < 330, (unitsUpTo 330 a).card*330 ≤ a*80+530 := by
  apply replayPeriod [2,11,5,3] 330 80 530 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel330part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel374part0 : (List.range' 0 6).all (periodBlock [2,17,11] 374 160 606)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel374 : Nat.totient 374=160 ∧ ∀ a < 374, (unitsUpTo 374 a).card*374 ≤ a*160+606 := by
  apply replayPeriod [2,17,11] 374 160 606 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel374part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel390part0 : (List.range' 0 7).all (periodBlock [2,13,5,3] 390 96 696)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel390 : Nat.totient 390=96 ∧ ∀ a < 390, (unitsUpTo 390 a).card*390 ≤ a*96+696 := by
  apply replayPeriod [2,13,5,3] 390 96 696 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel390part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel442part0 : (List.range' 0 7).all (periodBlock [2,17,13] 442 192 696)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel442 : Nat.totient 442=192 ∧ ∀ a < 442, (unitsUpTo 442 a).card*442 ≤ a*192+696 := by
  apply replayPeriod [2,17,13] 442 192 696 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel442part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel462part0 : (List.range' 0 8).all (periodBlock [2,11,7,3] 462 120 984)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel462 : Nat.totient 462=120 ∧ ∀ a < 462, (unitsUpTo 462 a).card*462 ≤ a*120+984 := by
  apply replayPeriod [2,11,7,3] 462 120 984 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel462part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510part0 : (List.range' 0 8).all (periodBlock [2,17,5,3] 510 128 838)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel510 : Nat.totient 510=128 ∧ ∀ a < 510, (unitsUpTo 510 a).card*510 ≤ a*128+838 := by
  apply replayPeriod [2,17,5,3] 510 128 838 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel510part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel546part0 : (List.range' 0 9).all (periodBlock [2,13,7,3] 546 144 912)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel546 : Nat.totient 546=144 ∧ ∀ a < 546, (unitsUpTo 546 a).card*546 ≤ a*144+912 := by
  apply replayPeriod [2,13,7,3] 546 144 912 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel546part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel714part0 : (List.range' 0 12).all (periodBlock [2,17,7,3] 714 192 1356)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel714 : Nat.totient 714=192 ∧ ∀ a < 714, (unitsUpTo 714 a).card*714 ≤ a*192+1356 := by
  apply replayPeriod [2,17,7,3] 714 192 1356 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel714part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel770part0 : (List.range' 0 13).all (periodBlock [2,11,7,5] 770 240 1510)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel770 : Nat.totient 770=240 ∧ ∀ a < 770, (unitsUpTo 770 a).card*770 ≤ a*240+1510 := by
  apply replayPeriod [2,11,7,5] 770 240 1510 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel770part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel858part0 : (List.range' 0 14).all (periodBlock [2,13,11,3] 858 240 1506)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel858 : Nat.totient 858=240 ∧ ∀ a < 858, (unitsUpTo 858 a).card*858 ≤ a*240+1506 := by
  apply replayPeriod [2,13,11,3] 858 240 1506 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel858part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel910part0 : (List.range' 0 15).all (periodBlock [2,13,7,5] 910 288 2036)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel910 : Nat.totient 910=288 ∧ ∀ a < 910, (unitsUpTo 910 a).card*910 ≤ a*288+2036 := by
  apply replayPeriod [2,13,7,5] 910 288 2036 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel910part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel1122part0 : (List.range' 0 18).all (periodBlock [2,17,11,3] 1122 320 2140)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel1122 : Nat.totient 1122=320 ∧ ∀ a < 1122, (unitsUpTo 1122 a).card*1122 ≤ a*320+2140 := by
  apply replayPeriod [2,17,11,3] 1122 320 2140 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel1122part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel1190part0 : (List.range' 0 19).all (periodBlock [2,17,7,5] 1190 384 2318)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel1190 : Nat.totient 1190=384 ∧ ∀ a < 1190, (unitsUpTo 1190 a).card*1190 ≤ a*384+2318 := by
  apply replayPeriod [2,17,7,5] 1190 384 2318 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel1190part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel1326part0 : (List.range' 0 21).all (periodBlock [2,17,13,3] 1326 384 2712)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel1326 : Nat.totient 1326=384 ∧ ∀ a < 1326, (unitsUpTo 1326 a).card*1326 ≤ a*384+2712 := by
  apply replayPeriod [2,17,13,3] 1326 384 2712 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel1326part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel1430part0 : (List.range' 0 23).all (periodBlock [2,13,11,5] 1430 480 3090)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel1430 : Nat.totient 1430=480 ∧ ∀ a < 1430, (unitsUpTo 1430 a).card*1430 ≤ a*480+3090 := by
  apply replayPeriod [2,13,11,5] 1430 480 3090 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel1430part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel1870part0 : (List.range' 0 30).all (periodBlock [2,17,11,5] 1870 640 5200)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel1870 : Nat.totient 1870=640 ∧ ∀ a < 1870, (unitsUpTo 1870 a).card*1870 ≤ a*640+5200 := by
  apply replayPeriod [2,17,11,5] 1870 640 5200 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel1870part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel2002part0 : (List.range' 0 32).all (periodBlock [2,13,11,7] 2002 720 4772)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel2002 : Nat.totient 2002=720 ∧ ∀ a < 2002, (unitsUpTo 2002 a).card*2002 ≤ a*720+4772 := by
  apply replayPeriod [2,13,11,7] 2002 720 4772 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel2002part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel2210part0 : (List.range' 0 35).all (periodBlock [2,17,13,5] 2210 768 4682)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel2210 : Nat.totient 2210=768 ∧ ∀ a < 2210, (unitsUpTo 2210 a).card*2210 ≤ a*768+4682 := by
  apply replayPeriod [2,17,13,5] 2210 768 4682 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel2210part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel2310part0 : (List.range' 0 37).all (periodBlock [2,11,7,5,3] 2310 480 5820)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel2310 : Nat.totient 2310=480 ∧ ∀ a < 2310, (unitsUpTo 2310 a).card*2310 ≤ a*480+5820 := by
  apply replayPeriod [2,11,7,5,3] 2310 480 5820 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel2310part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel2618part0 : (List.range' 0 41).all (periodBlock [2,17,11,7] 2618 960 5980)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel2618 : Nat.totient 2618=960 ∧ ∀ a < 2618, (unitsUpTo 2618 a).card*2618 ≤ a*960+5980 := by
  apply replayPeriod [2,17,11,7] 2618 960 5980 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel2618part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel2730part0 : (List.range' 0 43).all (periodBlock [2,13,7,5,3] 2730 576 6756)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel2730 : Nat.totient 2730=576 ∧ ∀ a < 2730, (unitsUpTo 2730 a).card*2730 ≤ a*576+6756 := by
  apply replayPeriod [2,13,7,5,3] 2730 576 6756 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel2730part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel3094part0 : (List.range' 0 49).all (periodBlock [2,17,13,7] 3094 1152 7234)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel3094 : Nat.totient 3094=1152 ∧ ∀ a < 3094, (unitsUpTo 3094 a).card*3094 ≤ a*1152+7234 := by
  apply replayPeriod [2,17,13,7] 3094 1152 7234 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel3094part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel3570part0 : (List.range' 0 56).all (periodBlock [2,17,7,5,3] 3570 768 8658)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel3570 : Nat.totient 3570=768 ∧ ∀ a < 3570, (unitsUpTo 3570 a).card*3570 ≤ a*768+8658 := by
  apply replayPeriod [2,17,7,5,3] 3570 768 8658 (by decide) (by decide) (by decide) (by decide +kernel)
  exact wheel3570part0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel4290part0 : (List.range' 0 64).all (periodBlock [2,13,11,5,3] 4290 960 10860)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel4290part64 : (List.range' 64 4).all (periodBlock [2,13,11,5,3] 4290 960 10860)=true := by
  all_goals decide +kernel


theorem wheel4290 : Nat.totient 4290=960 ∧ ∀ a < 4290, (unitsUpTo 4290 a).card*4290 ≤ a*960+10860 := by
  apply replayPeriod [2,13,11,5,3] 4290 960 10860 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,13,11,5,3] 4290 960 10860
  exact (@cellsAppend test 0 64 4 wheel4290part0 wheel4290part64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel4862part0 : (List.range' 0 64).all (periodBlock [2,17,13,11] 4862 1920 12508)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel4862part64 : (List.range' 64 12).all (periodBlock [2,17,13,11] 4862 1920 12508)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel4862 : Nat.totient 4862=1920 ∧ ∀ a < 4862, (unitsUpTo 4862 a).card*4862 ≤ a*1920+12508 := by
  apply replayPeriod [2,17,13,11] 4862 1920 12508 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11] 4862 1920 12508
  exact (@cellsAppend test 0 64 12 wheel4862part0 wheel4862part64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel5610part0 : (List.range' 0 64).all (periodBlock [2,17,11,5,3] 5610 1280 16730)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel5610part64 : (List.range' 64 24).all (periodBlock [2,17,11,5,3] 5610 1280 16730)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel5610 : Nat.totient 5610=1280 ∧ ∀ a < 5610, (unitsUpTo 5610 a).card*5610 ≤ a*1280+16730 := by
  apply replayPeriod [2,17,11,5,3] 5610 1280 16730 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,11,5,3] 5610 1280 16730
  exact (@cellsAppend test 0 64 24 wheel5610part0 wheel5610part64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel6006part0 : (List.range' 0 64).all (periodBlock [2,13,11,7,3] 6006 1440 16890)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel6006part64 : (List.range' 64 30).all (periodBlock [2,13,11,7,3] 6006 1440 16890)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel6006 : Nat.totient 6006=1440 ∧ ∀ a < 6006, (unitsUpTo 6006 a).card*6006 ≤ a*1440+16890 := by
  apply replayPeriod [2,13,11,7,3] 6006 1440 16890 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,13,11,7,3] 6006 1440 16890
  exact (@cellsAppend test 0 64 30 wheel6006part0 wheel6006part64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel6630part0 : (List.range' 0 64).all (periodBlock [2,17,13,5,3] 6630 1536 21276)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel6630part64 : (List.range' 64 40).all (periodBlock [2,17,13,5,3] 6630 1536 21276)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel6630 : Nat.totient 6630=1536 ∧ ∀ a < 6630, (unitsUpTo 6630 a).card*6630 ≤ a*1536+21276 := by
  apply replayPeriod [2,17,13,5,3] 6630 1536 21276 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,5,3] 6630 1536 21276
  exact (@cellsAppend test 0 64 40 wheel6630part0 wheel6630part64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel7854part0 : (List.range' 0 64).all (periodBlock [2,17,11,7,3] 7854 1920 23112)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel7854part64 : (List.range' 64 59).all (periodBlock [2,17,11,7,3] 7854 1920 23112)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel7854 : Nat.totient 7854=1920 ∧ ∀ a < 7854, (unitsUpTo 7854 a).card*7854 ≤ a*1920+23112 := by
  apply replayPeriod [2,17,11,7,3] 7854 1920 23112 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,11,7,3] 7854 1920 23112
  exact (@cellsAppend test 0 64 59 wheel7854part0 wheel7854part64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel9282part0 : (List.range' 0 64).all (periodBlock [2,17,13,7,3] 9282 2304 25554)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel9282part64 : (List.range' 64 64).all (periodBlock [2,17,13,7,3] 9282 2304 25554)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel9282part128 : (List.range' 128 18).all (periodBlock [2,17,13,7,3] 9282 2304 25554)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel9282 : Nat.totient 9282=2304 ∧ ∀ a < 9282, (unitsUpTo 9282 a).card*9282 ≤ a*2304+25554 := by
  apply replayPeriod [2,17,13,7,3] 9282 2304 25554 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,7,3] 9282 2304 25554
  exact (@cellsAppend test 0 64 82 wheel9282part0 (@cellsAppend test 64 64 18 wheel9282part64 wheel9282part128))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel10010part0 : (List.range' 0 64).all (periodBlock [2,13,11,7,5] 10010 2880 30440)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel10010part64 : (List.range' 64 64).all (periodBlock [2,13,11,7,5] 10010 2880 30440)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel10010part128 : (List.range' 128 29).all (periodBlock [2,13,11,7,5] 10010 2880 30440)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel10010 : Nat.totient 10010=2880 ∧ ∀ a < 10010, (unitsUpTo 10010 a).card*10010 ≤ a*2880+30440 := by
  apply replayPeriod [2,13,11,7,5] 10010 2880 30440 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,13,11,7,5] 10010 2880 30440
  exact (@cellsAppend test 0 64 93 wheel10010part0 (@cellsAppend test 64 64 29 wheel10010part64 wheel10010part128))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel13090part0 : (List.range' 0 64).all (periodBlock [2,17,11,7,5] 13090 3840 44290)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel13090part64 : (List.range' 64 64).all (periodBlock [2,17,11,7,5] 13090 3840 44290)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel13090part128 : (List.range' 128 64).all (periodBlock [2,17,11,7,5] 13090 3840 44290)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel13090part192 : (List.range' 192 13).all (periodBlock [2,17,11,7,5] 13090 3840 44290)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel13090 : Nat.totient 13090=3840 ∧ ∀ a < 13090, (unitsUpTo 13090 a).card*13090 ≤ a*3840+44290 := by
  apply replayPeriod [2,17,11,7,5] 13090 3840 44290 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,11,7,5] 13090 3840 44290
  exact (@cellsAppend test 0 128 77 (@cellsAppend test 0 64 64 wheel13090part0 wheel13090part64) (@cellsAppend test 128 64 13 wheel13090part128 wheel13090part192))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel14586part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,3] 14586 3840 40866)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel14586part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,3] 14586 3840 40866)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel14586part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,3] 14586 3840 40866)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel14586part192 : (List.range' 192 36).all (periodBlock [2,17,13,11,3] 14586 3840 40866)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel14586 : Nat.totient 14586=3840 ∧ ∀ a < 14586, (unitsUpTo 14586 a).card*14586 ≤ a*3840+40866 := by
  apply replayPeriod [2,17,13,11,3] 14586 3840 40866 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,3] 14586 3840 40866
  exact (@cellsAppend test 0 128 100 (@cellsAppend test 0 64 64 wheel14586part0 wheel14586part64) (@cellsAppend test 128 64 36 wheel14586part128 wheel14586part192))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel15470part0 : (List.range' 0 64).all (periodBlock [2,17,13,7,5] 15470 4608 45876)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel15470part64 : (List.range' 64 64).all (periodBlock [2,17,13,7,5] 15470 4608 45876)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel15470part128 : (List.range' 128 64).all (periodBlock [2,17,13,7,5] 15470 4608 45876)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel15470part192 : (List.range' 192 50).all (periodBlock [2,17,13,7,5] 15470 4608 45876)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel15470 : Nat.totient 15470=4608 ∧ ∀ a < 15470, (unitsUpTo 15470 a).card*15470 ≤ a*4608+45876 := by
  apply replayPeriod [2,17,13,7,5] 15470 4608 45876 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,7,5] 15470 4608 45876
  exact (@cellsAppend test 0 128 114 (@cellsAppend test 0 64 64 wheel15470part0 wheel15470part64) (@cellsAppend test 128 64 50 wheel15470part128 wheel15470part192))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel24310part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,5] 24310 7680 84840)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel24310part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,5] 24310 7680 84840)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel24310part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,5] 24310 7680 84840)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel24310part192 : (List.range' 192 64).all (periodBlock [2,17,13,11,5] 24310 7680 84840)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel24310part256 : (List.range' 256 64).all (periodBlock [2,17,13,11,5] 24310 7680 84840)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel24310part320 : (List.range' 320 60).all (periodBlock [2,17,13,11,5] 24310 7680 84840)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel24310 : Nat.totient 24310=7680 ∧ ∀ a < 24310, (unitsUpTo 24310 a).card*24310 ≤ a*7680+84840 := by
  apply replayPeriod [2,17,13,11,5] 24310 7680 84840 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,5] 24310 7680 84840
  exact (@cellsAppend test 0 192 188 (@cellsAppend test 0 64 128 wheel24310part0 (@cellsAppend test 64 64 64 wheel24310part64 wheel24310part128)) (@cellsAppend test 192 64 124 wheel24310part192 (@cellsAppend test 256 64 60 wheel24310part256 wheel24310part320)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part0 : (List.range' 0 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part64 : (List.range' 64 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part128 : (List.range' 128 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part192 : (List.range' 192 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part256 : (List.range' 256 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part320 : (List.range' 320 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part384 : (List.range' 384 64).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel30030part448 : (List.range' 448 22).all (periodBlock [2,13,11,7,5,3] 30030 5760 106530)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel30030 : Nat.totient 30030=5760 ∧ ∀ a < 30030, (unitsUpTo 30030 a).card*30030 ≤ a*5760+106530 := by
  apply replayPeriod [2,13,11,7,5,3] 30030 5760 106530 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,13,11,7,5,3] 30030 5760 106530
  exact (@cellsAppend test 0 256 214 (@cellsAppend test 0 128 128 (@cellsAppend test 0 64 64 wheel30030part0 wheel30030part64) (@cellsAppend test 128 64 64 wheel30030part128 wheel30030part192)) (@cellsAppend test 256 128 86 (@cellsAppend test 256 64 64 wheel30030part256 wheel30030part320) (@cellsAppend test 384 64 22 wheel30030part384 wheel30030part448)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part192 : (List.range' 192 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part256 : (List.range' 256 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part320 : (List.range' 320 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part384 : (List.range' 384 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part448 : (List.range' 448 64).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel34034part512 : (List.range' 512 20).all (periodBlock [2,17,13,11,7] 34034 11520 116266)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel34034 : Nat.totient 34034=11520 ∧ ∀ a < 34034, (unitsUpTo 34034 a).card*34034 ≤ a*11520+116266 := by
  apply replayPeriod [2,17,13,11,7] 34034 11520 116266 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,7] 34034 11520 116266
  exact (@cellsAppend test 0 256 276 (@cellsAppend test 0 128 128 (@cellsAppend test 0 64 64 wheel34034part0 wheel34034part64) (@cellsAppend test 128 64 64 wheel34034part128 wheel34034part192)) (@cellsAppend test 256 128 148 (@cellsAppend test 256 64 64 wheel34034part256 wheel34034part320) (@cellsAppend test 384 64 84 wheel34034part384 (@cellsAppend test 448 64 20 wheel34034part448 wheel34034part512))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part0 : (List.range' 0 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part64 : (List.range' 64 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part128 : (List.range' 128 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part192 : (List.range' 192 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part256 : (List.range' 256 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part320 : (List.range' 320 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part384 : (List.range' 384 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part448 : (List.range' 448 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part512 : (List.range' 512 64).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel39270part576 : (List.range' 576 38).all (periodBlock [2,17,11,7,5,3] 39270 7680 150870)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel39270 : Nat.totient 39270=7680 ∧ ∀ a < 39270, (unitsUpTo 39270 a).card*39270 ≤ a*7680+150870 := by
  apply replayPeriod [2,17,11,7,5,3] 39270 7680 150870 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,11,7,5,3] 39270 7680 150870
  exact (@cellsAppend test 0 320 294 (@cellsAppend test 0 128 192 (@cellsAppend test 0 64 64 wheel39270part0 wheel39270part64) (@cellsAppend test 128 64 128 wheel39270part128 (@cellsAppend test 192 64 64 wheel39270part192 wheel39270part256))) (@cellsAppend test 320 128 166 (@cellsAppend test 320 64 64 wheel39270part320 wheel39270part384) (@cellsAppend test 448 64 102 wheel39270part448 (@cellsAppend test 512 64 38 wheel39270part512 wheel39270part576))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part0 : (List.range' 0 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part64 : (List.range' 64 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part128 : (List.range' 128 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part192 : (List.range' 192 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part256 : (List.range' 256 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part320 : (List.range' 320 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part384 : (List.range' 384 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part448 : (List.range' 448 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part512 : (List.range' 512 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part576 : (List.range' 576 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part640 : (List.range' 640 64).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel46410part704 : (List.range' 704 22).all (periodBlock [2,17,13,7,5,3] 46410 9216 178902)=true := by
  iterate 1 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel46410 : Nat.totient 46410=9216 ∧ ∀ a < 46410, (unitsUpTo 46410 a).card*46410 ≤ a*9216+178902 := by
  apply replayPeriod [2,17,13,7,5,3] 46410 9216 178902 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,7,5,3] 46410 9216 178902
  exact (@cellsAppend test 0 384 342 (@cellsAppend test 0 192 192 (@cellsAppend test 0 64 128 wheel46410part0 (@cellsAppend test 64 64 64 wheel46410part64 wheel46410part128)) (@cellsAppend test 192 64 128 wheel46410part192 (@cellsAppend test 256 64 64 wheel46410part256 wheel46410part320))) (@cellsAppend test 384 192 150 (@cellsAppend test 384 64 128 wheel46410part384 (@cellsAppend test 448 64 64 wheel46410part448 wheel46410part512)) (@cellsAppend test 576 64 86 wheel46410part576 (@cellsAppend test 640 64 22 wheel46410part640 wheel46410part704))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part192 : (List.range' 192 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part256 : (List.range' 256 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part320 : (List.range' 320 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part384 : (List.range' 384 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part448 : (List.range' 448 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part512 : (List.range' 512 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part576 : (List.range' 576 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part640 : (List.range' 640 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part704 : (List.range' 704 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part768 : (List.range' 768 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part832 : (List.range' 832 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part896 : (List.range' 896 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part960 : (List.range' 960 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part1024 : (List.range' 1024 64).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel72930part1088 : (List.range' 1088 52).all (periodBlock [2,17,13,11,5,3] 72930 15360 324180)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel72930 : Nat.totient 72930=15360 ∧ ∀ a < 72930, (unitsUpTo 72930 a).card*72930 ≤ a*15360+324180 := by
  apply replayPeriod [2,17,13,11,5,3] 72930 15360 324180 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,5,3] 72930 15360 324180
  exact (@cellsAppend test 0 576 564 (@cellsAppend test 0 256 320 (@cellsAppend test 0 128 128 (@cellsAppend test 0 64 64 wheel72930part0 wheel72930part64) (@cellsAppend test 128 64 64 wheel72930part128 wheel72930part192)) (@cellsAppend test 256 128 192 (@cellsAppend test 256 64 64 wheel72930part256 wheel72930part320) (@cellsAppend test 384 64 128 wheel72930part384 (@cellsAppend test 448 64 64 wheel72930part448 wheel72930part512)))) (@cellsAppend test 576 256 308 (@cellsAppend test 576 128 128 (@cellsAppend test 576 64 64 wheel72930part576 wheel72930part640) (@cellsAppend test 704 64 64 wheel72930part704 wheel72930part768)) (@cellsAppend test 832 128 180 (@cellsAppend test 832 64 64 wheel72930part832 wheel72930part896) (@cellsAppend test 960 64 116 wheel72930part960 (@cellsAppend test 1024 64 52 wheel72930part1024 wheel72930part1088)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part192 : (List.range' 192 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part256 : (List.range' 256 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part320 : (List.range' 320 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part384 : (List.range' 384 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part448 : (List.range' 448 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part512 : (List.range' 512 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part576 : (List.range' 576 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part640 : (List.range' 640 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part704 : (List.range' 704 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part768 : (List.range' 768 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part832 : (List.range' 832 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part896 : (List.range' 896 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part960 : (List.range' 960 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1024 : (List.range' 1024 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1088 : (List.range' 1088 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1152 : (List.range' 1152 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1216 : (List.range' 1216 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1280 : (List.range' 1280 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1344 : (List.range' 1344 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1408 : (List.range' 1408 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1472 : (List.range' 1472 64).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel102102part1536 : (List.range' 1536 60).all (periodBlock [2,17,13,11,7,3] 102102 23040 448782)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel102102 : Nat.totient 102102=23040 ∧ ∀ a < 102102, (unitsUpTo 102102 a).card*102102 ≤ a*23040+448782 := by
  apply replayPeriod [2,17,13,11,7,3] 102102 23040 448782 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,7,3] 102102 23040 448782
  exact (@cellsAppend test 0 768 828 (@cellsAppend test 0 384 384 (@cellsAppend test 0 192 192 (@cellsAppend test 0 64 128 wheel102102part0 (@cellsAppend test 64 64 64 wheel102102part64 wheel102102part128)) (@cellsAppend test 192 64 128 wheel102102part192 (@cellsAppend test 256 64 64 wheel102102part256 wheel102102part320))) (@cellsAppend test 384 192 192 (@cellsAppend test 384 64 128 wheel102102part384 (@cellsAppend test 448 64 64 wheel102102part448 wheel102102part512)) (@cellsAppend test 576 64 128 wheel102102part576 (@cellsAppend test 640 64 64 wheel102102part640 wheel102102part704)))) (@cellsAppend test 768 384 444 (@cellsAppend test 768 192 192 (@cellsAppend test 768 64 128 wheel102102part768 (@cellsAppend test 832 64 64 wheel102102part832 wheel102102part896)) (@cellsAppend test 960 64 128 wheel102102part960 (@cellsAppend test 1024 64 64 wheel102102part1024 wheel102102part1088))) (@cellsAppend test 1152 192 252 (@cellsAppend test 1152 64 128 wheel102102part1152 (@cellsAppend test 1216 64 64 wheel102102part1216 wheel102102part1280)) (@cellsAppend test 1344 128 124 (@cellsAppend test 1344 64 64 wheel102102part1344 wheel102102part1408) (@cellsAppend test 1472 64 60 wheel102102part1472 wheel102102part1536)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part192 : (List.range' 192 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part256 : (List.range' 256 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part320 : (List.range' 320 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part384 : (List.range' 384 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part448 : (List.range' 448 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part512 : (List.range' 512 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part576 : (List.range' 576 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part640 : (List.range' 640 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part704 : (List.range' 704 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part768 : (List.range' 768 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part832 : (List.range' 832 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part896 : (List.range' 896 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part960 : (List.range' 960 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1024 : (List.range' 1024 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1088 : (List.range' 1088 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1152 : (List.range' 1152 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1216 : (List.range' 1216 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1280 : (List.range' 1280 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1344 : (List.range' 1344 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1408 : (List.range' 1408 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1472 : (List.range' 1472 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1536 : (List.range' 1536 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1600 : (List.range' 1600 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1664 : (List.range' 1664 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1728 : (List.range' 1728 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1792 : (List.range' 1792 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1856 : (List.range' 1856 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1920 : (List.range' 1920 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part1984 : (List.range' 1984 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2048 : (List.range' 2048 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2112 : (List.range' 2112 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2176 : (List.range' 2176 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2240 : (List.range' 2240 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2304 : (List.range' 2304 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2368 : (List.range' 2368 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2432 : (List.range' 2432 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2496 : (List.range' 2496 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2560 : (List.range' 2560 64).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel170170part2624 : (List.range' 2624 35).all (periodBlock [2,17,13,11,7,5] 170170 46080 755880)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel170170 : Nat.totient 170170=46080 ∧ ∀ a < 170170, (unitsUpTo 170170 a).card*170170 ≤ a*46080+755880 := by
  apply replayPeriod [2,17,13,11,7,5] 170170 46080 755880 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,7,5] 170170 46080 755880
  exact (@cellsAppend test 0 1344 1315 (@cellsAppend test 0 640 704 (@cellsAppend test 0 320 320 (@cellsAppend test 0 128 192 (@cellsAppend test 0 64 64 wheel170170part0 wheel170170part64) (@cellsAppend test 128 64 128 wheel170170part128 (@cellsAppend test 192 64 64 wheel170170part192 wheel170170part256))) (@cellsAppend test 320 128 192 (@cellsAppend test 320 64 64 wheel170170part320 wheel170170part384) (@cellsAppend test 448 64 128 wheel170170part448 (@cellsAppend test 512 64 64 wheel170170part512 wheel170170part576)))) (@cellsAppend test 640 320 384 (@cellsAppend test 640 128 192 (@cellsAppend test 640 64 64 wheel170170part640 wheel170170part704) (@cellsAppend test 768 64 128 wheel170170part768 (@cellsAppend test 832 64 64 wheel170170part832 wheel170170part896))) (@cellsAppend test 960 192 192 (@cellsAppend test 960 64 128 wheel170170part960 (@cellsAppend test 1024 64 64 wheel170170part1024 wheel170170part1088)) (@cellsAppend test 1152 64 128 wheel170170part1152 (@cellsAppend test 1216 64 64 wheel170170part1216 wheel170170part1280))))) (@cellsAppend test 1344 640 675 (@cellsAppend test 1344 320 320 (@cellsAppend test 1344 128 192 (@cellsAppend test 1344 64 64 wheel170170part1344 wheel170170part1408) (@cellsAppend test 1472 64 128 wheel170170part1472 (@cellsAppend test 1536 64 64 wheel170170part1536 wheel170170part1600))) (@cellsAppend test 1664 128 192 (@cellsAppend test 1664 64 64 wheel170170part1664 wheel170170part1728) (@cellsAppend test 1792 64 128 wheel170170part1792 (@cellsAppend test 1856 64 64 wheel170170part1856 wheel170170part1920)))) (@cellsAppend test 1984 320 355 (@cellsAppend test 1984 128 192 (@cellsAppend test 1984 64 64 wheel170170part1984 wheel170170part2048) (@cellsAppend test 2112 64 128 wheel170170part2112 (@cellsAppend test 2176 64 64 wheel170170part2176 wheel170170part2240))) (@cellsAppend test 2304 192 163 (@cellsAppend test 2304 64 128 wheel170170part2304 (@cellsAppend test 2368 64 64 wheel170170part2368 wheel170170part2432)) (@cellsAppend test 2496 64 99 wheel170170part2496 (@cellsAppend test 2560 64 35 wheel170170part2560 wheel170170part2624))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part0 : (List.range' 0 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part64 : (List.range' 64 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part128 : (List.range' 128 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part192 : (List.range' 192 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part256 : (List.range' 256 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part320 : (List.range' 320 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part384 : (List.range' 384 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part448 : (List.range' 448 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part512 : (List.range' 512 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part576 : (List.range' 576 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part640 : (List.range' 640 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part704 : (List.range' 704 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part768 : (List.range' 768 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part832 : (List.range' 832 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part896 : (List.range' 896 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part960 : (List.range' 960 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1024 : (List.range' 1024 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1088 : (List.range' 1088 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1152 : (List.range' 1152 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1216 : (List.range' 1216 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1280 : (List.range' 1280 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1344 : (List.range' 1344 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1408 : (List.range' 1408 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1472 : (List.range' 1472 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1536 : (List.range' 1536 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1600 : (List.range' 1600 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1664 : (List.range' 1664 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1728 : (List.range' 1728 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1792 : (List.range' 1792 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1856 : (List.range' 1856 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1920 : (List.range' 1920 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part1984 : (List.range' 1984 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2048 : (List.range' 2048 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2112 : (List.range' 2112 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2176 : (List.range' 2176 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2240 : (List.range' 2240 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2304 : (List.range' 2304 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2368 : (List.range' 2368 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2432 : (List.range' 2432 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2496 : (List.range' 2496 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2560 : (List.range' 2560 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2624 : (List.range' 2624 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2688 : (List.range' 2688 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2752 : (List.range' 2752 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2816 : (List.range' 2816 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2880 : (List.range' 2880 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part2944 : (List.range' 2944 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3008 : (List.range' 3008 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3072 : (List.range' 3072 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3136 : (List.range' 3136 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3200 : (List.range' 3200 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3264 : (List.range' 3264 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3328 : (List.range' 3328 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3392 : (List.range' 3392 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3456 : (List.range' 3456 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3520 : (List.range' 3520 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3584 : (List.range' 3584 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3648 : (List.range' 3648 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3712 : (List.range' 3712 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3776 : (List.range' 3776 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3840 : (List.range' 3840 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3904 : (List.range' 3904 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part3968 : (List.range' 3968 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4032 : (List.range' 4032 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4096 : (List.range' 4096 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4160 : (List.range' 4160 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4224 : (List.range' 4224 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4288 : (List.range' 4288 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4352 : (List.range' 4352 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4416 : (List.range' 4416 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4480 : (List.range' 4480 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4544 : (List.range' 4544 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4608 : (List.range' 4608 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4672 : (List.range' 4672 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4736 : (List.range' 4736 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4800 : (List.range' 4800 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4864 : (List.range' 4864 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4928 : (List.range' 4928 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part4992 : (List.range' 4992 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5056 : (List.range' 5056 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5120 : (List.range' 5120 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5184 : (List.range' 5184 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5248 : (List.range' 5248 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5312 : (List.range' 5312 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5376 : (List.range' 5376 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5440 : (List.range' 5440 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5504 : (List.range' 5504 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5568 : (List.range' 5568 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5632 : (List.range' 5632 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5696 : (List.range' 5696 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5760 : (List.range' 5760 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5824 : (List.range' 5824 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5888 : (List.range' 5888 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part5952 : (List.range' 5952 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6016 : (List.range' 6016 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6080 : (List.range' 6080 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6144 : (List.range' 6144 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6208 : (List.range' 6208 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6272 : (List.range' 6272 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6336 : (List.range' 6336 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6400 : (List.range' 6400 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6464 : (List.range' 6464 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6528 : (List.range' 6528 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6592 : (List.range' 6592 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6656 : (List.range' 6656 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6720 : (List.range' 6720 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6784 : (List.range' 6784 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6848 : (List.range' 6848 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6912 : (List.range' 6912 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part6976 : (List.range' 6976 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7040 : (List.range' 7040 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7104 : (List.range' 7104 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7168 : (List.range' 7168 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7232 : (List.range' 7232 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7296 : (List.range' 7296 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7360 : (List.range' 7360 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7424 : (List.range' 7424 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7488 : (List.range' 7488 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7552 : (List.range' 7552 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7616 : (List.range' 7616 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7680 : (List.range' 7680 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7744 : (List.range' 7744 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7808 : (List.range' 7808 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7872 : (List.range' 7872 64).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem wheel510510part7936 : (List.range' 7936 41).all (periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560)=true := by
  iterate 2 (all_goals apply halfBlocks)
  all_goals decide +kernel


theorem wheel510510 : Nat.totient 510510=92160 ∧ ∀ a < 510510, (unitsUpTo 510510 a).card*510510 ≤ a*92160+2776560 := by
  apply replayPeriod [2,17,13,11,7,5,3] 510510 92160 2776560 (by decide) (by decide) (by decide) (by decide +kernel)
  let test := periodBlock [2,17,13,11,7,5,3] 510510 92160 2776560
  exact (@cellsAppend test 0 3968 4009 (@cellsAppend test 0 1984 1984 (@cellsAppend test 0 960 1024 (@cellsAppend test 0 448 512 (@cellsAppend test 0 192 256 (@cellsAppend test 0 64 128 wheel510510part0 (@cellsAppend test 64 64 64 wheel510510part64 wheel510510part128)) (@cellsAppend test 192 128 128 (@cellsAppend test 192 64 64 wheel510510part192 wheel510510part256) (@cellsAppend test 320 64 64 wheel510510part320 wheel510510part384))) (@cellsAppend test 448 256 256 (@cellsAppend test 448 128 128 (@cellsAppend test 448 64 64 wheel510510part448 wheel510510part512) (@cellsAppend test 576 64 64 wheel510510part576 wheel510510part640)) (@cellsAppend test 704 128 128 (@cellsAppend test 704 64 64 wheel510510part704 wheel510510part768) (@cellsAppend test 832 64 64 wheel510510part832 wheel510510part896)))) (@cellsAppend test 960 512 512 (@cellsAppend test 960 256 256 (@cellsAppend test 960 128 128 (@cellsAppend test 960 64 64 wheel510510part960 wheel510510part1024) (@cellsAppend test 1088 64 64 wheel510510part1088 wheel510510part1152)) (@cellsAppend test 1216 128 128 (@cellsAppend test 1216 64 64 wheel510510part1216 wheel510510part1280) (@cellsAppend test 1344 64 64 wheel510510part1344 wheel510510part1408))) (@cellsAppend test 1472 256 256 (@cellsAppend test 1472 128 128 (@cellsAppend test 1472 64 64 wheel510510part1472 wheel510510part1536) (@cellsAppend test 1600 64 64 wheel510510part1600 wheel510510part1664)) (@cellsAppend test 1728 128 128 (@cellsAppend test 1728 64 64 wheel510510part1728 wheel510510part1792) (@cellsAppend test 1856 64 64 wheel510510part1856 wheel510510part1920))))) (@cellsAppend test 1984 960 1024 (@cellsAppend test 1984 448 512 (@cellsAppend test 1984 192 256 (@cellsAppend test 1984 64 128 wheel510510part1984 (@cellsAppend test 2048 64 64 wheel510510part2048 wheel510510part2112)) (@cellsAppend test 2176 128 128 (@cellsAppend test 2176 64 64 wheel510510part2176 wheel510510part2240) (@cellsAppend test 2304 64 64 wheel510510part2304 wheel510510part2368))) (@cellsAppend test 2432 256 256 (@cellsAppend test 2432 128 128 (@cellsAppend test 2432 64 64 wheel510510part2432 wheel510510part2496) (@cellsAppend test 2560 64 64 wheel510510part2560 wheel510510part2624)) (@cellsAppend test 2688 128 128 (@cellsAppend test 2688 64 64 wheel510510part2688 wheel510510part2752) (@cellsAppend test 2816 64 64 wheel510510part2816 wheel510510part2880)))) (@cellsAppend test 2944 512 512 (@cellsAppend test 2944 256 256 (@cellsAppend test 2944 128 128 (@cellsAppend test 2944 64 64 wheel510510part2944 wheel510510part3008) (@cellsAppend test 3072 64 64 wheel510510part3072 wheel510510part3136)) (@cellsAppend test 3200 128 128 (@cellsAppend test 3200 64 64 wheel510510part3200 wheel510510part3264) (@cellsAppend test 3328 64 64 wheel510510part3328 wheel510510part3392))) (@cellsAppend test 3456 256 256 (@cellsAppend test 3456 128 128 (@cellsAppend test 3456 64 64 wheel510510part3456 wheel510510part3520) (@cellsAppend test 3584 64 64 wheel510510part3584 wheel510510part3648)) (@cellsAppend test 3712 128 128 (@cellsAppend test 3712 64 64 wheel510510part3712 wheel510510part3776) (@cellsAppend test 3840 64 64 wheel510510part3840 wheel510510part3904)))))) (@cellsAppend test 3968 1984 2025 (@cellsAppend test 3968 960 1024 (@cellsAppend test 3968 448 512 (@cellsAppend test 3968 192 256 (@cellsAppend test 3968 64 128 wheel510510part3968 (@cellsAppend test 4032 64 64 wheel510510part4032 wheel510510part4096)) (@cellsAppend test 4160 128 128 (@cellsAppend test 4160 64 64 wheel510510part4160 wheel510510part4224) (@cellsAppend test 4288 64 64 wheel510510part4288 wheel510510part4352))) (@cellsAppend test 4416 256 256 (@cellsAppend test 4416 128 128 (@cellsAppend test 4416 64 64 wheel510510part4416 wheel510510part4480) (@cellsAppend test 4544 64 64 wheel510510part4544 wheel510510part4608)) (@cellsAppend test 4672 128 128 (@cellsAppend test 4672 64 64 wheel510510part4672 wheel510510part4736) (@cellsAppend test 4800 64 64 wheel510510part4800 wheel510510part4864)))) (@cellsAppend test 4928 512 512 (@cellsAppend test 4928 256 256 (@cellsAppend test 4928 128 128 (@cellsAppend test 4928 64 64 wheel510510part4928 wheel510510part4992) (@cellsAppend test 5056 64 64 wheel510510part5056 wheel510510part5120)) (@cellsAppend test 5184 128 128 (@cellsAppend test 5184 64 64 wheel510510part5184 wheel510510part5248) (@cellsAppend test 5312 64 64 wheel510510part5312 wheel510510part5376))) (@cellsAppend test 5440 256 256 (@cellsAppend test 5440 128 128 (@cellsAppend test 5440 64 64 wheel510510part5440 wheel510510part5504) (@cellsAppend test 5568 64 64 wheel510510part5568 wheel510510part5632)) (@cellsAppend test 5696 128 128 (@cellsAppend test 5696 64 64 wheel510510part5696 wheel510510part5760) (@cellsAppend test 5824 64 64 wheel510510part5824 wheel510510part5888))))) (@cellsAppend test 5952 1024 1001 (@cellsAppend test 5952 512 512 (@cellsAppend test 5952 256 256 (@cellsAppend test 5952 128 128 (@cellsAppend test 5952 64 64 wheel510510part5952 wheel510510part6016) (@cellsAppend test 6080 64 64 wheel510510part6080 wheel510510part6144)) (@cellsAppend test 6208 128 128 (@cellsAppend test 6208 64 64 wheel510510part6208 wheel510510part6272) (@cellsAppend test 6336 64 64 wheel510510part6336 wheel510510part6400))) (@cellsAppend test 6464 256 256 (@cellsAppend test 6464 128 128 (@cellsAppend test 6464 64 64 wheel510510part6464 wheel510510part6528) (@cellsAppend test 6592 64 64 wheel510510part6592 wheel510510part6656)) (@cellsAppend test 6720 128 128 (@cellsAppend test 6720 64 64 wheel510510part6720 wheel510510part6784) (@cellsAppend test 6848 64 64 wheel510510part6848 wheel510510part6912)))) (@cellsAppend test 6976 512 489 (@cellsAppend test 6976 256 256 (@cellsAppend test 6976 128 128 (@cellsAppend test 6976 64 64 wheel510510part6976 wheel510510part7040) (@cellsAppend test 7104 64 64 wheel510510part7104 wheel510510part7168)) (@cellsAppend test 7232 128 128 (@cellsAppend test 7232 64 64 wheel510510part7232 wheel510510part7296) (@cellsAppend test 7360 64 64 wheel510510part7360 wheel510510part7424))) (@cellsAppend test 7488 256 233 (@cellsAppend test 7488 128 128 (@cellsAppend test 7488 64 64 wheel510510part7488 wheel510510part7552) (@cellsAppend test 7616 64 64 wheel510510part7616 wheel510510part7680)) (@cellsAppend test 7744 128 105 (@cellsAppend test 7744 64 64 wheel510510part7744 wheel510510part7808) (@cellsAppend test 7872 64 41 wheel510510part7872 wheel510510part7936)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x1 : validRow [] [7,5,3] 7 17 19 99356 48 318 102189042 3060196 ⟨24839,25000,45752143,1493189⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x3 : validRow [3] [7,5] 7 17 19 94051 24 88 102189042 3060196 ⟨94051,150000,22888572,750109⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x5 : validRow [5] [7,3] 7 13 17 97326 12 48 102189042 3060196 ⟨48663,62500,11457143,390045⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x7 : validRow [7] [5,3] 7 13 17 98344 8 28 102189042 3060196 ⟨36879,43750,7642381,264939⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x15 : validRow [5,3] [7] 7 13 17 91663 6 12 102189042 3060196 ⟨91663,187500,5735715,200470⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x21 : validRow [7,3] [5] 7 13 17 92780 4 8 102189042 3060196 ⟨4639,8750,3829524,139663⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x35 : validRow [7,5] [3] 7 13 17 95044 2 4 102189042 3060196 ⟨71283,109375,1921429,76909⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature3x105 : validRow [7,5,3] [] 7 11 13 73249 1 1 102189042 3060196 ⟨73249,218750,964881,42448⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x1 : validRow [] [11,7,5,3] 11 19 23 99407 480 5820 93098132 2233749 ⟨99407,100000,41621429,1042507⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x3 : validRow [3] [11,7,5] 11 17 19 96565 240 1510 93098132 2233749 ⟨19313,30000,20828247,528317⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x5 : validRow [5] [11,7,3] 11 17 19 98583 120 984 93098132 2233749 ⟨98583,125000,10442858,292761⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x7 : validRow [7] [11,5,3] 11 17 19 99121 80 530 93098132 2233749 ⟨297363,350000,6966559,200036⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x11 : validRow [11] [7,5,3] 11 17 19 99356 48 318 93098132 2233749 ⟨24839,27500,4193702,133126⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x15 : validRow [5,3] [11,7] 11 17 19 92245 60 218 93098132 2233749 ⟨18449,37500,5230195,152690⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x21 : validRow [7,3] [11,5] 11 17 19 93281 40 160 93098132 2233749 ⟨93281,175000,3499568,113859⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x33 : validRow [11,3] [7,5] 11 17 19 94051 24 88 93098132 2233749 ⟨94051,165000,2109351,77359⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x35 : validRow [7,5] [11,3] 11 17 19 95384 20 76 93098132 2233749 ⟨71538,109375,1760390,67068⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x55 : validRow [11,5] [7,3] 11 13 17 97326 12 48 93098132 2233749 ⟨48663,68750,1067533,50818⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x77 : validRow [11,7] [5,3] 11 13 17 98344 8 28 93098132 2233749 ⟨36879,48125,715975,37917⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x105 : validRow [7,5,3] [11] 11 13 17 84865 10 20 93098132 2233749 ⟨16973,43750,888529,41028⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x165 : validRow [11,5,3] [7] 11 13 17 91663 6 12 93098132 2233749 ⟨8333,18750,540910,31891⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x231 : validRow [11,7,3] [5] 11 13 17 92780 4 8 93098132 2233749 ⟨4639,9625,366321,26597⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x385 : validRow [11,7,5] [3] 11 13 17 95044 2 4 93098132 2233749 ⟨142566,240625,189827,19529⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature4x1155 : validRow [11,7,5,3] [] 11 11 13 73249 1 1 93098132 2233749 ⟨6659,21875,99081,13620⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x1 : validRow [] [13,11,7,5,3] 13 23 29 99448 5760 106530 85405824 1642033 ⟨12431,12500,38450325,761210⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x3 : validRow [3] [13,11,7,5] 13 19 23 98207 2880 30440 85405824 1642033 ⟨98207,150000,19256844,398403⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x5 : validRow [5] [13,11,7,3] 13 19 23 99210 1440 16890 85405824 1642033 ⟨9921,12500,9660715,228634⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x7 : validRow [7] [13,11,5,3] 13 19 23 99312 960 10860 85405824 1642033 ⟨18621,21875,6456894,166973⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x11 : validRow [11] [13,7,5,3] 13 19 23 99389 576 6756 85405824 1642033 ⟨99389,110000,3898032,120881⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x13 : validRow [13] [11,7,5,3] 13 19 23 99407 480 5820 85405824 1642033 ⟨298221,325000,3259791,110561⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x15 : validRow [5,3] [13,11,7] 13 19 23 92654 720 4772 85405824 1642033 ⟨46327,93750,4854796,133337⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x21 : validRow [7,3] [13,11,5] 13 19 23 93633 480 3090 85405824 1642033 ⟨93633,175000,3250825,101276⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x33 : validRow [11,3] [13,7,5] 13 17 19 95799 288 2036 85405824 1642033 ⟨2903,5000,1974016,80950⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x39 : validRow [13,3] [11,7,5] 13 17 19 96565 240 1510 85405824 1642033 ⟨19313,32500,1647428,69542⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x35 : validRow [7,5] [13,11,3] 13 17 19 96923 240 1506 85405824 1642033 ⟨290769,437500,1642283,65311⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x55 : validRow [11,5] [13,7,3] 13 17 19 98271 144 912 85405824 1642033 ⟨98271,137500,1000800,52422⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x65 : validRow [13,5] [11,7,3] 13 17 19 98583 120 984 85405824 1642033 ⟨295749,406250,852448,59454⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x77 : validRow [11,7] [13,5,3] 13 17 19 98928 96 696 85405824 1642033 ⟨37098,48125,683977,49325⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x91 : validRow [13,7] [11,5,3] 13 17 19 99121 80 530 85405824 1642033 ⟨892089,1137500,572953,43651⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x143 : validRow [13,11] [7,5,3] 13 17 19 99356 48 318 85405824 1642033 ⟨74517,89375,357538,37970⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x105 : validRow [7,5,3] [13,11] 13 17 19 90458 120 460 85405824 1642033 ⟨45229,109375,839411,47994⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x165 : validRow [11,5,3] [13,7] 13 17 19 91995 72 274 85405824 1642033 ⟨6133,13750,517158,40356⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x195 : validRow [13,5,3] [11,7] 13 17 19 92245 60 218 85405824 1642033 ⟨18449,40625,434991,37072⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x231 : validRow [11,7,3] [13,5] 13 17 19 93065 48 176 85405824 1642033 ⟨2659,5500,353527,34397⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x273 : validRow [13,7,3] [11,5] 13 17 19 93281 40 160 85405824 1642033 ⟨279843,568750,302764,35635⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x429 : validRow [13,11,3] [7,5] 13 17 19 94051 24 88 85405824 1642033 ⟨94051,178750,191269,29596⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x385 : validRow [11,7,5] [13,3] 13 17 19 95237 24 96 85405824 1642033 ⟨285711,481250,190610,29048⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x455 : validRow [13,7,5] [11,3] 13 17 19 95384 20 76 85405824 1642033 ⟨858456,1421875,161989,26896⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x715 : validRow [13,11,5] [7,3] 13 13 17 97326 12 48 85405824 1642033 ⟨291978,446875,108492,25792⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x1001 : validRow [13,11,7] [5,3] 13 13 17 98344 8 28 85405824 1642033 ⟨442548,625625,76614,20859⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x1155 : validRow [11,7,5,3] [13] 13 13 17 81184 12 24 85405824 1642033 ⟨81184,240625,102998,21070⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x1365 : validRow [13,7,5,3] [11] 13 13 17 84865 10 20 85405824 1642033 ⟨101838,284375,89328,20545⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x2145 : validRow [13,11,5,3] [7] 13 13 17 91663 6 12 85405824 1642033 ⟨1282,3125,61389,18984⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x3003 : validRow [13,11,7,3] [5] 13 13 17 92780 4 8 85405824 1642033 ⟨55668,125125,46641,17538⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x5005 : validRow [13,11,7,5] [3] 13 13 17 95044 2 4 85405824 1642033 ⟨1710792,3128125,29987,14465⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature5x15015 : validRow [13,11,7,5,3] [] 13 12 13 73249 1 1 85405824 1642033 ⟨79908,284375,19161,10789⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1 : validRow [] [17,13,11,7,5,3] 17 23 29 99669 92160 2776560 79523471 1296012 ⟨99669,100000,36241042,631610⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x3 : validRow [3] [17,13,11,7,5] 17 23 29 98897 46080 755880 79523471 1296012 ⟨98897,150000,18163584,340791⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x5 : validRow [5] [17,13,11,7,3] 17 23 29 99235 23040 448782 79523471 1296012 ⟨19847,25000,9136154,215478⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x7 : validRow [7] [17,13,11,5,3] 17 23 29 99334 15360 324180 79523471 1296012 ⟨149001,175000,6128640,174297⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x11 : validRow [11] [17,13,7,5,3] 17 23 29 99408 9216 178902 79523471 1296012 ⟨6213,6875,3706878,128481⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x13 : validRow [13] [17,11,7,5,3] 17 23 29 99426 7680 150870 79523471 1296012 ⟨149139,162500,3104803,119647⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x17 : validRow [17] [13,11,7,5,3] 17 23 29 99448 5760 106530 79523471 1296012 ⟨49724,53125,2345254,103040⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x15 : validRow [5,3] [17,13,11,7] 17 23 29 92896 11520 116266 79523471 1296012 ⟨23224,46875,4598539,130111⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x21 : validRow [7,3] [17,13,11,5] 17 19 23 94654 7680 84840 79523471 1296012 ⟨6761,12500,3096004,111023⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x33 : validRow [11,3] [17,13,7,5] 17 19 23 97012 4608 45876 79523471 1296012 ⟨24253,41250,1879391,84037⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x39 : validRow [13,3] [17,11,7,5] 17 19 23 97554 3840 44290 79523471 1296012 ⟨48777,81250,1588966,88189⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x51 : validRow [17,3] [13,11,7,5] 17 19 23 98207 2880 30440 79523471 1296012 ⟨98207,159375,1204308,76169⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x35 : validRow [7,5] [17,13,11,3] 17 19 23 97808 3840 40866 79523471 1296012 ⟨73356,109375,1574422,76785⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x55 : validRow [11,5] [17,13,7,3] 17 19 23 98766 2304 25554 79523471 1296012 ⟨49383,68750,971454,67442⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x65 : validRow [13,5] [17,11,7,3] 17 19 23 98988 1920 23112 79523471 1296012 ⟨148482,203125,825757,69107⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x85 : validRow [17,5] [13,11,7,3] 17 19 23 99210 1440 16890 79523471 1296012 ⟨39684,53125,634447,63874⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x77 : validRow [11,7] [17,13,5,3] 17 19 23 99234 1536 21276 79523471 1296012 ⟨148851,192500,681978,72319⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x91 : validRow [13,7] [17,11,5,3] 17 19 23 99285 1280 16730 79523471 1296012 ⟨178713,227500,576014,66398⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x119 : validRow [17,7] [13,11,5,3] 17 19 23 99312 960 10860 79523471 1296012 ⟨297936,371875,439382,55669⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x143 : validRow [13,11] [17,7,5,3] 17 19 23 99365 768 8658 79523471 1296012 ⟨59619,71500,361506,52504⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x187 : validRow [17,11] [13,7,5,3] 17 19 23 99389 576 6756 79523471 1296012 ⟨99389,116875,287525,52422⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x221 : validRow [17,13] [11,7,5,3] 17 19 23 99407 480 5820 79523471 1296012 ⟨596442,690625,251035,52778⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x105 : validRow [7,5,3] [17,13,11] 17 19 23 91069 1920 12508 79523471 1296012 ⟨91069,218750,816505,61424⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x165 : validRow [11,5,3] [17,13,7] 17 19 23 92103 1152 7234 79523471 1296012 ⟨2791,6250,509766,52669⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x195 : validRow [13,5,3] [17,11,7] 17 19 23 92351 960 5980 79523471 1296012 ⟨92351,203125,433200,50571⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x255 : validRow [17,5,3] [13,11,7] 17 19 23 92654 720 4772 79523471 1296012 ⟨370616,796875,341662,51262⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x231 : validRow [11,7,3] [17,13,5] 17 19 23 93159 768 4682 79523471 1296012 ⟨8469,17500,353840,46259⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x273 : validRow [13,7,3] [17,11,5] 17 19 23 93372 640 5200 79523471 1296012 ⟨140058,284375,320249,58737⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x357 : validRow [17,7,3] [13,11,5] 17 19 23 93633 480 3090 79523471 1296012 ⟨187266,371875,242069,45553⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x429 : validRow [13,11,3] [17,7,5] 17 17 19 94243 384 2318 79523471 1296012 ⟨94243,178750,199136,40806⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x561 : validRow [17,11,3] [13,7,5] 17 17 19 95799 288 2036 79523471 1296012 ⟨5806,10625,168763,46043⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x663 : validRow [17,13,3] [11,7,5] 17 17 19 96565 240 1510 79523471 1296012 ⟨77252,138125,143050,40290⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x385 : validRow [11,7,5] [17,13,3] 17 19 23 95301 384 2712 79523471 1296012 ⟨285903,481250,201570,42756⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x455 : validRow [13,7,5] [17,11,3] 17 17 19 95793 320 2140 79523471 1296012 ⟨862137,1421875,173048,39666⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x595 : validRow [17,7,5] [13,11,3] 17 17 19 96923 240 1506 79523471 1296012 ⟨1163076,1859375,137905,36208⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x715 : validRow [13,11,5] [17,7,3] 17 17 19 97642 192 1356 79523471 1296012 ⟨292926,446875,122698,38810⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x935 : validRow [17,11,5] [13,7,3] 17 17 19 98271 144 912 79523471 1296012 ⟨393084,584375,98173,33999⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1105 : validRow [17,13,5] [11,7,3] 17 17 19 98583 120 984 79523471 1296012 ⟨139176,203125,100259,43004⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1001 : validRow [13,11,7] [17,5,3] 17 17 19 98539 128 838 79523471 1296012 ⟨126693,178750,91225,33373⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1309 : validRow [17,11,7] [13,5,3] 17 17 19 98928 96 696 79523471 1296012 ⟨593568,818125,82225,36010⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1547 : validRow [17,13,7] [11,5,3] 17 17 19 99121 80 530 79523471 1296012 ⟨3568356,4834375,71493,32372⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x2431 : validRow [17,13,11] [7,5,3] 17 17 19 99356 48 318 79523471 1296012 ⟨1192272,1519375,56662,30372⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1155 : validRow [11,7,5,3] [17,13] 17 17 19 83603 192 696 79523471 1296012 ⟨83603,240625,114586,32329⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1365 : validRow [13,7,5,3] [17,11] 17 17 19 86771 160 606 79523471 1296012 ⟨520626,1421875,103191,33067⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x1785 : validRow [17,7,5,3] [13,11] 17 17 19 90458 120 460 79523471 1296012 ⟨723664,1859375,87222,32617⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x2145 : validRow [13,11,5,3] [17,7] 17 17 19 91663 96 360 79523471 1296012 ⟨1282,3125,75425,30586⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x2805 : validRow [17,11,5,3] [13,7] 17 17 19 91995 72 274 79523471 1296012 ⟨49064,116875,65845,30316⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x3315 : validRow [17,13,5,3] [11,7] 17 17 19 92245 60 218 79523471 1296012 ⟨295184,690625,58896,28465⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x3003 : validRow [13,11,7,3] [17,5] 17 17 19 92780 64 248 79523471 1296012 ⟨55668,125125,61544,29347⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x3927 : validRow [17,11,7,3] [13,5] 17 17 19 93065 48 176 79523471 1296012 ⟨10636,23375,52651,27174⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x4641 : validRow [17,13,7,3] [11,5] 17 17 19 93281 40 160 79523471 1296012 ⟨2238744,4834375,52035,29133⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x7293 : validRow [17,13,11,3] [7,5] 17 17 19 94051 24 88 79523471 1296012 ⟨752408,1519375,40831,25123⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x5005 : validRow [13,11,7,5] [17,3] 17 17 19 95044 32 124 79523471 1296012 ⟨1710792,3128125,42929,24343⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x6545 : validRow [17,11,7,5] [13,3] 17 17 19 95237 24 96 79523471 1296012 ⟨2285688,4090625,40172,24600⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x7735 : validRow [17,13,7,5] [11,3] 17 17 19 95384 20 76 79523471 1296012 ⟨13735296,24171875,36624,23002⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x12155 : validRow [17,13,11,5] [7,3] 17 16 17 97326 12 48 79523471 1296012 ⟨4671648,7596875,33273,22787⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x17017 : validRow [17,13,11,7] [5,3] 17 16 17 98344 8 28 79523471 1296012 ⟨7080768,10635625,26468,18600⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x15015 : validRow [13,11,7,5,3] [17] 17 12 17 73249 16 32 79523471 1296012 ⟨79908,284375,29798,18797⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x19635 : validRow [17,11,7,5,3] [13] 17 16 17 81184 12 24 79523471 1296012 ⟨1298944,4090625,27779,18416⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x23205 : validRow [17,13,7,5,3] [11] 17 16 17 84865 10 20 79523471 1296012 ⟨1629408,4834375,26645,18127⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x36465 : validRow [17,13,11,5,3] [7] 17 16 17 91745 6 12 79523471 1296012 ⟨587168,1519375,23780,17073⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x51051 : validRow [17,13,11,7,3] [5] 17 16 17 94948 4 8 79523471 1296012 ⟨651072,1519375,21568,15927⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x85085 : validRow [17,13,11,7,5] [3] 17 16 17 97926 2 4 79523471 1296012 ⟨28202688,53178125,17451,13265⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numericsignature6x255255 : validRow [17,13,11,7,5,3] [] 17 16 17 93643 1 1 79523471 1296012 ⟨1634496,4834375,12892,9946⟩ = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x1 : boundsSignature [] [7,5,3] ⟨24839,25000,45752143,1493189⟩ :=
  checkedSignature [] [7,5,3] 7 17 19 99356 48 318 _ _ ⟨24839,25000,45752143,1493189⟩ wheel210
    sums7.1 sums7.2 numericsignature3x1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x3 : boundsSignature [3] [7,5] ⟨94051,150000,22888572,750109⟩ :=
  checkedSignature [3] [7,5] 7 17 19 94051 24 88 _ _ ⟨94051,150000,22888572,750109⟩ wheel70
    sums7.1 sums7.2 numericsignature3x3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x5 : boundsSignature [5] [7,3] ⟨48663,62500,11457143,390045⟩ :=
  checkedSignature [5] [7,3] 7 13 17 97326 12 48 _ _ ⟨48663,62500,11457143,390045⟩ wheel42
    sums7.1 sums7.2 numericsignature3x5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x7 : boundsSignature [7] [5,3] ⟨36879,43750,7642381,264939⟩ :=
  checkedSignature [7] [5,3] 7 13 17 98344 8 28 _ _ ⟨36879,43750,7642381,264939⟩ wheel30
    sums7.1 sums7.2 numericsignature3x7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x15 : boundsSignature [5,3] [7] ⟨91663,187500,5735715,200470⟩ :=
  checkedSignature [5,3] [7] 7 13 17 91663 6 12 _ _ ⟨91663,187500,5735715,200470⟩ wheel14
    sums7.1 sums7.2 numericsignature3x15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x21 : boundsSignature [7,3] [5] ⟨4639,8750,3829524,139663⟩ :=
  checkedSignature [7,3] [5] 7 13 17 92780 4 8 _ _ ⟨4639,8750,3829524,139663⟩ wheel10
    sums7.1 sums7.2 numericsignature3x21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x35 : boundsSignature [7,5] [3] ⟨71283,109375,1921429,76909⟩ :=
  checkedSignature [7,5] [3] 7 13 17 95044 2 4 _ _ ⟨71283,109375,1921429,76909⟩ wheel6
    sums7.1 sums7.2 numericsignature3x35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature3x105 : boundsSignature [7,5,3] [] ⟨73249,218750,964881,42448⟩ :=
  checkedSignature [7,5,3] [] 7 11 13 73249 1 1 _ _ ⟨73249,218750,964881,42448⟩ wheel2
    sums7.1 sums7.2 numericsignature3x105

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x1 : boundsSignature [] [11,7,5,3] ⟨99407,100000,41621429,1042507⟩ :=
  checkedSignature [] [11,7,5,3] 11 19 23 99407 480 5820 _ _ ⟨99407,100000,41621429,1042507⟩ wheel2310
    sums11.1 sums11.2 numericsignature4x1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x3 : boundsSignature [3] [11,7,5] ⟨19313,30000,20828247,528317⟩ :=
  checkedSignature [3] [11,7,5] 11 17 19 96565 240 1510 _ _ ⟨19313,30000,20828247,528317⟩ wheel770
    sums11.1 sums11.2 numericsignature4x3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x5 : boundsSignature [5] [11,7,3] ⟨98583,125000,10442858,292761⟩ :=
  checkedSignature [5] [11,7,3] 11 17 19 98583 120 984 _ _ ⟨98583,125000,10442858,292761⟩ wheel462
    sums11.1 sums11.2 numericsignature4x5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x7 : boundsSignature [7] [11,5,3] ⟨297363,350000,6966559,200036⟩ :=
  checkedSignature [7] [11,5,3] 11 17 19 99121 80 530 _ _ ⟨297363,350000,6966559,200036⟩ wheel330
    sums11.1 sums11.2 numericsignature4x7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x11 : boundsSignature [11] [7,5,3] ⟨24839,27500,4193702,133126⟩ :=
  checkedSignature [11] [7,5,3] 11 17 19 99356 48 318 _ _ ⟨24839,27500,4193702,133126⟩ wheel210
    sums11.1 sums11.2 numericsignature4x11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x15 : boundsSignature [5,3] [11,7] ⟨18449,37500,5230195,152690⟩ :=
  checkedSignature [5,3] [11,7] 11 17 19 92245 60 218 _ _ ⟨18449,37500,5230195,152690⟩ wheel154
    sums11.1 sums11.2 numericsignature4x15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x21 : boundsSignature [7,3] [11,5] ⟨93281,175000,3499568,113859⟩ :=
  checkedSignature [7,3] [11,5] 11 17 19 93281 40 160 _ _ ⟨93281,175000,3499568,113859⟩ wheel110
    sums11.1 sums11.2 numericsignature4x21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x33 : boundsSignature [11,3] [7,5] ⟨94051,165000,2109351,77359⟩ :=
  checkedSignature [11,3] [7,5] 11 17 19 94051 24 88 _ _ ⟨94051,165000,2109351,77359⟩ wheel70
    sums11.1 sums11.2 numericsignature4x33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x35 : boundsSignature [7,5] [11,3] ⟨71538,109375,1760390,67068⟩ :=
  checkedSignature [7,5] [11,3] 11 17 19 95384 20 76 _ _ ⟨71538,109375,1760390,67068⟩ wheel66
    sums11.1 sums11.2 numericsignature4x35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x55 : boundsSignature [11,5] [7,3] ⟨48663,68750,1067533,50818⟩ :=
  checkedSignature [11,5] [7,3] 11 13 17 97326 12 48 _ _ ⟨48663,68750,1067533,50818⟩ wheel42
    sums11.1 sums11.2 numericsignature4x55

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x77 : boundsSignature [11,7] [5,3] ⟨36879,48125,715975,37917⟩ :=
  checkedSignature [11,7] [5,3] 11 13 17 98344 8 28 _ _ ⟨36879,48125,715975,37917⟩ wheel30
    sums11.1 sums11.2 numericsignature4x77

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x105 : boundsSignature [7,5,3] [11] ⟨16973,43750,888529,41028⟩ :=
  checkedSignature [7,5,3] [11] 11 13 17 84865 10 20 _ _ ⟨16973,43750,888529,41028⟩ wheel22
    sums11.1 sums11.2 numericsignature4x105

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x165 : boundsSignature [11,5,3] [7] ⟨8333,18750,540910,31891⟩ :=
  checkedSignature [11,5,3] [7] 11 13 17 91663 6 12 _ _ ⟨8333,18750,540910,31891⟩ wheel14
    sums11.1 sums11.2 numericsignature4x165

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x231 : boundsSignature [11,7,3] [5] ⟨4639,9625,366321,26597⟩ :=
  checkedSignature [11,7,3] [5] 11 13 17 92780 4 8 _ _ ⟨4639,9625,366321,26597⟩ wheel10
    sums11.1 sums11.2 numericsignature4x231

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x385 : boundsSignature [11,7,5] [3] ⟨142566,240625,189827,19529⟩ :=
  checkedSignature [11,7,5] [3] 11 13 17 95044 2 4 _ _ ⟨142566,240625,189827,19529⟩ wheel6
    sums11.1 sums11.2 numericsignature4x385

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature4x1155 : boundsSignature [11,7,5,3] [] ⟨6659,21875,99081,13620⟩ :=
  checkedSignature [11,7,5,3] [] 11 11 13 73249 1 1 _ _ ⟨6659,21875,99081,13620⟩ wheel2
    sums11.1 sums11.2 numericsignature4x1155

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x1 : boundsSignature [] [13,11,7,5,3] ⟨12431,12500,38450325,761210⟩ :=
  checkedSignature [] [13,11,7,5,3] 13 23 29 99448 5760 106530 _ _ ⟨12431,12500,38450325,761210⟩ wheel30030
    sums13.1 sums13.2 numericsignature5x1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x3 : boundsSignature [3] [13,11,7,5] ⟨98207,150000,19256844,398403⟩ :=
  checkedSignature [3] [13,11,7,5] 13 19 23 98207 2880 30440 _ _ ⟨98207,150000,19256844,398403⟩ wheel10010
    sums13.1 sums13.2 numericsignature5x3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x5 : boundsSignature [5] [13,11,7,3] ⟨9921,12500,9660715,228634⟩ :=
  checkedSignature [5] [13,11,7,3] 13 19 23 99210 1440 16890 _ _ ⟨9921,12500,9660715,228634⟩ wheel6006
    sums13.1 sums13.2 numericsignature5x5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x7 : boundsSignature [7] [13,11,5,3] ⟨18621,21875,6456894,166973⟩ :=
  checkedSignature [7] [13,11,5,3] 13 19 23 99312 960 10860 _ _ ⟨18621,21875,6456894,166973⟩ wheel4290
    sums13.1 sums13.2 numericsignature5x7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x11 : boundsSignature [11] [13,7,5,3] ⟨99389,110000,3898032,120881⟩ :=
  checkedSignature [11] [13,7,5,3] 13 19 23 99389 576 6756 _ _ ⟨99389,110000,3898032,120881⟩ wheel2730
    sums13.1 sums13.2 numericsignature5x11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x13 : boundsSignature [13] [11,7,5,3] ⟨298221,325000,3259791,110561⟩ :=
  checkedSignature [13] [11,7,5,3] 13 19 23 99407 480 5820 _ _ ⟨298221,325000,3259791,110561⟩ wheel2310
    sums13.1 sums13.2 numericsignature5x13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x15 : boundsSignature [5,3] [13,11,7] ⟨46327,93750,4854796,133337⟩ :=
  checkedSignature [5,3] [13,11,7] 13 19 23 92654 720 4772 _ _ ⟨46327,93750,4854796,133337⟩ wheel2002
    sums13.1 sums13.2 numericsignature5x15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x21 : boundsSignature [7,3] [13,11,5] ⟨93633,175000,3250825,101276⟩ :=
  checkedSignature [7,3] [13,11,5] 13 19 23 93633 480 3090 _ _ ⟨93633,175000,3250825,101276⟩ wheel1430
    sums13.1 sums13.2 numericsignature5x21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x33 : boundsSignature [11,3] [13,7,5] ⟨2903,5000,1974016,80950⟩ :=
  checkedSignature [11,3] [13,7,5] 13 17 19 95799 288 2036 _ _ ⟨2903,5000,1974016,80950⟩ wheel910
    sums13.1 sums13.2 numericsignature5x33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x39 : boundsSignature [13,3] [11,7,5] ⟨19313,32500,1647428,69542⟩ :=
  checkedSignature [13,3] [11,7,5] 13 17 19 96565 240 1510 _ _ ⟨19313,32500,1647428,69542⟩ wheel770
    sums13.1 sums13.2 numericsignature5x39

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x35 : boundsSignature [7,5] [13,11,3] ⟨290769,437500,1642283,65311⟩ :=
  checkedSignature [7,5] [13,11,3] 13 17 19 96923 240 1506 _ _ ⟨290769,437500,1642283,65311⟩ wheel858
    sums13.1 sums13.2 numericsignature5x35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x55 : boundsSignature [11,5] [13,7,3] ⟨98271,137500,1000800,52422⟩ :=
  checkedSignature [11,5] [13,7,3] 13 17 19 98271 144 912 _ _ ⟨98271,137500,1000800,52422⟩ wheel546
    sums13.1 sums13.2 numericsignature5x55

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x65 : boundsSignature [13,5] [11,7,3] ⟨295749,406250,852448,59454⟩ :=
  checkedSignature [13,5] [11,7,3] 13 17 19 98583 120 984 _ _ ⟨295749,406250,852448,59454⟩ wheel462
    sums13.1 sums13.2 numericsignature5x65

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x77 : boundsSignature [11,7] [13,5,3] ⟨37098,48125,683977,49325⟩ :=
  checkedSignature [11,7] [13,5,3] 13 17 19 98928 96 696 _ _ ⟨37098,48125,683977,49325⟩ wheel390
    sums13.1 sums13.2 numericsignature5x77

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x91 : boundsSignature [13,7] [11,5,3] ⟨892089,1137500,572953,43651⟩ :=
  checkedSignature [13,7] [11,5,3] 13 17 19 99121 80 530 _ _ ⟨892089,1137500,572953,43651⟩ wheel330
    sums13.1 sums13.2 numericsignature5x91

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x143 : boundsSignature [13,11] [7,5,3] ⟨74517,89375,357538,37970⟩ :=
  checkedSignature [13,11] [7,5,3] 13 17 19 99356 48 318 _ _ ⟨74517,89375,357538,37970⟩ wheel210
    sums13.1 sums13.2 numericsignature5x143

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x105 : boundsSignature [7,5,3] [13,11] ⟨45229,109375,839411,47994⟩ :=
  checkedSignature [7,5,3] [13,11] 13 17 19 90458 120 460 _ _ ⟨45229,109375,839411,47994⟩ wheel286
    sums13.1 sums13.2 numericsignature5x105

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x165 : boundsSignature [11,5,3] [13,7] ⟨6133,13750,517158,40356⟩ :=
  checkedSignature [11,5,3] [13,7] 13 17 19 91995 72 274 _ _ ⟨6133,13750,517158,40356⟩ wheel182
    sums13.1 sums13.2 numericsignature5x165

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x195 : boundsSignature [13,5,3] [11,7] ⟨18449,40625,434991,37072⟩ :=
  checkedSignature [13,5,3] [11,7] 13 17 19 92245 60 218 _ _ ⟨18449,40625,434991,37072⟩ wheel154
    sums13.1 sums13.2 numericsignature5x195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x231 : boundsSignature [11,7,3] [13,5] ⟨2659,5500,353527,34397⟩ :=
  checkedSignature [11,7,3] [13,5] 13 17 19 93065 48 176 _ _ ⟨2659,5500,353527,34397⟩ wheel130
    sums13.1 sums13.2 numericsignature5x231

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x273 : boundsSignature [13,7,3] [11,5] ⟨279843,568750,302764,35635⟩ :=
  checkedSignature [13,7,3] [11,5] 13 17 19 93281 40 160 _ _ ⟨279843,568750,302764,35635⟩ wheel110
    sums13.1 sums13.2 numericsignature5x273

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x429 : boundsSignature [13,11,3] [7,5] ⟨94051,178750,191269,29596⟩ :=
  checkedSignature [13,11,3] [7,5] 13 17 19 94051 24 88 _ _ ⟨94051,178750,191269,29596⟩ wheel70
    sums13.1 sums13.2 numericsignature5x429

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x385 : boundsSignature [11,7,5] [13,3] ⟨285711,481250,190610,29048⟩ :=
  checkedSignature [11,7,5] [13,3] 13 17 19 95237 24 96 _ _ ⟨285711,481250,190610,29048⟩ wheel78
    sums13.1 sums13.2 numericsignature5x385

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x455 : boundsSignature [13,7,5] [11,3] ⟨858456,1421875,161989,26896⟩ :=
  checkedSignature [13,7,5] [11,3] 13 17 19 95384 20 76 _ _ ⟨858456,1421875,161989,26896⟩ wheel66
    sums13.1 sums13.2 numericsignature5x455

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x715 : boundsSignature [13,11,5] [7,3] ⟨291978,446875,108492,25792⟩ :=
  checkedSignature [13,11,5] [7,3] 13 13 17 97326 12 48 _ _ ⟨291978,446875,108492,25792⟩ wheel42
    sums13.1 sums13.2 numericsignature5x715

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x1001 : boundsSignature [13,11,7] [5,3] ⟨442548,625625,76614,20859⟩ :=
  checkedSignature [13,11,7] [5,3] 13 13 17 98344 8 28 _ _ ⟨442548,625625,76614,20859⟩ wheel30
    sums13.1 sums13.2 numericsignature5x1001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x1155 : boundsSignature [11,7,5,3] [13] ⟨81184,240625,102998,21070⟩ :=
  checkedSignature [11,7,5,3] [13] 13 13 17 81184 12 24 _ _ ⟨81184,240625,102998,21070⟩ wheel26
    sums13.1 sums13.2 numericsignature5x1155

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x1365 : boundsSignature [13,7,5,3] [11] ⟨101838,284375,89328,20545⟩ :=
  checkedSignature [13,7,5,3] [11] 13 13 17 84865 10 20 _ _ ⟨101838,284375,89328,20545⟩ wheel22
    sums13.1 sums13.2 numericsignature5x1365

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x2145 : boundsSignature [13,11,5,3] [7] ⟨1282,3125,61389,18984⟩ :=
  checkedSignature [13,11,5,3] [7] 13 13 17 91663 6 12 _ _ ⟨1282,3125,61389,18984⟩ wheel14
    sums13.1 sums13.2 numericsignature5x2145

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x3003 : boundsSignature [13,11,7,3] [5] ⟨55668,125125,46641,17538⟩ :=
  checkedSignature [13,11,7,3] [5] 13 13 17 92780 4 8 _ _ ⟨55668,125125,46641,17538⟩ wheel10
    sums13.1 sums13.2 numericsignature5x3003

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x5005 : boundsSignature [13,11,7,5] [3] ⟨1710792,3128125,29987,14465⟩ :=
  checkedSignature [13,11,7,5] [3] 13 13 17 95044 2 4 _ _ ⟨1710792,3128125,29987,14465⟩ wheel6
    sums13.1 sums13.2 numericsignature5x5005

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature5x15015 : boundsSignature [13,11,7,5,3] [] ⟨79908,284375,19161,10789⟩ :=
  checkedSignature [13,11,7,5,3] [] 13 12 13 73249 1 1 _ _ ⟨79908,284375,19161,10789⟩ wheel2
    sums13.1 sums13.2 numericsignature5x15015

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1 : boundsSignature [] [17,13,11,7,5,3] ⟨99669,100000,36241042,631610⟩ :=
  checkedSignature [] [17,13,11,7,5,3] 17 23 29 99669 92160 2776560 _ _ ⟨99669,100000,36241042,631610⟩ wheel510510
    sums17.1 sums17.2 numericsignature6x1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x3 : boundsSignature [3] [17,13,11,7,5] ⟨98897,150000,18163584,340791⟩ :=
  checkedSignature [3] [17,13,11,7,5] 17 23 29 98897 46080 755880 _ _ ⟨98897,150000,18163584,340791⟩ wheel170170
    sums17.1 sums17.2 numericsignature6x3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x5 : boundsSignature [5] [17,13,11,7,3] ⟨19847,25000,9136154,215478⟩ :=
  checkedSignature [5] [17,13,11,7,3] 17 23 29 99235 23040 448782 _ _ ⟨19847,25000,9136154,215478⟩ wheel102102
    sums17.1 sums17.2 numericsignature6x5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x7 : boundsSignature [7] [17,13,11,5,3] ⟨149001,175000,6128640,174297⟩ :=
  checkedSignature [7] [17,13,11,5,3] 17 23 29 99334 15360 324180 _ _ ⟨149001,175000,6128640,174297⟩ wheel72930
    sums17.1 sums17.2 numericsignature6x7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x11 : boundsSignature [11] [17,13,7,5,3] ⟨6213,6875,3706878,128481⟩ :=
  checkedSignature [11] [17,13,7,5,3] 17 23 29 99408 9216 178902 _ _ ⟨6213,6875,3706878,128481⟩ wheel46410
    sums17.1 sums17.2 numericsignature6x11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x13 : boundsSignature [13] [17,11,7,5,3] ⟨149139,162500,3104803,119647⟩ :=
  checkedSignature [13] [17,11,7,5,3] 17 23 29 99426 7680 150870 _ _ ⟨149139,162500,3104803,119647⟩ wheel39270
    sums17.1 sums17.2 numericsignature6x13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x17 : boundsSignature [17] [13,11,7,5,3] ⟨49724,53125,2345254,103040⟩ :=
  checkedSignature [17] [13,11,7,5,3] 17 23 29 99448 5760 106530 _ _ ⟨49724,53125,2345254,103040⟩ wheel30030
    sums17.1 sums17.2 numericsignature6x17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x15 : boundsSignature [5,3] [17,13,11,7] ⟨23224,46875,4598539,130111⟩ :=
  checkedSignature [5,3] [17,13,11,7] 17 23 29 92896 11520 116266 _ _ ⟨23224,46875,4598539,130111⟩ wheel34034
    sums17.1 sums17.2 numericsignature6x15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x21 : boundsSignature [7,3] [17,13,11,5] ⟨6761,12500,3096004,111023⟩ :=
  checkedSignature [7,3] [17,13,11,5] 17 19 23 94654 7680 84840 _ _ ⟨6761,12500,3096004,111023⟩ wheel24310
    sums17.1 sums17.2 numericsignature6x21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x33 : boundsSignature [11,3] [17,13,7,5] ⟨24253,41250,1879391,84037⟩ :=
  checkedSignature [11,3] [17,13,7,5] 17 19 23 97012 4608 45876 _ _ ⟨24253,41250,1879391,84037⟩ wheel15470
    sums17.1 sums17.2 numericsignature6x33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x39 : boundsSignature [13,3] [17,11,7,5] ⟨48777,81250,1588966,88189⟩ :=
  checkedSignature [13,3] [17,11,7,5] 17 19 23 97554 3840 44290 _ _ ⟨48777,81250,1588966,88189⟩ wheel13090
    sums17.1 sums17.2 numericsignature6x39

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x51 : boundsSignature [17,3] [13,11,7,5] ⟨98207,159375,1204308,76169⟩ :=
  checkedSignature [17,3] [13,11,7,5] 17 19 23 98207 2880 30440 _ _ ⟨98207,159375,1204308,76169⟩ wheel10010
    sums17.1 sums17.2 numericsignature6x51

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x35 : boundsSignature [7,5] [17,13,11,3] ⟨73356,109375,1574422,76785⟩ :=
  checkedSignature [7,5] [17,13,11,3] 17 19 23 97808 3840 40866 _ _ ⟨73356,109375,1574422,76785⟩ wheel14586
    sums17.1 sums17.2 numericsignature6x35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x55 : boundsSignature [11,5] [17,13,7,3] ⟨49383,68750,971454,67442⟩ :=
  checkedSignature [11,5] [17,13,7,3] 17 19 23 98766 2304 25554 _ _ ⟨49383,68750,971454,67442⟩ wheel9282
    sums17.1 sums17.2 numericsignature6x55

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x65 : boundsSignature [13,5] [17,11,7,3] ⟨148482,203125,825757,69107⟩ :=
  checkedSignature [13,5] [17,11,7,3] 17 19 23 98988 1920 23112 _ _ ⟨148482,203125,825757,69107⟩ wheel7854
    sums17.1 sums17.2 numericsignature6x65

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x85 : boundsSignature [17,5] [13,11,7,3] ⟨39684,53125,634447,63874⟩ :=
  checkedSignature [17,5] [13,11,7,3] 17 19 23 99210 1440 16890 _ _ ⟨39684,53125,634447,63874⟩ wheel6006
    sums17.1 sums17.2 numericsignature6x85

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x77 : boundsSignature [11,7] [17,13,5,3] ⟨148851,192500,681978,72319⟩ :=
  checkedSignature [11,7] [17,13,5,3] 17 19 23 99234 1536 21276 _ _ ⟨148851,192500,681978,72319⟩ wheel6630
    sums17.1 sums17.2 numericsignature6x77

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x91 : boundsSignature [13,7] [17,11,5,3] ⟨178713,227500,576014,66398⟩ :=
  checkedSignature [13,7] [17,11,5,3] 17 19 23 99285 1280 16730 _ _ ⟨178713,227500,576014,66398⟩ wheel5610
    sums17.1 sums17.2 numericsignature6x91

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x119 : boundsSignature [17,7] [13,11,5,3] ⟨297936,371875,439382,55669⟩ :=
  checkedSignature [17,7] [13,11,5,3] 17 19 23 99312 960 10860 _ _ ⟨297936,371875,439382,55669⟩ wheel4290
    sums17.1 sums17.2 numericsignature6x119

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x143 : boundsSignature [13,11] [17,7,5,3] ⟨59619,71500,361506,52504⟩ :=
  checkedSignature [13,11] [17,7,5,3] 17 19 23 99365 768 8658 _ _ ⟨59619,71500,361506,52504⟩ wheel3570
    sums17.1 sums17.2 numericsignature6x143

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x187 : boundsSignature [17,11] [13,7,5,3] ⟨99389,116875,287525,52422⟩ :=
  checkedSignature [17,11] [13,7,5,3] 17 19 23 99389 576 6756 _ _ ⟨99389,116875,287525,52422⟩ wheel2730
    sums17.1 sums17.2 numericsignature6x187

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x221 : boundsSignature [17,13] [11,7,5,3] ⟨596442,690625,251035,52778⟩ :=
  checkedSignature [17,13] [11,7,5,3] 17 19 23 99407 480 5820 _ _ ⟨596442,690625,251035,52778⟩ wheel2310
    sums17.1 sums17.2 numericsignature6x221

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x105 : boundsSignature [7,5,3] [17,13,11] ⟨91069,218750,816505,61424⟩ :=
  checkedSignature [7,5,3] [17,13,11] 17 19 23 91069 1920 12508 _ _ ⟨91069,218750,816505,61424⟩ wheel4862
    sums17.1 sums17.2 numericsignature6x105

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x165 : boundsSignature [11,5,3] [17,13,7] ⟨2791,6250,509766,52669⟩ :=
  checkedSignature [11,5,3] [17,13,7] 17 19 23 92103 1152 7234 _ _ ⟨2791,6250,509766,52669⟩ wheel3094
    sums17.1 sums17.2 numericsignature6x165

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x195 : boundsSignature [13,5,3] [17,11,7] ⟨92351,203125,433200,50571⟩ :=
  checkedSignature [13,5,3] [17,11,7] 17 19 23 92351 960 5980 _ _ ⟨92351,203125,433200,50571⟩ wheel2618
    sums17.1 sums17.2 numericsignature6x195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x255 : boundsSignature [17,5,3] [13,11,7] ⟨370616,796875,341662,51262⟩ :=
  checkedSignature [17,5,3] [13,11,7] 17 19 23 92654 720 4772 _ _ ⟨370616,796875,341662,51262⟩ wheel2002
    sums17.1 sums17.2 numericsignature6x255

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x231 : boundsSignature [11,7,3] [17,13,5] ⟨8469,17500,353840,46259⟩ :=
  checkedSignature [11,7,3] [17,13,5] 17 19 23 93159 768 4682 _ _ ⟨8469,17500,353840,46259⟩ wheel2210
    sums17.1 sums17.2 numericsignature6x231

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x273 : boundsSignature [13,7,3] [17,11,5] ⟨140058,284375,320249,58737⟩ :=
  checkedSignature [13,7,3] [17,11,5] 17 19 23 93372 640 5200 _ _ ⟨140058,284375,320249,58737⟩ wheel1870
    sums17.1 sums17.2 numericsignature6x273

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x357 : boundsSignature [17,7,3] [13,11,5] ⟨187266,371875,242069,45553⟩ :=
  checkedSignature [17,7,3] [13,11,5] 17 19 23 93633 480 3090 _ _ ⟨187266,371875,242069,45553⟩ wheel1430
    sums17.1 sums17.2 numericsignature6x357

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x429 : boundsSignature [13,11,3] [17,7,5] ⟨94243,178750,199136,40806⟩ :=
  checkedSignature [13,11,3] [17,7,5] 17 17 19 94243 384 2318 _ _ ⟨94243,178750,199136,40806⟩ wheel1190
    sums17.1 sums17.2 numericsignature6x429

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x561 : boundsSignature [17,11,3] [13,7,5] ⟨5806,10625,168763,46043⟩ :=
  checkedSignature [17,11,3] [13,7,5] 17 17 19 95799 288 2036 _ _ ⟨5806,10625,168763,46043⟩ wheel910
    sums17.1 sums17.2 numericsignature6x561

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x663 : boundsSignature [17,13,3] [11,7,5] ⟨77252,138125,143050,40290⟩ :=
  checkedSignature [17,13,3] [11,7,5] 17 17 19 96565 240 1510 _ _ ⟨77252,138125,143050,40290⟩ wheel770
    sums17.1 sums17.2 numericsignature6x663

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x385 : boundsSignature [11,7,5] [17,13,3] ⟨285903,481250,201570,42756⟩ :=
  checkedSignature [11,7,5] [17,13,3] 17 19 23 95301 384 2712 _ _ ⟨285903,481250,201570,42756⟩ wheel1326
    sums17.1 sums17.2 numericsignature6x385

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x455 : boundsSignature [13,7,5] [17,11,3] ⟨862137,1421875,173048,39666⟩ :=
  checkedSignature [13,7,5] [17,11,3] 17 17 19 95793 320 2140 _ _ ⟨862137,1421875,173048,39666⟩ wheel1122
    sums17.1 sums17.2 numericsignature6x455

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x595 : boundsSignature [17,7,5] [13,11,3] ⟨1163076,1859375,137905,36208⟩ :=
  checkedSignature [17,7,5] [13,11,3] 17 17 19 96923 240 1506 _ _ ⟨1163076,1859375,137905,36208⟩ wheel858
    sums17.1 sums17.2 numericsignature6x595

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x715 : boundsSignature [13,11,5] [17,7,3] ⟨292926,446875,122698,38810⟩ :=
  checkedSignature [13,11,5] [17,7,3] 17 17 19 97642 192 1356 _ _ ⟨292926,446875,122698,38810⟩ wheel714
    sums17.1 sums17.2 numericsignature6x715

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x935 : boundsSignature [17,11,5] [13,7,3] ⟨393084,584375,98173,33999⟩ :=
  checkedSignature [17,11,5] [13,7,3] 17 17 19 98271 144 912 _ _ ⟨393084,584375,98173,33999⟩ wheel546
    sums17.1 sums17.2 numericsignature6x935

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1105 : boundsSignature [17,13,5] [11,7,3] ⟨139176,203125,100259,43004⟩ :=
  checkedSignature [17,13,5] [11,7,3] 17 17 19 98583 120 984 _ _ ⟨139176,203125,100259,43004⟩ wheel462
    sums17.1 sums17.2 numericsignature6x1105

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1001 : boundsSignature [13,11,7] [17,5,3] ⟨126693,178750,91225,33373⟩ :=
  checkedSignature [13,11,7] [17,5,3] 17 17 19 98539 128 838 _ _ ⟨126693,178750,91225,33373⟩ wheel510
    sums17.1 sums17.2 numericsignature6x1001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1309 : boundsSignature [17,11,7] [13,5,3] ⟨593568,818125,82225,36010⟩ :=
  checkedSignature [17,11,7] [13,5,3] 17 17 19 98928 96 696 _ _ ⟨593568,818125,82225,36010⟩ wheel390
    sums17.1 sums17.2 numericsignature6x1309

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1547 : boundsSignature [17,13,7] [11,5,3] ⟨3568356,4834375,71493,32372⟩ :=
  checkedSignature [17,13,7] [11,5,3] 17 17 19 99121 80 530 _ _ ⟨3568356,4834375,71493,32372⟩ wheel330
    sums17.1 sums17.2 numericsignature6x1547

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x2431 : boundsSignature [17,13,11] [7,5,3] ⟨1192272,1519375,56662,30372⟩ :=
  checkedSignature [17,13,11] [7,5,3] 17 17 19 99356 48 318 _ _ ⟨1192272,1519375,56662,30372⟩ wheel210
    sums17.1 sums17.2 numericsignature6x2431

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1155 : boundsSignature [11,7,5,3] [17,13] ⟨83603,240625,114586,32329⟩ :=
  checkedSignature [11,7,5,3] [17,13] 17 17 19 83603 192 696 _ _ ⟨83603,240625,114586,32329⟩ wheel442
    sums17.1 sums17.2 numericsignature6x1155

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1365 : boundsSignature [13,7,5,3] [17,11] ⟨520626,1421875,103191,33067⟩ :=
  checkedSignature [13,7,5,3] [17,11] 17 17 19 86771 160 606 _ _ ⟨520626,1421875,103191,33067⟩ wheel374
    sums17.1 sums17.2 numericsignature6x1365

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x1785 : boundsSignature [17,7,5,3] [13,11] ⟨723664,1859375,87222,32617⟩ :=
  checkedSignature [17,7,5,3] [13,11] 17 17 19 90458 120 460 _ _ ⟨723664,1859375,87222,32617⟩ wheel286
    sums17.1 sums17.2 numericsignature6x1785

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x2145 : boundsSignature [13,11,5,3] [17,7] ⟨1282,3125,75425,30586⟩ :=
  checkedSignature [13,11,5,3] [17,7] 17 17 19 91663 96 360 _ _ ⟨1282,3125,75425,30586⟩ wheel238
    sums17.1 sums17.2 numericsignature6x2145

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x2805 : boundsSignature [17,11,5,3] [13,7] ⟨49064,116875,65845,30316⟩ :=
  checkedSignature [17,11,5,3] [13,7] 17 17 19 91995 72 274 _ _ ⟨49064,116875,65845,30316⟩ wheel182
    sums17.1 sums17.2 numericsignature6x2805

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x3315 : boundsSignature [17,13,5,3] [11,7] ⟨295184,690625,58896,28465⟩ :=
  checkedSignature [17,13,5,3] [11,7] 17 17 19 92245 60 218 _ _ ⟨295184,690625,58896,28465⟩ wheel154
    sums17.1 sums17.2 numericsignature6x3315

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x3003 : boundsSignature [13,11,7,3] [17,5] ⟨55668,125125,61544,29347⟩ :=
  checkedSignature [13,11,7,3] [17,5] 17 17 19 92780 64 248 _ _ ⟨55668,125125,61544,29347⟩ wheel170
    sums17.1 sums17.2 numericsignature6x3003

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x3927 : boundsSignature [17,11,7,3] [13,5] ⟨10636,23375,52651,27174⟩ :=
  checkedSignature [17,11,7,3] [13,5] 17 17 19 93065 48 176 _ _ ⟨10636,23375,52651,27174⟩ wheel130
    sums17.1 sums17.2 numericsignature6x3927

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x4641 : boundsSignature [17,13,7,3] [11,5] ⟨2238744,4834375,52035,29133⟩ :=
  checkedSignature [17,13,7,3] [11,5] 17 17 19 93281 40 160 _ _ ⟨2238744,4834375,52035,29133⟩ wheel110
    sums17.1 sums17.2 numericsignature6x4641

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x7293 : boundsSignature [17,13,11,3] [7,5] ⟨752408,1519375,40831,25123⟩ :=
  checkedSignature [17,13,11,3] [7,5] 17 17 19 94051 24 88 _ _ ⟨752408,1519375,40831,25123⟩ wheel70
    sums17.1 sums17.2 numericsignature6x7293

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x5005 : boundsSignature [13,11,7,5] [17,3] ⟨1710792,3128125,42929,24343⟩ :=
  checkedSignature [13,11,7,5] [17,3] 17 17 19 95044 32 124 _ _ ⟨1710792,3128125,42929,24343⟩ wheel102
    sums17.1 sums17.2 numericsignature6x5005

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x6545 : boundsSignature [17,11,7,5] [13,3] ⟨2285688,4090625,40172,24600⟩ :=
  checkedSignature [17,11,7,5] [13,3] 17 17 19 95237 24 96 _ _ ⟨2285688,4090625,40172,24600⟩ wheel78
    sums17.1 sums17.2 numericsignature6x6545

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x7735 : boundsSignature [17,13,7,5] [11,3] ⟨13735296,24171875,36624,23002⟩ :=
  checkedSignature [17,13,7,5] [11,3] 17 17 19 95384 20 76 _ _ ⟨13735296,24171875,36624,23002⟩ wheel66
    sums17.1 sums17.2 numericsignature6x7735

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x12155 : boundsSignature [17,13,11,5] [7,3] ⟨4671648,7596875,33273,22787⟩ :=
  checkedSignature [17,13,11,5] [7,3] 17 16 17 97326 12 48 _ _ ⟨4671648,7596875,33273,22787⟩ wheel42
    sums17.1 sums17.2 numericsignature6x12155

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x17017 : boundsSignature [17,13,11,7] [5,3] ⟨7080768,10635625,26468,18600⟩ :=
  checkedSignature [17,13,11,7] [5,3] 17 16 17 98344 8 28 _ _ ⟨7080768,10635625,26468,18600⟩ wheel30
    sums17.1 sums17.2 numericsignature6x17017

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x15015 : boundsSignature [13,11,7,5,3] [17] ⟨79908,284375,29798,18797⟩ :=
  checkedSignature [13,11,7,5,3] [17] 17 12 17 73249 16 32 _ _ ⟨79908,284375,29798,18797⟩ wheel34
    sums17.1 sums17.2 numericsignature6x15015

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x19635 : boundsSignature [17,11,7,5,3] [13] ⟨1298944,4090625,27779,18416⟩ :=
  checkedSignature [17,11,7,5,3] [13] 17 16 17 81184 12 24 _ _ ⟨1298944,4090625,27779,18416⟩ wheel26
    sums17.1 sums17.2 numericsignature6x19635

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x23205 : boundsSignature [17,13,7,5,3] [11] ⟨1629408,4834375,26645,18127⟩ :=
  checkedSignature [17,13,7,5,3] [11] 17 16 17 84865 10 20 _ _ ⟨1629408,4834375,26645,18127⟩ wheel22
    sums17.1 sums17.2 numericsignature6x23205

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x36465 : boundsSignature [17,13,11,5,3] [7] ⟨587168,1519375,23780,17073⟩ :=
  checkedSignature [17,13,11,5,3] [7] 17 16 17 91745 6 12 _ _ ⟨587168,1519375,23780,17073⟩ wheel14
    sums17.1 sums17.2 numericsignature6x36465

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x51051 : boundsSignature [17,13,11,7,3] [5] ⟨651072,1519375,21568,15927⟩ :=
  checkedSignature [17,13,11,7,3] [5] 17 16 17 94948 4 8 _ _ ⟨651072,1519375,21568,15927⟩ wheel10
    sums17.1 sums17.2 numericsignature6x51051

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x85085 : boundsSignature [17,13,11,7,5] [3] ⟨28202688,53178125,17451,13265⟩ :=
  checkedSignature [17,13,11,7,5] [3] 17 16 17 97926 2 4 _ _ ⟨28202688,53178125,17451,13265⟩ wheel6
    sums17.1 sums17.2 numericsignature6x85085

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signature6x255255 : boundsSignature [17,13,11,7,5,3] [] ⟨1634496,4834375,12892,9946⟩ :=
  checkedSignature [17,13,11,7,5,3] [] 17 16 17 93643 1 1 _ _ ⟨1634496,4834375,12892,9946⟩ wheel2
    sums17.1 sums17.2 numericsignature6x255255

theorem rootSumControl {t0 t1 t2 t3 t4 t5 t6 t7 : MassTree}
    (c0 : coversTree [] [7,5,3] t0)
    (c1 : coversTree [3] [7,5] t1)
    (c2 : coversTree [5] [7,3] t2)
    (c3 : coversTree [5,3] [7] t3)
    (c4 : coversTree [7] [5,3] t4)
    (c5 : coversTree [7,3] [5] t5)
    (c6 : coversTree [7,5] [3] t6)
    (c7 : coversTree [7,5,3] [] t7) :
    controls [] [] (fun u => ([t0,t1,t2,t4,t3,t5,t6,t7].map (upperTree u)).sum) := by
  intro n x y u hn hx cut
  have h := (splitControl 3 (splitControl 5 (splitControl 7 c0 c4) (splitControl 7 c2 c6)) (splitControl 5 (splitControl 7 c1 c5) (splitControl 7 c3 c7))) n x y u hn hx cut
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem signatureEnvelope {n x : ℕ} (hn : 8000 ≤ n) (hx : n/2 ≤ x) : massBound n x := by
  intro y u cut
  have emptySig (U : Finset ℕ) : signature U [] [] = U := by
    ext v
    simp [signature]
  rw [← emptySig (lowCapacity n x y)]
  exact rootSumControl
    (nodeControl 11 signature3x1 (nodeControl 13 signature4x1 (nodeControl 17 signature5x1 (leafControl signature6x1) (leafControl signature6x17)) (nodeControl 17 signature5x13 (leafControl signature6x13) (leafControl signature6x221))) (nodeControl 13 signature4x11 (nodeControl 17 signature5x11 (leafControl signature6x11) (leafControl signature6x187)) (nodeControl 17 signature5x143 (leafControl signature6x143) (leafControl signature6x2431))))
    (nodeControl 11 signature3x3 (nodeControl 13 signature4x3 (nodeControl 17 signature5x3 (leafControl signature6x3) (leafControl signature6x51)) (nodeControl 17 signature5x39 (leafControl signature6x39) (leafControl signature6x663))) (nodeControl 13 signature4x33 (nodeControl 17 signature5x33 (leafControl signature6x33) (leafControl signature6x561)) (nodeControl 17 signature5x429 (leafControl signature6x429) (leafControl signature6x7293))))
    (nodeControl 11 signature3x5 (nodeControl 13 signature4x5 (nodeControl 17 signature5x5 (leafControl signature6x5) (leafControl signature6x85)) (nodeControl 17 signature5x65 (leafControl signature6x65) (leafControl signature6x1105))) (nodeControl 13 signature4x55 (nodeControl 17 signature5x55 (leafControl signature6x55) (leafControl signature6x935)) (nodeControl 17 signature5x715 (leafControl signature6x715) (leafControl signature6x12155))))
    (nodeControl 11 signature3x15 (nodeControl 13 signature4x15 (nodeControl 17 signature5x15 (leafControl signature6x15) (leafControl signature6x255)) (nodeControl 17 signature5x195 (leafControl signature6x195) (leafControl signature6x3315))) (nodeControl 13 signature4x165 (nodeControl 17 signature5x165 (leafControl signature6x165) (leafControl signature6x2805)) (nodeControl 17 signature5x2145 (leafControl signature6x2145) (leafControl signature6x36465))))
    (nodeControl 11 signature3x7 (nodeControl 13 signature4x7 (nodeControl 17 signature5x7 (leafControl signature6x7) (leafControl signature6x119)) (nodeControl 17 signature5x91 (leafControl signature6x91) (leafControl signature6x1547))) (nodeControl 13 signature4x77 (nodeControl 17 signature5x77 (leafControl signature6x77) (leafControl signature6x1309)) (nodeControl 17 signature5x1001 (leafControl signature6x1001) (leafControl signature6x17017))))
    (nodeControl 11 signature3x21 (nodeControl 13 signature4x21 (nodeControl 17 signature5x21 (leafControl signature6x21) (leafControl signature6x357)) (nodeControl 17 signature5x273 (leafControl signature6x273) (leafControl signature6x4641))) (nodeControl 13 signature4x231 (nodeControl 17 signature5x231 (leafControl signature6x231) (leafControl signature6x3927)) (nodeControl 17 signature5x3003 (leafControl signature6x3003) (leafControl signature6x51051))))
    (nodeControl 11 signature3x35 (nodeControl 13 signature4x35 (nodeControl 17 signature5x35 (leafControl signature6x35) (leafControl signature6x595)) (nodeControl 17 signature5x455 (leafControl signature6x455) (leafControl signature6x7735))) (nodeControl 13 signature4x385 (nodeControl 17 signature5x385 (leafControl signature6x385) (leafControl signature6x6545)) (nodeControl 17 signature5x5005 (leafControl signature6x5005) (leafControl signature6x85085))))
    (nodeControl 11 signature3x105 (nodeControl 13 signature4x105 (nodeControl 17 signature5x105 (leafControl signature6x105) (leafControl signature6x1785)) (nodeControl 17 signature5x1365 (leafControl signature6x1365) (leafControl signature6x23205))) (nodeControl 13 signature4x1155 (nodeControl 17 signature5x1155 (leafControl signature6x1155) (leafControl signature6x19635)) (nodeControl 17 signature5x15015 (leafControl signature6x15015) (leafControl signature6x255255))))
    n x y u hn hx cut

end
end CoprimeCycles

theorem _root_.OMA.anc_solution : type_of% @Erdos883.erdos_883.parts.i :=
  CoprimeCycles.allFromMass fun _ hn =>
    ⟨CoprimeCycles.signatureEnvelope hn le_rfl,
      CoprimeCycles.signatureEnvelope hn (Nat.div_le_self _ _)⟩

end OMA_V1_E883


-- Step Erdos883.erdos_883.parts.i.R1.H2: hypothesis H2 of reduction Erdos883.erdos_883.parts.i.R1
-- Credit: @ryoiwata — this file is their ACCEPTED proofs/Erdos883.erdos_883.parts.i.R1.H1.lean (root proof vendored
-- in namespace OMA_V1_E883) with only the step header and target retargeted H1 -> H2 by @poyih (Claude Code,
-- claude-opus-5-5). H2 differs from H1 only in its range hypothesis (200000 ≤ n vs n < 200000), which the tail
-- never uses. All credit for the proof goes to the authors of the root proof and of the H1 assembly.
-- H2 := ∀ n : ℕ, 200000 ≤ n → ∀ A : Finset ℕ, A ⊆ Icc 1 n →     A.card = n/2+n/3-n/6+1 → ∀ k : ℕ, 3 ≤ k → 6*k ≤ n →     ¬ (2 ∈ A ∧ (∀ i < k, 6*i+3 ∈ A) ∧       (∀ i, i+1 < k → (if (6*i+4)%5=0 then 6*i+8 else 6*i+4) ∈ A)) →     (∀ u ∈ A, ¬ (2 ∣ u ∨ 3 ∣ u) →       ∀ v ∈ (Icc 1 n).filter (fun v => 2 ∣ v ∨ 3 ∣ v), v ∉ A →       ∃ z ∈ A, z ≠ u ∧ v.Coprime z ∧ ¬ u.Coprime z) →     2*k+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths

theorem OMA.solution : OMA.R_Erdos883_erdos_883_parts_i_R1.H2 := by
  intro n _ A hA hc k hk h6 _ _
  exact OMA.anc_solution n A hA (by omega) (2 * k + 1) ⟨k, rfl⟩ (by omega) (by omega)
