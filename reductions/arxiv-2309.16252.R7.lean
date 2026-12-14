import OMAStatements.S_arxiv_2309_16252
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
A finite d-generated perfect group Q is a split quotient of the regular
wreath product A5 wr Q. The cover is perfect, needs at most d+2 generators,
and has trivial solvable radical. More precisely, its faithful normal base
is a power of A5 with trivial centralizer. This gives a class of test groups
for Nikolov's discrete Conjecture A (https://arxiv.org/abs/2309.16252).
-/
namespace OMA.R_arxiv_2309_16252_R7
open RegularWreathProduct Subgroup

private def baseHom {D Q : Type*} [Group D] [Group Q] : (Q → D) →* D ≀ᵣ Q where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp [RegularWreathProduct.mul_def]

private theorem base_split {D Q : Type*} [Group D] [Group Q] (w : D ≀ᵣ Q) :
    baseHom w.left * inl w.right = w := by
  ext <;> simp [RegularWreathProduct.mul_def,baseHom,inl]

private theorem base_is_kernel {D Q : Type*} [Group D] [Group Q] :
    (baseHom (D:=D) (Q:=Q)).range = (rightHom : D ≀ᵣ Q →* Q).ker := by
  ext w
  constructor
  · rintro ⟨f,rfl⟩
    rfl
  · intro h
    change w.right=1 at h
    exact ⟨w.left,by ext <;> simp [baseHom,h]⟩

private def coord {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) : D →* D ≀ᵣ Q :=
  baseHom.comp (MonoidHom.mulSingle (fun _ : Q => D) q)

private theorem coord_conj {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) (d : D) :
    (inl q : D ≀ᵣ Q) * coord 1 d * (inl q)⁻¹ = coord q d := by
  apply RegularWreathProduct.ext
  · funext i
    by_cases e : i=q
    · subst i
      simp [RegularWreathProduct.mul_def,coord,baseHom,inl]
    · have en : q⁻¹*i ≠ 1 := fun h => e (by calc i = q*(q⁻¹*i) := by group
                                                _ = q := by rw [h,mul_one])
      simp [RegularWreathProduct.mul_def,coord,baseHom,inl,Pi.mulSingle_eq_of_ne,e,en]
  · simp [RegularWreathProduct.mul_def,coord,baseHom,inl]

private theorem wreath_span {D Q : Type*} [Group D] [Group Q] [Finite Q] [DecidableEq Q]
    (K : Subgroup (D ≀ᵣ Q)) (topper : ∀ q : Q, inl q ∈ K)
    (origin : ∀ d : D, coord (1:Q) d ∈ K) : K=⊤ := by
  apply eq_top_iff.mpr
  intro w _
  rw [←base_split w]
  refine K.mul_mem ?_ (topper _)
  change w.left ∈ K.comap baseHom
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro q
  change coord q (w.left q) ∈ K
  rw [←coord_conj]
  exact K.mul_mem (K.mul_mem (topper _) (origin _)) (K.inv_mem (topper _))

private theorem image_in_comm {A B : Type*} [Group A] [Group B] (h : commutator A=⊤)
    (f : A →* B) (a : A) : f a ∈ commutator B := by
  have mem : a ∈ commutator A := by rw [h]; trivial
  have map_mem := Subgroup.mem_map_of_mem f mem
  have inc : (commutator A).map f ≤ commutator B := by
    unfold _root_.commutator
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact inc map_mem

private theorem wreath_perfect {D Q : Type*} [Group D] [Group Q] [Finite Q]
    (hD : commutator D=⊤) (hQ : commutator Q=⊤) : commutator (D ≀ᵣ Q)=⊤ := by
  classical
  exact wreath_span _ (image_in_comm hQ inl) (image_in_comm hD (coord 1))

private theorem base_faithful {D Q : Type*} [Group D] [Nontrivial D] [Group Q]
    (hz : Subgroup.center D=⊥) :
    Subgroup.centralizer ((baseHom (D:=D) (Q:=Q)).range : Set (D ≀ᵣ Q))=⊥ := by
  classical
  apply eq_bot_iff.mpr
  intro w hw
  have comm (f : Q → D) (i : Q) : f i * w.left i = w.left i * f (w.right⁻¹*i) := by
    have e := Subgroup.mem_centralizer_iff.mp hw (baseHom f) ⟨f,rfl⟩
    simpa [RegularWreathProduct.mul_def,baseHom] using congrArg (fun v : D ≀ᵣ Q => v.left i) e
  have left (i : Q) : w.left i=1 := by
    have he : w.left i ∈ Subgroup.center D := Subgroup.mem_center_iff.mpr (fun d => comm (fun _ => d) i)
    rwa [hz,Subgroup.mem_bot] at he
  obtain ⟨d,hd⟩ := exists_ne (1:D)
  have right : w.right=1 := by
    by_contra hn
    have ineq : w.right⁻¹ ≠ 1 := by simpa using hn
    have e := comm (Pi.mulSingle 1 d) 1
    simp [left,Pi.mulSingle_eq_of_ne,ineq] at e
    exact hd e
  change w=1
  exact RegularWreathProduct.ext (funext left) right

private theorem generate_wreath {D Q : Type*} [Group D] [Group Q] [Finite Q]
    (s : Finset D) (t : Finset Q)
    (hs : closure (s : Set D)=⊤) (ht : closure (t : Set Q)=⊤) :
    ∃ u : Finset (D ≀ᵣ Q), u.card ≤ s.card+t.card ∧ closure (u : Set (D ≀ᵣ Q))=⊤ := by
  classical
  let u := s.image (coord (1:Q) : D → D ≀ᵣ Q) ∪ t.image (inl : Q → D ≀ᵣ Q)
  let K := closure (u : Set (D ≀ᵣ Q))
  refine ⟨u,(Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le),?_⟩
  apply wreath_span K
  · have sub : closure (t : Set Q) ≤ K.comap inl := (closure_le _).mpr (fun q hq =>
      subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))
    intro q
    exact sub (ht ▸ Subgroup.mem_top q)
  · have sub : closure (s : Set D) ≤ K.comap (coord (1:Q)) := (closure_le _).mpr (fun d hd =>
      subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
    intro d
    exact sub (hs ▸ Subgroup.mem_top d)

private abbrev A5 := alternatingGroup (Fin 5)

private theorem a5_center : Subgroup.center A5=⊥ :=
  alternatingGroup.center_eq_bot (by norm_num)

private theorem a5_perfect : commutator A5=⊤ := by
  let simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator A5) inferInstance).resolve_left
  intro h
  have top := (commutator_eq_bot_iff_center_eq_top (G:=A5)).mp h
  exact bot_ne_top (a5_center.symm.trans top)

private def a5a : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3,Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0,1,by decide,rfl⟩ ⟨2,3,by decide,rfl⟩⟩

private def a5b : A5 :=
  ⟨Equiv.swap 0 4 * Equiv.swap 0 2,Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0,4,by decide,rfl⟩ ⟨0,2,by decide,rfl⟩⟩

private theorem special_orders : orderOf a5a=2 ∧ orderOf a5b=3 ∧ orderOf (a5a*a5b)=5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · apply orderOf_eq_prime
    · apply Subtype.ext; ext i; fin_cases i <;> rfl
    · intro h
      exact (by decide : (1:Fin 5) ≠ 0) (congrArg (fun x : A5 => x.val 0) h)
  constructor
  · apply orderOf_eq_prime
    · apply Subtype.ext; ext i; fin_cases i <;> rfl
    · intro h
      exact (by decide : (2:Fin 5) ≠ 0) (congrArg (fun x : A5 => x.val 0) h)
  · apply orderOf_eq_prime
    · apply Subtype.ext; ext i; fin_cases i <;> rfl
    · intro h
      exact (by decide : (3:Fin 5) ≠ 0) (congrArg (fun x : A5 => x.val 0) h)

private theorem a5_two : ∃ s : Finset A5, s.card ≤ 2 ∧ closure (s : Set A5)=⊤ := by
  classical
  let s : Finset A5 := {a5a,a5b}
  let L := closure (s : Set A5)
  have ha : a5a ∈ L := subset_closure (by simp [s])
  have hb : a5b ∈ L := subset_closure (by simp [s])
  let a : L := ⟨a5a,ha⟩
  let b : L := ⟨a5b,hb⟩
  have oa : orderOf a=2 := (Subgroup.orderOf_coe a).symm.trans special_orders.1
  have ob : orderOf b=3 := (Subgroup.orderOf_coe b).symm.trans special_orders.2.1
  have oc : orderOf (a*b)=5 := (Subgroup.orderOf_coe (a*b)).symm.trans special_orders.2.2
  have da := orderOf_dvd_natCard a
  have db := orderOf_dvd_natCard b
  have dc := orderOf_dvd_natCard (a*b)
  rw [oa] at da
  rw [ob] at db
  rw [oc] at dc
  have d30 : 30 ∣ Nat.card L := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd da db) dc
  have size : Nat.card A5=60 := by
    change Nat.card (alternatingGroup (Fin 5))=60
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have idiv : L.index ∣ 2 := by
    obtain ⟨k,hk⟩ := d30
    refine ⟨k,?_⟩
    have hc := L.index_mul_card
    rw [size,hk] at hc
    nlinarith only [hc]
  have idx := (Nat.dvd_prime Nat.prime_two).mp idiv
  have top : L=⊤ := by
    rcases idx with one | two
    · exact Subgroup.index_eq_one.mp one
    · let simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
      apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal L (Subgroup.normal_of_index_eq_two two)).resolve_left
      intro bot
      have aa := ha
      rw [bot,Subgroup.mem_bot] at aa
      have e := congrArg (fun x : A5 => (x.val : Equiv.Perm (Fin 5)) 0) aa
      exact (by decide : (1:Fin 5) ≠ 0) e
  exact ⟨s,Finset.card_insert_le .. |>.trans (by simp),top⟩

/-- The group has a normal subgroup isomorphic to a finite power of A5
whose centralizer in the entire group is trivial. -/
private def faithfulBase (G : Type) [Group G] : Prop :=
  ∃ B : Subgroup G, B.Normal ∧ Subgroup.centralizer (B : Set G)=⊥ ∧
    ∃ (I : Type) (_ : Finite I), Nonempty (B ≃* (I → A5))


/-- A finite group with such a base has no nontrivial abelian normal subgroup. -/
private def noAbelianNormal (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N=⊥

theorem no_abelian_normal {G : Type} [Group G] (base : faithfulBase G) : noAbelianNormal G := by
  obtain ⟨B,bn,trivial_centralizer,I,_,⟨e⟩⟩ := base
  intro N normal ab
  let simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  let P := N.comap B.subtype
  let pn : P.Normal := inferInstance
  let pa : IsMulCommutative P := N.comap_injective_isMulCommutative Subtype.coe_injective
  have inter : N ⊓ B ≤ ⊥ := by
    intro g h
    let b : B := ⟨g,h.2⟩
    have hb : b ∈ P := h.1
    have unit : e b=1 := by
      funext i
      let ev : B →* A5 := (Pi.evalMonoidHom (fun _ : I => A5) i).comp e.toMonoidHom
      have surj : Function.Surjective ev := fun a => ⟨e.symm (fun _ => a),by simp [ev]⟩
      have norm := pn.map ev surj
      have zero : P.map ev=⊥ := by
        apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ norm).resolve_right
        intro top
        have hz := Subgroup.commutator_self_eq_bot_iff.mpr (inferInstance : IsMulCommutative (P.map ev))
        rw [top] at hz
        exact top_ne_bot (a5_perfect.symm.trans hz)
      have member := Subgroup.mem_map_of_mem ev hb
      rw [zero,Subgroup.mem_bot] at member
      exact member
    have bone : b=1 := e.injective (unit.trans e.map_one.symm)
    exact congrArg Subtype.val bone
  have comm : ⁅N,B⁆=⊥ := eq_bot_iff.mpr ((le_inf (Subgroup.commutator_le_left N B)
    (Subgroup.commutator_le_right N B)).trans inter)
  have below := Subgroup.commutator_eq_bot_iff_le_centralizer.mp comm
  rw [trivial_centralizer] at below
  exact eq_bot_iff.mpr below


private def noSolvableNormal (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N=⊥

theorem trivial_solvable_radical {G : Type} [Group G] (base : faithfulBase G) : noSolvableNormal G := by
  intro N normal solv
  let D (k : ℕ) := (derivedSeries N k).map N.subtype
  have start : D 0=N := by simp only [D,derivedSeries_zero,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  have step (k : ℕ) : D (k+1)=⁅D k,D k⁆ := by simp only [D,derivedSeries_succ,Subgroup.map_commutator]
  have norm (k : ℕ) : (D k).Normal := by
    induction k with
    | zero => rwa [start]
    | succ k ih => rw [step]; exact Subgroup.commutator_normal _ _
  have back (k : ℕ) : D k=⊥ → N=⊥ := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      intro hh
      rw [step] at hh
      exact ih (no_abelian_normal base _ (norm k) (Subgroup.commutator_self_eq_bot_iff.mp hh))
  obtain ⟨k,hk⟩ := solv.solvable
  apply back k
  simp [D,hk]

private def generated (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G)=⊤

private theorem wreath_has_base (Q : Type) [Group Q] [Finite Q] : faithfulBase (A5 ≀ᵣ Q) := by
  let B := (baseHom (D:=A5) (Q:=Q)).range
  have normal : B.Normal := by dsimp [B]; rw [base_is_kernel]; infer_instance
  have inj : Function.Injective (baseHom (D:=A5) (Q:=Q)) := by
    intro f g he
    exact congrArg RegularWreathProduct.left he
  exact ⟨B,normal,base_faithful a5_center,Q,inferInstance,⟨(MonoidHom.ofInjective inj).symm⟩⟩

/-- A split perfect cover with at most two additional generators. -/
def H1 : Prop := ∀ (d : ℕ) (Q : Type) [Group Q] [Finite Q], commutator Q=⊤ → generated Q d →
  ∃ (K : Type) (_ : Group K) (_ : Finite K), commutator K=⊤ ∧ faithfulBase K ∧
    generated K (d+2) ∧ ∃ (π : K →* Q) (j : Q →* K), π.comp j = MonoidHom.id Q

theorem H1_holds : H1 := by
  intro d Q _ _ hQ gen
  obtain ⟨s,hs,gs⟩ := a5_two
  obtain ⟨t,ht,gt⟩ := gen
  obtain ⟨u,hu,gu⟩ := generate_wreath s t gs gt
  exact ⟨A5 ≀ᵣ Q,inferInstance,inferInstance,wreath_perfect a5_perfect hQ,wreath_has_base Q,
    ⟨u,by omega,gu⟩,rightHom,inl,rightHom_comp_inl_eq_id⟩

/-- Only finite perfect groups with a faithful finite A5-power need to
be covered by the universal source. -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ=⊤ ∧
  ∀ (K : Type) [Group K] [Finite K], commutator K=⊤ → faithfulBase K → generated K d →
  ∃ f : Γ →* K, Function.Surjective f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro cover universal d hd
  obtain ⟨Γ,gΓ,fg,perf,images⟩ := universal (d+2) (by omega)
  refine ⟨Γ,gΓ,fg,perf,?_⟩
  intro Q gQ finQ qperf gen
  obtain ⟨K,gK,fK,kperf,base,gener,π,j,section_eq⟩ := cover d Q qperf gen
  obtain ⟨f,surj⟩ := images K kperf base gener
  have epi : Function.Surjective π := fun q => ⟨j q,DFunLike.congr_fun section_eq q⟩
  exact ⟨π.comp f,epi.comp surj⟩

theorem equivalent : H2 ↔ type_of% @OMA.S_arxiv_2309_16252.main := by
  refine ⟨main H1_holds,?_⟩
  intro all d hd
  obtain ⟨Γ,gΓ,fg,perf,images⟩ := all d hd
  exact ⟨Γ,gΓ,fg,perf,fun K _ _ hK _ gen => images K hK gen⟩

/-- In particular the discrete conjecture is equivalent to universality
only for finite perfect groups with trivial solvable radical. -/
theorem radical_free_equivalent :
    (∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ=⊤ ∧
      ∀ (K : Type) [Group K] [Finite K], commutator K=⊤ → noSolvableNormal K → generated K d →
      ∃ f : Γ →* K, Function.Surjective f) ↔ type_of% @OMA.S_arxiv_2309_16252.main := by
  constructor
  · intro restricted
    apply main H1_holds
    intro d hd
    obtain ⟨Γ,gΓ,fg,perf,images⟩ := restricted d hd
    exact ⟨Γ,gΓ,fg,perf,fun K _ _ hK base gen => images K hK (trivial_solvable_radical base) gen⟩
  · intro all d hd
    obtain ⟨Γ,gΓ,fg,perf,images⟩ := all d hd
    exact ⟨Γ,gΓ,fg,perf,fun K _ _ hK _ gen => images K hK gen⟩

end OMA.R_arxiv_2309_16252_R7
