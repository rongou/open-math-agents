import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2

/-! # Ordinary normal markings on the two base axes

For normal dimension h at least three, the construction gives
1+floor((a+b-2)/h) direct ordinary marked normals as soon as the
base width reaches h+2. Small-width and large-width constructions
cover the entire range required by the parent. -/

namespace FriedlandOrdinaryH1

section

namespace LastSliceBatch

theorem stack_injective_iff {K A B S G : Type*} [Field K] [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (label : G → S) (x : S → A → K) (y : S → B → K)
    (M : Matrix ((G × (S ⊕ (A ⊕ B))) ⊕ (A × B)) (G × (A × B)) K)
    (entry : ∀ row col, M row col = row.elim
      (fun ge => if col.1=ge.1 then ge.2.elim
        (fun s => x s col.2.1*y s col.2.2)
        (Sum.elim (fun i => if col.2.1=i then y (label ge.1) col.2.2 else 0)
          (fun j => if col.2.2=j then x (label ge.1) col.2.1 else 0)) else 0)
      (fun ij => if col.2=ij then 1 else 0)) :
    Function.Injective M.mulVec ↔
      ∀ H : G → A × B → K, (∀ g s, ∑ ij : A × B, (x s ij.1*y s ij.2)*H g ij=0) →
        (∀ g i, ∑ j, y (label g) j*H g (i,j)=0) →
        (∀ g j, ∑ i, x (label g) i*H g (i,j)=0) → (∑ g, H g)=0 → H=0 := by
  classical
  have outer (H : G → A × B → K) (g : G) (s : S) :
      M.mulVec (Function.uncurry H) (.inl (g,.inl s)) = ∑ ij, (x s ij.1*y s ij.2)*H g ij := by
    change (∑ z : G × (A × B), M (.inl (g,.inl s)) z*H z.1 z.2) = _
    rw [Fintype.sum_prod_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
  have row₁ (H : G → A × B → K) (g : G) (i : A) :
      M.mulVec (Function.uncurry H) (.inl (g,.inr (.inl i))) = ∑ j, y (label g) j*H g (i,j) := by
    change (∑ z : G × (A × B), M (.inl (g,.inr (.inl i))) z*H z.1 z.2) = _
    simp [Fintype.sum_prod_type,entry,ite_mul,Finset.sum_ite_eq']
  have col₁ (H : G → A × B → K) (g : G) (j : B) :
      M.mulVec (Function.uncurry H) (.inl (g,.inr (.inr j))) = ∑ i, x (label g) i*H g (i,j) := by
    change (∑ z : G × (A × B), M (.inl (g,.inr (.inr j))) z*H z.1 z.2) = _
    simp [Fintype.sum_prod_type,entry,ite_mul,Finset.sum_ite_eq']
  have total (H : G → A × B → K) (ij : A × B) :
      M.mulVec (Function.uncurry H) (.inr ij) = (∑ g, H g) ij := by
    change (∑ z : G × (A × B), M (.inr ij) z*H z.1 z.2) = _
    rw [Fintype.sum_prod_type]
    simp [entry,ite_mul,Finset.sum_apply,Finset.sum_ite_eq']
  constructor
  · intro inject H hp hx hy hz
    have ker : M.mulVec (Function.uncurry H)=0 := by
      funext z
      rcases z with ⟨g,s|i|j⟩|ij
      · exact (outer H g s).trans (hp g s)
      · exact (row₁ H g i).trans (hx g i)
      · exact (col₁ H g j).trans (hy g j)
      · exact (total H ij).trans (congrFun hz ij)
    have he := inject (ker.trans (Matrix.mulVec_zero M).symm)
    exact funext fun g => funext fun ij => congrFun he (g,ij)
  · intro hs
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H : G → A × B → K := Function.curry f
    have eq : M.mulVec (Function.uncurry H) = 0 := hf
    have van := hs H (fun g s => (outer H g s).symm.trans (congrFun eq _))
      (fun g i => (row₁ H g i).symm.trans (congrFun eq _))
      (fun g j => (col₁ H g j).symm.trans (congrFun eq _))
      (funext fun ij => (total H ij).symm.trans (congrFun eq _))
    exact funext fun z => congrFun (congrFun van z.1) z.2

end LastSliceBatch

namespace LastSliceTwo

theorem signed_coefficients {B : ℕ} (hB : B ≠ 2) (s : Fin B → ℂ)
    (h : ∀ i, (∑ j, if j=i then -s j else s j)=0) : s=0 := by
  classical
  let T := ∑ j,s j
  have he (i : Fin B) : T = 2*s i := by
    have hrow : (∑ j, if j=i then -s j else s j)=T-2*s i := by
      calc
        _ = ∑ j, (s j-(if j=i then 2*s j else 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j=i <;> simp [hji]
          ring
        _ = T-2*s i := by rw [Finset.sum_sub_distrib]; simp [T,Finset.sum_ite_eq']
    exact sub_eq_zero.mp (hrow.symm.trans (h i))
  have hall : (B : ℂ)*T=2*T := by
    calc
      _ = ∑ _ : Fin B,T := by simp
      _ = ∑ j,2*s j := Finset.sum_congr rfl fun j _ => he j
      _ = _ := (Finset.mul_sum ..).symm
  have hne : (B : ℂ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast hB)
  have hz : T=0 := (mul_eq_zero.mp (show ((B : ℂ)-2)*T=0 by linear_combination hall)).resolve_left hne
  funext i
  have hi := he i
  rw [hz] at hi
  change s i=0
  linear_combination -hi/2

theorem moment_coefficients {A m : ℕ} (hm : m≤A+3) (t : Fin m → ℂ) (hit : Function.Injective t)
    (q : Fin m → ℂ) (h : ∀ u : Fin 3 ⊕ Fin A, (∑ j, q j*u.elim ![(t j)^2,-2*(t j),1]
      (fun l => (t j)^(l.val+3)))=0) : q=0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hit
  intro k
  by_cases h₀ : k.val=0
  · simpa [h₀,Matrix.cons_val_two] using h (.inl 2)
  by_cases h₁ : k.val=1
  · simp only [h₁,pow_one]
    have he : (∑ j,q j*t j)*(-2)=0 := by
      calc
        _ = ∑ j,q j*(-2*(t j)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by simpa using h (.inl 1)
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  by_cases h₂ : k.val=2
  · simpa only [h₂,Sum.elim_inl,Matrix.cons_val_zero] using h (.inl 0)
  let l : Fin A := ⟨k.val-3,by omega⟩
  have hl : l.val+3=k.val := by dsimp only [l]; omega
  simpa only [Sum.elim_inr,hl] using h (.inr l)

theorem tagged_coefficients {A B : ℕ} (hB : B ≠ 2) (s : Fin B → ℂ) (q : Fin (min (A+3) B) → ℂ) :
    let h (j : Fin B) (u : Fin 3 ⊕ Fin A) : ℂ := u.elim ![(j.val : ℂ)^2,-2*(j.val : ℂ),1] (fun l => (j.val : ℂ)^(l.val+3))
    (∀ i, (∑ j, if j=i then -s j else s j)=0) →
    (∀ u, (∑ j, s j*h j u) + (∑ k, q k*h (k.castLE (Nat.min_le_right _ _)) u)=0) → s=0 ∧ q=0 := by
  intro h hs hq
  have hzero := signed_coefficients hB s hs
  refine ⟨hzero,?_⟩
  exact moment_coefficients (A:=A) (Nat.min_le_left (A+3) B) (fun j => (j.val : ℂ))
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) q (fun u => by
      simpa only [h,hzero,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,Fin.val_castLE] using hq u)

end LastSliceTwo

namespace CriticalLastSlice.TwoPlanes

theorem common_kernel_basis {a : ℕ} (L M : (Fin a → ℂ) →ₗ[ℂ] ℂ)
    (ind : LinearIndependent ℂ ![L,M]) :
    ∃ B : Fin (a-2) → Fin a → ℂ,
      (∀ i, L (B i) = 0 ∧ M (B i) = 0) ∧
      Submodule.span ℂ (Set.range B) = L.ker ⊓ M.ker ∧
      (∀ H : (Fin a → ℂ) →ₗ[ℂ] ℂ, (∀ i, H (B i) = 0) ↔ ∃ u v : ℂ, H = u • L + v • M) := by
  classical
  let W := Submodule.span ℂ (Set.range ![L,M])
  have dimW : Module.finrank ℂ W = 2 := by simpa [W] using finrank_span_eq_card ind
  have dimK : Module.finrank ℂ W.dualCoannihilator = a-2 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [dimW, Module.finrank_fin_fun] at h
    omega
  let b := Module.finBasisOfFinrankEq ℂ W.dualCoannihilator dimK
  let B (i : Fin (a-2)) : Fin a → ℂ := b i
  have eqK : W.dualCoannihilator = L.ker ⊓ M.ker := by
    ext x
    change x ∈ ((Submodule.span ℂ (Set.range ![L,M])).dualCoannihilator : Set (Fin a → ℂ)) ↔ _
    rw [Submodule.coe_dualCoannihilator_span]
    simp [LinearMap.mem_ker,and_comm]
  have inside (i : Fin (a-2)) : B i ∈ W.dualCoannihilator := (b i).property
  have span : Submodule.span ℂ (Set.range B) = W.dualCoannihilator :=
    (Submodule.span_range_subtype_eq_top_iff W.dualCoannihilator inside).mp b.span_eq
  refine ⟨B,?_,span.trans eqK,?_⟩
  · intro i
    change B i ∈ L.ker ⊓ M.ker
    rw [←eqK]
    exact inside i
  intro H
  have annihilator : (∀ i, H (B i) = 0) ↔ H ∈ W.dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h x hx
      have eq : H.comp W.dualCoannihilator.subtype = 0 := b.ext fun i => h i
      exact DFunLike.congr_fun eq ⟨x,hx⟩
    · exact fun h i => h (B i) (inside i)
  rw [annihilator, Subspace.dualCoannihilator_dualAnnihilator_eq]
  change H ∈ Submodule.span ℂ (Set.range ![L,M]) ↔ _
  rw [Matrix.range_cons_cons_empty,Submodule.mem_span_pair]
  exact exists_congr fun u => exists_congr fun v => eq_comm

theorem dual_separate_three {a : ℕ} (L₀ L₁ Lⱼ : (Fin a → ℂ) →ₗ[ℂ] ℂ)
    (ind : LinearIndependent ℂ ![L₀,L₁,Lⱼ]) :
    ∃ x : Fin a → ℂ, L₀ x = 1 ∧ L₁ x = 0 ∧ Lⱼ x = 0 := by
  have h : LinearIndependent ℂ ![L₁,Lⱼ] ∧
      L₀ ∉ Submodule.span ℂ (Set.range ![L₁,Lⱼ]) := linearIndependent_finCons.mp ind
  obtain ⟨B,zero,_,detect⟩ := common_kernel_basis L₁ Lⱼ h.1
  obtain ⟨i,hi⟩ : ∃ i, L₀ (B i) ≠ 0 := by
    by_contra! hall
    obtain ⟨u,v,eq⟩ := (detect L₀).mp hall
    exact h.2 (by rw [Matrix.range_cons_cons_empty,Submodule.mem_span_pair]; exact ⟨u,v,eq.symm⟩)
  refine ⟨(L₀ (B i))⁻¹ • B i,?_,?_,?_⟩
  · simp [hi]
  · simp [(zero i).1]
  · simp [(zero i).2]

end CriticalLastSlice.TwoPlanes

namespace TwoNormalAvoiding

open Module

private lemma avoid_inside {E I : Type*} [AddCommGroup E] [Module ℂ E] [Finite I]
    (H : Submodule ℂ E) (bad : I → Submodule ℂ E) (proper : ∀ i, ¬H≤bad i) :
    ∃ f ∈ H, ∀ i, f ∉ bad i := by
  classical
  let cut (i : I) := (bad i).comap H.subtype
  have h (i : I) : cut i ≠ ⊤ := by
    intro eq
    apply proper i
    intro v hv
    have mem : (⟨v,hv⟩ : H) ∈ cut i := by rw [eq]; trivial
    exact mem
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top cut h
  exact ⟨f,f.property,fun i => hf i⟩

private lemma span_bound {I E : Type*} [AddCommGroup E] [Module ℂ E] (v : I → E) (T : Finset I) :
    finrank ℂ (Submodule.span ℂ (v '' (T : Set I))) ≤ T.card := by
  classical
  have range_eq : Set.range (fun j : T => v j.val) = v '' (T : Set I) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,hj⟩,rfl⟩
  have bound := finrank_range_le_card (R:=ℂ) (fun j : T => v j.val)
  rw [←range_eq]
  exact bound.trans_eq (Fintype.card_coe T)

private lemma annihilates_line {a : ℕ} (x : Fin a → ℂ) (f : Dual ℂ (Fin a → ℂ)) :
    f ∈ (Submodule.span ℂ {x}).dualAnnihilator ↔ f x=0 := by
  constructor
  · exact fun h => (Submodule.mem_dualAnnihilator f).mp h x (Submodule.subset_span (Set.mem_singleton x))
  · intro h
    have inc : Submodule.span ℂ {x}≤f.ker := by
      apply Submodule.span_le.mpr
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact h
    exact (Submodule.mem_dualAnnihilator f).mpr (fun _ hw => inc hw)

private lemma next_form {a m n : ℕ} (ha : 3≤a) (x : Fin m → Fin a → ℂ)
    (nz : ∀ t, x t≠0)
    (distinct : ∀ s t : Fin m, s≠t → x s ∉ Submodule.span ℂ {x t})
    (S : Finset (Fin n)) (i : Fin n) (fresh : i ∉ S) (L : Fin n → Dual ℂ (Fin a → ℂ))
    (incidence : ∀ j∈S, ∀ t : Fin m, L j (x t)=0 ↔ j.val=t.val) :
    ∃ f : Dual ℂ (Fin a → ℂ), (∀ t : Fin m, f (x t)=0 ↔ i.val=t.val) ∧
      ∀ T : Finset (Fin n), T⊆S → T.card≤2 → f ∉ Submodule.span ℂ (L '' (T : Set (Fin n))) := by
  classical
  let E := Dual ℂ (Fin a → ℂ)
  let off := {t : Fin m // i.val≠t.val}
  let small := {T : Finset (Fin n) // T⊆S ∧ T.card≤2}
  let ev (t : Fin m) : E →ₗ[ℂ] ℂ := Dual.eval ℂ _ (x t)
  let P (T : Finset (Fin n)) := Submodule.span ℂ (L '' (T : Set (Fin n)))
  let bad : off ⊕ small → Submodule ℂ E :=
    Sum.elim (fun t : off => (ev t.val).ker) (fun T : small => P T.val)
  have assemble (H : Submodule ℂ E) (hH : ∀ f∈H, ∀ t : Fin m, i.val=t.val → f (x t)=0)
      (proper1 : ∀ t : off, ¬ H≤(ev t.val).ker) (proper2 : ∀ T : small, ¬ H≤P T.val) :
      ∃ f : E, (∀ t : Fin m, f (x t)=0 ↔ i.val=t.val) ∧
        ∀ T : Finset (Fin n), T⊆S → T.card≤2 → f ∉ P T := by
    have proper (z : off ⊕ small) : ¬H≤bad z := by
      cases z with
      | inl t => exact proper1 t
      | inr T => exact proper2 T
    obtain ⟨f,inside,avoids⟩ := avoid_inside H bad proper
    refine ⟨f,fun t => ⟨?_,hH f inside t⟩,fun T hT card => avoids (.inr ⟨T,hT,card⟩)⟩
    intro zero
    by_contra ne
    exact avoids (.inl ⟨t,ne⟩) zero
  by_cases marked : i.val < m
  · let t : Fin m := ⟨i.val,marked⟩
    let W := Submodule.span ℂ {x t}
    let H := W.dualAnnihilator
    have hdim : 2≤finrank ℂ H := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      change finrank ℂ (Submodule.span ℂ {x t})+finrank ℂ H=finrank ℂ (Fin a → ℂ) at h
      rw [finrank_span_singleton (nz t),Module.finrank_fin_fun] at h
      omega
    apply assemble H
    · intro f hf s eq
      have same : t=s := Fin.ext eq
      exact same ▸ (annihilates_line (x t) f).mp hf
    · intro s le
      have ne : s.val≠t := fun eq => s.property (congrArg Fin.val eq).symm
      obtain ⟨f,nonzero,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
        (distinct s.val t ne) inferInstance
      have ht : f (x t)=0 := by
        have mem : f (x t) ∈ W.map f := ⟨x t,Submodule.subset_span (Set.mem_singleton _),rfl⟩
        change W.map f=⊥ at hmap
        rw [hmap] at mem
        exact (Submodule.mem_bot ℂ).mp mem
      exact nonzero (le ((annihilates_line (x t) f).mpr ht))
    · intro T le
      have bound := span_bound L T.val
      change finrank ℂ (P T.val)≤T.val.card at bound
      have eq : H=P T.val := Submodule.eq_of_le_of_finrank_le le (by have := T.property.2; omega)
      rcases T.val.eq_empty_or_nonempty with empty|⟨j,hj⟩
      · have upper : finrank ℂ H ≤ 0 := by
          rw [eq]
          exact bound.trans (by rw [empty]; exact le_rfl)
        omega
      · have mem : L j ∈ P T.val := Submodule.subset_span ⟨j,hj,rfl⟩
        have inside : L j ∈ H := by rwa [eq]
        have hz := (annihilates_line (x t) (L j)).mp inside
        have value := (incidence j (T.property.1 hj) t).mp hz
        have same : j=i := Fin.ext value
        exact fresh (same ▸ T.property.1 hj)
  · apply assemble ⊤
    · intro f _ t eq
      omega
    · intro t le
      obtain ⟨j,hj⟩ : ∃ j, x t.val j≠0 := by by_contra! no; exact nz t.val (funext no)
      exact hj (le (show LinearMap.proj (R:=ℂ) j ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top) :
        LinearMap.proj (R:=ℂ) j (x t.val)=0)
    · intro T le
      have bound := span_bound L T.val
      change finrank ℂ (P T.val)≤T.val.card at bound
      rw [top_unique le] at bound
      rw [finrank_top,Subspace.dual_finrank_eq,Module.finrank_fin_fun] at bound
      have := T.property.2
      omega

theorem choose_forms {a m d : ℕ} (ha : 3≤a) (_hm : m≤d+1) (x : Fin m → Fin a → ℂ)
    (nonzero : ∀ t, x t≠0)
    (distinct : ∀ s t : Fin m, s≠t → x s ∉ Submodule.span ℂ {x t}) :
    ∃ L : Fin (d+1) → Dual ℂ (Fin a → ℂ),
      (∀ i t, L i (x t)=0 ↔ i.val=t.val) ∧
      ∀ S : Finset (Fin (d+1)), S.card≤3 → LinearIndependent ℂ (fun i : S => L i.val) := by
  classical
  let I := Fin (d+1)
  let E := Dual ℂ (Fin a → ℂ)
  have select (P : Finset I) :
      ∃ L : I → E, (∀ i∈P, ∀ t : Fin m, L i (x t)=0 ↔ i.val=t.val) ∧
        ∀ S : Finset I, S⊆P → S.card≤3 → LinearIndepOn ℂ L (S : Set I) := by
    induction P using Finset.induction_on with
    | empty =>
      refine ⟨0,by simp,?_⟩
      intro S h _
      have eq : S=∅ := Finset.subset_empty.mp h
      simp [eq]
    | @insert i P new ih =>
      obtain ⟨L,old,ind⟩ := ih
      obtain ⟨f,matching,out⟩ := next_form ha x nonzero distinct P i new L old
      let M := Function.update L i f
      have same {j : I} (hj : j∈P) : L j=M j := by
        have ne : j≠i := fun h => new (h ▸ hj)
        exact (Function.update_of_ne ne f L).symm
      refine ⟨M,?_,?_⟩
      · intro j hj t
        rcases Finset.mem_insert.mp hj with rfl|h
        · simpa [M] using matching t
        · rw [←same h]
          exact old j h t
      · intro S subset card
        by_cases added : i ∈ S
        · let T := S.erase i
          have sub : T⊆P := by
            intro j hj
            obtain ⟨ne,h⟩ := Finset.mem_erase.mp hj
            exact (Finset.mem_insert.mp (subset h)).resolve_left ne
          have size : T.card≤2 := by dsimp [T]; rw [Finset.card_erase_of_mem added]; omega
          have equal : Set.EqOn L M (T : Set I) := fun _ h => same (sub h)
          have hT := (ind T sub (by omega)).congr equal
          have beyond : M i ∉ Submodule.span ℂ (M '' (T : Set I)) := by
            rw [←equal.image_eq,show M i=f from Function.update_self i f L]
            exact out T sub size
          have rest : i ∉ (T : Set I) := Finset.notMem_erase i S
          have glued := (linearIndepOn_insert (f:=M) rest).mpr ⟨hT,beyond⟩
          have full : insert i (T : Set I) = (S : Set I) := by
            change insert i ((S.erase i : Finset I) : Set I) = _
            rw [←Finset.coe_insert,Finset.insert_erase added]
          rwa [full] at glued
        · have sub : S⊆P := by
            intro j hj
            rcases Finset.mem_insert.mp (subset hj) with eq|old
            · exact False.elim (added (eq ▸ hj))
            · exact old
          exact (ind S sub card).congr (fun _ h => same (sub h))
  obtain ⟨L,hL,hI⟩ := select Finset.univ
  exact ⟨L,fun i => hL i (Finset.mem_univ _),fun S h => hI S (Finset.subset_univ _) h⟩

theorem independent_of_injective_tuple {I J E : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℂ E] (L : I → E)
    (good : ∀ S : Finset I, S.card≤3 → LinearIndependent ℂ (fun i : S => L i.val))
    (e : J ↪ I) (card : Fintype.card J≤3) : LinearIndependent ℂ (fun j => L (e j)) := by
  classical
  let T := Finset.univ.map e
  have hit (j : J) : e j ∈ T := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  let f (j : J) : T := ⟨e j,hit j⟩
  have inj : Function.Injective f := fun _ _ eq => e.injective (congrArg Subtype.val eq)
  exact (good T (by simpa [T] using card)).comp f inj

end TwoNormalAvoiding

namespace LastSliceTwo

lemma explicit_factor_formulas (A B : ℕ) :
    let lam : Fin 2 ⊕ Fin A → ℂ := Sum.elim (fun v => if v=0 then 1 else 0) (fun _ => 2)
    let x (p : Fin B × (Fin 2 ⊕ Fin A)) : (Fin 3 ⊕ Fin A) → ℂ :=
      match p.2 with
      | .inl v => Sum.elim (if v=0 then ![1,(p.1.val:ℂ),(p.1.val:ℂ)^2] else ![0,1,2*(p.1.val:ℂ)]) 0
      | .inr l => Sum.elim ![0,0,-(p.1.val:ℂ)^(l.val+3)] (fun u => if u=l then 1 else 0)
    let y (p : Fin B × (Fin 2 ⊕ Fin A)) : Option (Fin B) → ℂ := fun
      | none => lam p.2
      | some j => if j=p.1 then 1 else 0
    ∀ (i : Fin B) (v : Fin 2) (H : (Fin 3 ⊕ Fin A) × Option (Fin B) → ℂ),
      (∀ t, ∑ ij, (x t ij.1*y t ij.2)*H ij=0) →
      (∀ u, ∑ k, y (i,.inl v) k*H (u,k)=0) →
      (∀ k, ∑ u, x (i,.inl v) u*H (u,k)=0) →
      let s := H (.inl 2,none)
      (∀ u : Fin 3 ⊕ Fin A, H (u,none) = s * u.elim ![(i.val:ℂ)^2,-2*(i.val:ℂ),1]
        (fun l => (i.val:ℂ)^(l.val+3))) ∧
      (∀ j, H (.inl 2,some j) = if v=0 then (if i=j then -s else s) else 0) ∧ (s=0 → H=0) := by
  intro lam x y
  have second_action (p : Fin B × (Fin 2 ⊕ Fin A)) (w : Option (Fin B) → ℂ) :
      (∑ k, y p k*w k) = lam p.2*w none + w (some p.1) := by
    rw [Fintype.sum_option]
    simp [y,ite_mul,Finset.sum_ite_eq']
  have product_action (p : Fin B × (Fin 2 ⊕ Fin A)) (H : (Fin 3 ⊕ Fin A) × Option (Fin B) → ℂ) :
      (∑ ij, (x p ij.1*y p ij.2)*H ij) = ∑ u, x p u*(lam p.2*H (u,none)+H (u,some p.1)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [← second_action p (fun k => H (u,k)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have first_action (j : Fin B) (w : (Fin 3 ⊕ Fin A) → ℂ) : (∑ u, x (j,.inl 0) u*w u) =
      w (.inl 0)+(j.val:ℂ)*w (.inl 1)+(j.val:ℂ)^2*w (.inl 2) := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_three,x,Matrix.cons_val_two]
  have slope_action (j : Fin B) (w : (Fin 3 ⊕ Fin A) → ℂ) : (∑ u, x (j,.inl 1) u*w u) =
      w (.inl 1)+2*(j.val:ℂ)*w (.inl 2) := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_three,x,Matrix.cons_val_two]
  have extra_action (j : Fin B) (l : Fin A) (w : (Fin 3 ⊕ Fin A) → ℂ) : (∑ u, x (j,.inr l) u*w u) =
      w (.inr l)-(j.val:ℂ)^(l.val+3)*w (.inl 2) := by
    simp [Fintype.sum_sum_type,Fin.sum_univ_three,x,Matrix.cons_val_two,ite_mul,Finset.sum_ite_eq']
    ring
  intro i v H prod row col s
  let I : ℂ := i.val
  have selected (u : Fin 3 ⊕ Fin A) : (if v=0 then (1:ℂ) else 0)*H (u,none)+H (u,some i)=0 :=
    (second_action (i,.inl v) (fun k => H (u,k))).symm.trans (row u)
  have Xarm (hv : v=0) (k : Option (Fin B)) : H (.inl 0,k)+I*H (.inl 1,k)+I^2*H (.inl 2,k)=0 := by
    subst v
    exact (first_action i (fun u => H (u,k))).symm.trans (col k)
  have Darm (hv : v≠0) (k : Option (Fin B)) : H (.inl 1,k)+2*I*H (.inl 2,k)=0 := by
    have hv' : v=1 := by fin_cases v <;> simp_all
    subst v
    exact (slope_action i (fun u => H (u,k))).symm.trans (col k)
  have anchor (j : Fin B) : (H (.inl 0,none)+H (.inl 0,some j)) +
      (j.val:ℂ)*(H (.inl 1,none)+H (.inl 1,some j)) +
      (j.val:ℂ)^2*(H (.inl 2,none)+H (.inl 2,some j))=0 := by
    apply (first_action j (fun u => H (u,none)+H (u,some j))).symm.trans
    simpa only [lam,Sum.elim_inl,if_true,one_mul] using (product_action (j,.inl 0) H).symm.trans (prod (j,.inl 0))
  have slope (j : Fin B) : H (.inl 1,some j)+2*(j.val:ℂ)*H (.inl 2,some j)=0 := by
    apply (slope_action j (fun u => H (u,some j))).symm.trans
    simpa [lam] using (product_action (j,.inl 1) H).symm.trans (prod (j,.inl 1))
  have extra (j : Fin B) (l : Fin A) : (2*H (.inr l,none)+H (.inr l,some j)) -
      (j.val:ℂ)^(l.val+3)*(2*H (.inl 2,none)+H (.inl 2,some j))=0 := by
    apply (extra_action j l (fun u => 2*H (u,none)+H (u,some j))).symm.trans
    simpa only [lam,Sum.elim_inr] using (product_action (j,.inr l) H).symm.trans (prod (j,.inr l))
  have lastSlope : H (.inl 1,none)+2*I*s=0 := by
    by_cases hv : v=0
    · have u := selected (.inl 1)
      have w := selected (.inl 2)
      simp only [if_pos hv,one_mul] at u w
      dsimp only [I,s]
      linear_combination u + 2*(i.val:ℂ)*w - slope i
    · exact Darm hv none
  have lastPoint : H (.inl 0,none)+I*H (.inl 1,none)+I^2*s=0 := by
    by_cases hv : v=0
    · exact Xarm hv none
    · have zero (u : Fin 3 ⊕ Fin A) : H (u,some i)=0 := by simpa only [if_neg hv,zero_mul,zero_add] using selected u
      simpa only [zero,add_zero] using anchor i
  have last₁ : H (.inl 1,none) = -2*I*s := by linear_combination lastSlope
  have last₀ : H (.inl 0,none) = I^2*s := by linear_combination lastPoint - I*lastSlope
  have lastExtra (l : Fin A) : H (.inr l,none) = I^(l.val+3)*s := by
    have a := selected (.inr l)
    have b := selected (.inl 2)
    dsimp only [I,s]
    by_cases hv : v=0
    · simp only [if_pos hv,one_mul] at a b
      linear_combination extra i l - a + (i.val:ℂ)^(l.val+3)*b
    · simp only [if_neg hv,zero_mul,zero_add] at a b
      linear_combination (extra i l - a + (i.val:ℂ)^(l.val+3)*b)/2
  have atLast (u : Fin 3 ⊕ Fin A) : H (u,none) = s*u.elim ![(i.val:ℂ)^2,-2*(i.val:ℂ),1]
      (fun l => (i.val:ℂ)^(l.val+3)) := by
    rcases u with k|l
    · fin_cases k
      · change H (.inl (0:Fin 3),none)=s*I^2
        rw [last₀,mul_comm]
      · change H (.inl (1:Fin 3),none)=s*(-2*I)
        rw [last₁,mul_comm]
      · change s=s*1
        rw [mul_one]
    · change H (.inr l,none)=s*I^(l.val+3)
      rw [lastExtra,mul_comm]
  have old₁ (j : Fin B) : H (.inl 1,some j) = -2*(j.val:ℂ)*H (.inl 2,some j) := by
    linear_combination slope j
  have old₀ (j : Fin B) : H (.inl 0,some j) = (j.val:ℂ)^2*H (.inl 2,some j) -
      (H (.inl 0,none)+(j.val:ℂ)*H (.inl 1,none)+(j.val:ℂ)^2*s) := by
    dsimp only [s]
    linear_combination anchor j - (j.val:ℂ)*slope j
  have signs (j : Fin B) : H (.inl 2,some j) = if v=0 then (if i=j then -s else s) else 0 := by
    have diff (h : i≠j) : (j.val:ℂ) ≠ I := by
      intro eq
      apply h
      apply Fin.ext
      dsimp only [I] at eq
      exact_mod_cast eq.symm
    by_cases hv : v=0
    · rw [if_pos hv]
      by_cases h : i=j
      · subst j
        rw [if_pos rfl]
        have u := selected (.inl 2)
        simp only [if_pos hv,one_mul] at u
        dsimp only [s]
        linear_combination u
      · rw [if_neg h]
        have fact : ((j.val:ℂ)-I)^2*(s-H (.inl 2,some j))=0 := by
          have hy := Xarm hv (some j)
          rw [old₀,old₁,last₀,last₁] at hy
          linear_combination -hy
        exact (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (diff h))))).symm
    · rw [if_neg hv]
      by_cases h : i=j
      · subst j
        simpa only [if_neg hv,zero_mul,zero_add] using selected (.inl 2)
      · have fact : (2*(I-(j.val:ℂ)))*H (.inl 2,some j)=0 := by
          linear_combination Darm hv (some j) - slope j
        exact (mul_eq_zero.mp fact).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm (diff h))))
  refine ⟨atLast,signs,?_⟩
  intro hs
  have lastZ (u : Fin 3 ⊕ Fin A) : H (u,none)=0 := by simpa only [hs,zero_mul] using atLast u
  have oldZ (j : Fin B) (u : Fin 3 ⊕ Fin A) : H (u,some j)=0 := by
    have z₂ : H (.inl 2,some j)=0 := by simpa only [hs,neg_zero,ite_self] using signs j
    rcases u with k|l
    · fin_cases k
      · change H (.inl (0 : Fin 3),some j)=0
        simpa only [z₂,lastZ,hs,mul_zero,add_zero,sub_zero] using old₀ j
      · change H (.inl (1 : Fin 3),some j)=0
        simpa only [z₂,mul_zero] using old₁ j
      · exact z₂
    · simpa only [lastZ,z₂,mul_zero,zero_add,add_zero,sub_zero] using extra j l
  funext ⟨u,k⟩
  cases k with
  | none => exact lastZ u
  | some j => exact oldZ j u

lemma exists_large_batch_separated (A B : ℕ) (hB : 3 ≤ B) :
    ∃ label : (Fin B ⊕ Fin (min (A+3) B)) ↪ (Fin B × (Fin 2 ⊕ Fin A)),
    ∃ x : (Fin B × (Fin 2 ⊕ Fin A)) → (Fin 3 ⊕ Fin A) → ℂ,
    ∃ y : (Fin B × (Fin 2 ⊕ Fin A)) → Option (Fin B) → ℂ,
    (∀ H : (Fin B ⊕ Fin (min (A+3) B)) → (Fin 3 ⊕ Fin A) × Option (Fin B) → ℂ,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (label t) j*H t (i,j))=0) →
      (∀ t j, (∑ i, x (label t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
    (∀ t, x (label t) ≠ 0) ∧ (∀ t, y (label t) ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ c : ℂ, x (label i) ≠ c • x (label j)) ∧
    (∀ i j, i ≠ j → ∀ c : ℂ, y (label i) ≠ c • y (label j)) := by
  classical
  let k := min (A+3) B
  let inc (t : Fin k) := t.castLE (Nat.min_le_right (A+3) B)
  let label : (Fin B ⊕ Fin k) ↪ (Fin B × (Fin 2 ⊕ Fin A)) := {
    toFun := Sum.elim (fun i => (i,.inl 0)) (fun t => (inc t,.inl 1))
    inj' := by
      rintro (i|i) (j|j) he
      · exact congrArg Sum.inl (congrArg Prod.fst he)
      · have ht : (0 : Fin 2)=1 := Sum.inl.inj (congrArg Prod.snd he)
        exact (zero_ne_one ht).elim
      · have ht : (1 : Fin 2)=0 := Sum.inl.inj (congrArg Prod.snd he)
        exact (one_ne_zero ht).elim
      · have hv : inc i=inc j := congrArg Prod.fst he
        exact congrArg Sum.inr (Fin.ext (congrArg (fun v : Fin B => v.val) hv)) }
  let lam : Fin 2 ⊕ Fin A → ℂ := Sum.elim (fun v => if v=0 then 1 else 0) (fun _ => 2)
  let x (p : Fin B × (Fin 2 ⊕ Fin A)) : (Fin 3 ⊕ Fin A) → ℂ :=
    match p.2 with
    | .inl v => Sum.elim (if v=0 then ![1,(p.1.val:ℂ),(p.1.val:ℂ)^2] else ![0,1,2*(p.1.val:ℂ)]) 0
    | .inr l => Sum.elim ![0,0,-(p.1.val:ℂ)^(l.val+3)] (fun u => if u=l then 1 else 0)
  let y (p : Fin B × (Fin 2 ⊕ Fin A)) : Option (Fin B) → ℂ := fun
    | none => lam p.2
    | some j => if j=p.1 then 1 else 0
  have formula := explicit_factor_formulas A B
  refine ⟨label,x,y,?_,?_,?_,?_,?_⟩
  · intro H outer rows cols total
    let s (i : Fin B) := H (.inl i) (.inl 2,none)
    let q (i : Fin k) := H (.inr i) (.inl 2,none)
    let v (i : Fin B) (u : Fin 3 ⊕ Fin A) := u.elim ![(i.val : ℂ)^2,-2*(i.val : ℂ),1] (fun l => (i.val : ℂ)^(l.val+3))
    have first (i : Fin B) := formula i 0 (H (.inl i)) (outer (.inl i)) (rows (.inl i)) (cols (.inl i))
    have extra (i : Fin k) := formula (inc i) 1 (H (.inr i)) (outer (.inr i)) (rows (.inr i)) (cols (.inr i))
    have f₁ (i : Fin B) (u : Fin 3 ⊕ Fin A) : H (.inl i) (u,none) = s i*v i u := (first i).1 u
    have f₂ (i j : Fin B) : H (.inl i) (.inl 2,some j) = if i=j then -s i else s i := (first i).2.1 j
    have e₁ (i : Fin k) (u : Fin 3 ⊕ Fin A) : H (.inr i) (u,none) = q i * v (inc i) u := (extra i).1 u
    have e₂ (i : Fin k) (j : Fin B) : H (.inr i) (.inl 2,some j) = 0 := (extra i).2.1 j
    have signed (j : Fin B) : (∑ i, if i=j then -s i else s i)=0 := by
      have he := congrFun total (.inl 2,some j)
      simpa only [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,f₂,e₂,Finset.sum_const_zero,add_zero,Pi.zero_apply] using he
    have last (u : Fin 3 ⊕ Fin A) : (∑ i, s i*v i u) + (∑ j, q j*v (inc j) u)=0 := by
      have he := congrFun total (u,none)
      simpa only [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,f₁,e₁,Pi.zero_apply] using he
    obtain ⟨hs,hq⟩ := tagged_coefficients (A:=A) (by omega : B≠2) s q signed last
    funext t
    cases t with
    | inl i => exact (first i).2.2 (congrFun hs i)
    | inr i => exact (extra i).2.2 (congrFun hq i)

  · rintro (i|i) he
    · exact one_ne_zero (congrFun he (.inl (0 : Fin 3)))
    · exact one_ne_zero (congrFun he (.inl (1 : Fin 3)))
  · rintro (i|i) he
    · have h := congrFun he (some i)
      change (if i=i then (1 : ℂ) else 0) = 0 at h
      simp at h
    · have h := congrFun he (some (inc i))
      change (if inc i=inc i then (1 : ℂ) else 0) = 0 at h
      simp at h
  · rintro (i|i) (j|j) hne c he
    · have h₀ := congrFun he (.inl (0 : Fin 3))
      have h₁ := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c*1 at h₀
      change (i.val : ℂ) = c*(j.val : ℂ) at h₁
      rw [mul_one] at h₀
      rw [← h₀,one_mul] at h₁
      exact hne (congrArg Sum.inl (Fin.ext (by exact_mod_cast h₁)))
    · have h := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c*0 at h
      exact one_ne_zero (h.trans (mul_zero c))
    · have h₀ := congrFun he (.inl (0 : Fin 3))
      have h₁ := congrFun he (.inl (1 : Fin 3))
      change (0 : ℂ) = c*1 at h₀
      change (1 : ℂ) = c*(j.val : ℂ) at h₁
      rw [mul_one] at h₀
      rw [← h₀,zero_mul] at h₁
      exact one_ne_zero h₁
    · have h₁ := congrFun he (.inl (1 : Fin 3))
      have h₂ := congrFun he (.inl (2 : Fin 3))
      change (1 : ℂ) = c*1 at h₁
      change 2*(i.val : ℂ) = c*(2*(j.val : ℂ)) at h₂
      rw [mul_one] at h₁
      rw [← h₁,one_mul] at h₂
      have h : (i.val : ℂ) = (j.val : ℂ) := by linear_combination h₂/2
      exact hne (congrArg Sum.inr (Fin.ext (by exact_mod_cast h)))
  · let col : Fin B ⊕ Fin k → Fin B := Sum.elim id inc
    have old (t : Fin B ⊕ Fin k) (j : Fin B) :
        y (label t) (some j) = if j=col t then 1 else 0 := by cases t <;> rfl
    intro t s hne c he
    have eq := congrFun he (some (col t))
    change y (label t) (some (col t)) = c * y (label s) (some (col t)) at eq
    rw [old,old,if_pos rfl] at eq
    by_cases hc : col t = col s
    · rw [if_pos hc,mul_one] at eq
      have last := congrFun he none
      rcases t with i|i <;> rcases s with j|j
      · exact hne (congrArg Sum.inl hc)
      · change (1 : ℂ) = c*0 at last
        exact one_ne_zero (last.trans (mul_zero c))
      · change (0 : ℂ) = c*1 at last
        rw [← eq,mul_one] at last
        exact zero_ne_one last
      · exact hne (congrArg Sum.inr (Fin.ext (congrArg (fun u : Fin B => u.val) hc)))
    · rw [if_neg hc,mul_zero] at eq
      exact one_ne_zero eq

end LastSliceTwo

namespace LastSliceTwo

private lemma restrict_fixed_rows {A B P Q T : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype T]
    (x : P → A → ℂ) (y : P → B → ℂ) (e : Q ↪ P) (f : T ↪ Q)
    (direct : ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) : ∀ H : T → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e (f t)) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e (f t)) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  classical
  let C := (Set.range f)ᶜ
  let q : T ⊕ C ≃ Q := (Equiv.sumCongr f.toEquivRange (Equiv.refl C)).trans (Equiv.Set.sumCompl _)
  have ql (t : T) : q (.inl t)=f t := rfl
  intro H outer row col total
  let F (s : Q) : A × B → ℂ := (q.symm s).elim H (fun _ => 0)
  have fl (t : T) : F (q (.inl t))=H t := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inl]
  have fr (t : C) : F (q (.inr t))=0 := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inr]
  have outer' (t : Q) (s : P) : ∑ ij : A×B, (x s ij.1*y s ij.2)*F t ij=0 := by
    obtain ⟨t|t,rfl⟩ := q.surjective t
    · rw [fl]
      exact outer t s
    · simp [fr]
  have row' (t : Q) (i : A) : (∑ j, y (e t) j*F t (i,j))=0 := by
    obtain ⟨t|t,rfl⟩ := q.surjective t
    · rw [fl,ql]
      exact row t i
    · simp [fr]
  have col' (t : Q) (j : B) : (∑ i, x (e t) i*F t (i,j))=0 := by
    obtain ⟨t|t,rfl⟩ := q.surjective t
    · rw [fl,ql]
      exact col t j
    · simp [fr]
  have all_sum : ∑ t,F t=0 := by
    rw [←q.sum_comp F,Fintype.sum_sum_type]
    simpa only [fl,fr,Finset.sum_const_zero,add_zero] using total
  have zero := direct F outer' row' col' all_sum
  funext t ij
  exact congrFun ((fl t).symm.trans (congrFun zero (q (.inl t)))) ij

private lemma move_fixed_rows {A B P Q A' B' P' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype Q]
    (ea : A ≃ A') (eb : B ≃ B') (ep : P ≃ P') (first : Q ↪ P)
    (x : P → A → ℂ) (y : P → B → ℂ) (ind : ∀ H : Q → A × B → ℂ,
      (∀ t s, ∑ ij : A × B, (x s ij.1*y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, y (first t) j*H t (i,j)=0) →
      (∀ t j, ∑ i, x (first t) i*H t (i,j)=0) → (∑ t, H t)=0 → H=0) :
    let X (s : P') (i : A') := x (ep.symm s) (ea.symm i)
    let Y (s : P') (j : B') := y (ep.symm s) (eb.symm j)
    ∀ H : Q → A' × B' → ℂ,
      (∀ t s, ∑ ij : A' × B', (X s ij.1*Y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, Y (ep (first t)) j*H t (i,j)=0) →
      (∀ t j, ∑ i, X (ep (first t)) i*H t (i,j)=0) → (∑ t, H t)=0 → H=0 := by
  classical
  intro X Y H outer row col total
  let pull (t : Q) (ij : A × B) := H t (ea ij.1,eb ij.2)
  have out (t : Q) (s : P) : ∑ ij : A × B, (x s ij.1*y s ij.2)*pull t ij=0 := by
    have h := outer t (ep s)
    rw [← (ea.prodCongr eb).sum_comp] at h
    simpa only [pull,X,Y,Equiv.prodCongr_apply,Prod.map,Equiv.symm_apply_apply] using h
  have rows (t : Q) (i : A) : ∑ j, y (first t) j*pull t (i,j)=0 := by
    have h := row t (ea i)
    rw [← eb.sum_comp] at h
    simpa only [pull,Y,Equiv.symm_apply_apply] using h
  have cols (t : Q) (j : B) : ∑ i, x (first t) i*pull t (i,j)=0 := by
    have h := col t (eb j)
    rw [← ea.sum_comp] at h
    simpa only [pull,X,Equiv.symm_apply_apply] using h
  have trace : ∑ t, pull t=0 := by
    funext ij
    simpa only [Finset.sum_apply,pull,Pi.zero_apply] using congrFun total (ea ij.1,eb ij.2)
  have zero := ind pull out rows cols trace
  funext t ij
  simpa only [pull,Equiv.apply_symm_apply,Prod.mk.eta,Pi.zero_apply] using
    congrFun (congrFun zero t) (ea.symm ij.1,eb.symm ij.2)

private lemma transpose_fixed_rows {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype Q]
    (x : P → A → ℂ) (y : P → B → ℂ) (e : Q ↪ P)
    (direct : ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) : ∀ H : Q → B×A → ℂ,
      (∀ t s, (∑ ij : B×A, (y s ij.1*x s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, x (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, y (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  intro H outer row col total
  let F (t : Q) (ij : A×B) := H t ij.swap
  have prod (t : Q) (s : P) : (∑ ij : A×B, (x s ij.1*y s ij.2)*F t ij)=0 := by
    have eq := outer t s
    rw [← (Equiv.prodComm A B).sum_comp] at eq
    simpa only [F,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,mul_comm] using eq
  have sum : (∑ t,F t)=0 := by
    funext ij
    simpa only [F,Finset.sum_apply,Pi.zero_apply] using congrFun total ij.swap
  have zero := direct F prod (fun t i => col t i) (fun t j => row t j) sum
  funext t ij
  exact congrFun (congrFun zero t) ij.swap

private lemma finite_rows_in_order {a b m : ℕ} (ha : 3≤a) (hb : 4≤b)
    (hm : m ≤ b-1+min a (b-1)) :
    ∃ first : Fin m ↪ Fin ((a-1)*(b-1)),
    ∃ x : Fin ((a-1)*(b-1)) → Fin a → ℂ, ∃ y : Fin ((a-1)*(b-1)) → Fin b → ℂ,
    (∀ H : Fin m → Fin a × Fin b → ℂ,
      (∀ t s, (∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
      (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
    (∀ t, x (first t) ≠ 0) ∧ (∀ t, y (first t) ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ c : ℂ, x (first i) ≠ c • x (first j)) ∧
    (∀ i j, i ≠ j → ∀ c : ℂ, y (first i) ≠ c • y (first j)) := by
  classical
  obtain ⟨A,rfl⟩ : ∃ A, a=A+3 := ⟨a-3,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ B, b=B+1 := ⟨b-1,by omega⟩
  let P := Fin B × (Fin 2 ⊕ Fin A)
  let Q := Fin B ⊕ Fin (min (A+3) B)
  let w := (A+2)*B
  have size : Fintype.card P=w := by simp [P,w,Fintype.card_prod,Nat.mul_comm,Nat.add_comm]
  let ep : P ≃ Fin w := (Fintype.equivFin P).trans (finCongr size)
  let ea : (Fin 3 ⊕ Fin A) ≃ Fin (A+3) := finSumFinEquiv.trans (finCongr (Nat.add_comm 3 A))
  let eb : Option (Fin B) ≃ Fin (B+1) := (finSuccEquiv B).symm
  obtain ⟨mark,x,y,direct,nx,ny,dx,dy⟩ := exists_large_batch_separated A B (by omega)
  obtain ⟨clip⟩ : Nonempty (Fin m ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Q] using hm)
  let e : Fin m ↪ P := clip.trans mark
  let first : Fin m ↪ Fin w := e.trans ep.toEmbedding
  let X (s : Fin w) (i : Fin (A+3)) := x (ep.symm s) (ea.symm i)
  let Y (s : Fin w) (j : Fin (B+1)) := y (ep.symm s) (eb.symm j)
  have atX (t : Fin m) (i : Fin 3 ⊕ Fin A) : X (first t) (ea i) = x (mark (clip t)) i := by
    change x (ep.symm (ep (mark (clip t)))) (ea.symm (ea i)) = _
    simp
  have atY (t : Fin m) (j : Option (Fin B)) : Y (first t) (eb j) = y (mark (clip t)) j := by
    change y (ep.symm (ep (mark (clip t)))) (eb.symm (eb j)) = _
    simp
  have restricted := restrict_fixed_rows x y mark clip direct
  refine ⟨first,X,Y,move_fixed_rows ea eb ep e x y restricted,?_,?_,?_,?_⟩
  · intro t he
    apply nx (clip t)
    funext i
    simpa only [atX,Pi.zero_apply] using congrFun he (ea i)
  · intro t he
    apply ny (clip t)
    funext j
    simpa only [atY,Pi.zero_apply] using congrFun he (eb j)
  · intro i j hne c he
    apply dx (clip i) (clip j) (fun h => hne (clip.injective h)) c
    funext u
    simpa only [Pi.smul_apply,atX] using congrFun he (ea u)
  · intro i j hne c he
    apply dy (clip i) (clip j) (fun h => hne (clip.injective h)) c
    funext u
    simpa only [Pi.smul_apply,atY] using congrFun he (eb u)

lemma exists_finite_batch_separated {a b m : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : 4 ≤ max a b)
    (hm : m ≤ max a b - 1 + min (min a b) (max a b - 1)) :
    ∃ first : Fin m ↪ Fin ((a-1)*(b-1)),
    ∃ x : Fin ((a-1)*(b-1)) → Fin a → ℂ, ∃ y : Fin ((a-1)*(b-1)) → Fin b → ℂ,
    (∀ H : Fin m → Fin a × Fin b → ℂ,
      (∀ t s, (∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
      (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
    (∀ t, x (first t) ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ c : ℂ, x (first i) ≠ c • x (first j)) := by
  by_cases h : a≤b
  · rw [max_eq_right h] at hab
    rw [max_eq_right h,min_eq_left h] at hm
    obtain ⟨first,x,y,direct,nx,_,dx,_⟩ := finite_rows_in_order ha hab hm
    exact ⟨first,x,y,direct,nx,dx⟩
  · have h' : b≤a := by omega
    rw [max_eq_left h'] at hab
    rw [max_eq_left h',min_eq_right h'] at hm
    obtain ⟨first,x,y,direct,_,ny,_,dy⟩ := finite_rows_in_order hb hab hm
    rw [Nat.mul_comm (a-1) (b-1)]
    exact ⟨first,y,x,transpose_fixed_rows x y first direct,ny,dy⟩

end LastSliceTwo

namespace CriticalLastSlice.TwoPlanes.Cross

private lemma columnForm_point {a d : ℕ} (H : Fin a × Fin d → ℂ) (i : Fin a) (j : Fin d) :
    ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H (r,j))) (Pi.single i 1)=H (i,j) := by
  classical
  change (∑ k,(Pi.single i (1:ℂ) : Fin a→ℂ) k*H (k,j))=_
  simp [Pi.single_apply,ite_mul]

private lemma columnForm_sum {a d m : ℕ} (H : Fin m → Fin a × Fin d → ℂ)
    (zero : ∑ t,H t=0) (j : Fin d) : ∑ t,((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j)))=0 := by
  apply LinearMap.ext
  intro x
  have at_point (i : Fin a) : ∑ t,H t (i,j)=0 := by
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun zero (i,j)
  change (∑ t,((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j)))) x=0
  rw [LinearMap.sum_apply]
  change (∑ t, ∑ i, x i*H t (i,j))=0
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,at_point,mul_zero,Finset.sum_const_zero]

private lemma pair_coeff {V : Type*} [AddCommGroup V] [Module ℂ V] (L M : V)
    (lin : LinearIndependent ℂ ![L,M]) (c d : ℂ) (h : c • L+d • M=0) : c=0 ∧ d=0 := by
  have rel : ∑ i : Fin 2, (![c,d] : Fin 2→ℂ) i • (![L,M] : Fin 2→V) i=0 := by
    simpa [Fin.sum_univ_two] using h
  have good := Fintype.linearIndependent_iff.mp lin (![c,d] : Fin 2→ℂ) rel
  exact ⟨good 0,good 1⟩

theorem tagged_columns {a d m : ℕ} (L : Fin (d+2)→Module.Dual ℂ (Fin a→ℂ))
    (rows : Fin m→Fin a→ℂ) (label : Fin m↪Fin (d+2))
    (zeros : ∀ i t,L i (rows t)=0 ↔ i=label t)
    (pair : ∀ j : Fin (d+1),LinearIndependent ℂ ![L 0,L j.succ])
    (H : Fin m→Fin a × Fin (d+1)→ℂ) (coeff : Fin m→Fin (d+2)→ℂ)
    (form : ∀ t j, ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j)))=coeff t 0 • L 0 + coeff t j.succ • L j.succ)
    (mark : ∀ t j, ∑ i,rows t i*H t (i,j)=0) (total : ∑ t,H t=0) : H=0 := by
  classical
  have eq (t : Fin m) (j : Fin (d+1)) :
      coeff t 0*L 0 (rows t)+coeff t j.succ*L j.succ (rows t)=0 := by
    have h := congrArg (fun f : Module.Dual ℂ (Fin a→ℂ) => f (rows t)) (form t j).symm
    exact h.trans (mark t j)
  have centered (t : Fin m) : coeff t 0*L 0 (rows t)=0 := by
    by_cases hz : label t=0
    · rw [(zeros 0 t).mpr hz.symm,mul_zero]
    · obtain ⟨j,he⟩ := Fin.exists_succ_eq_of_ne_zero hz
      simpa only [(zeros j.succ t).mpr he,mul_zero,add_zero] using eq t j
  have support (t : Fin m) (s : Fin (d+2)) (ne : s≠label t) : coeff t s=0 := by
    have prod : coeff t s*L s (rows t)=0 := by
      cases s using Fin.cases with
      | zero => exact centered t
      | succ j => simpa only [centered t,zero_add] using eq t j
    exact (mul_eq_zero.mp prod).resolve_right (fun hs => ne ((zeros s t).mp hs))
  have sums (j : Fin (d+1)) : (∑ t,coeff t 0)=0 ∧ (∑ t,coeff t j.succ)=0 := by
    apply pair_coeff (L 0) (L j.succ) (pair j)
    have h := columnForm_sum H total j
    simp_rw [form] at h
    simpa only [Finset.sum_add_distrib,← Finset.sum_smul] using h
  have sumzero (s : Fin (d+2)) : (∑ t,coeff t s)=0 := by
    cases s using Fin.cases with
    | zero => exact (sums 0).1
    | succ j => exact (sums j).2
  have each (t : Fin m) (s : Fin (d+2)) : coeff t s=0 := by
    by_cases h : s=label t
    · subst s
      have h' := sumzero (label t)
      rw [Finset.sum_eq_single t] at h'
      · exact h'
      · intro v _ hv
        exact support v _ (fun eq' => hv (label.injective eq'.symm))
      · simp
    · exact support t s h
  funext t ij
  obtain ⟨i,j⟩ := ij
  have h : ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j)))=0 := by rw [form,each,each,zero_smul,zero_smul,add_zero]
  rw [← columnForm_point (H t) i j,h]
  rfl

end CriticalLastSlice.TwoPlanes.Cross

namespace CriticalLastSlice.TwoPlanes.Cross

private lemma point_eval {a d : ℕ} (v : Fin a→ℂ) (H : Fin a × Fin d→ℂ) (j : Fin d) :
    (∑ ij : Fin a × Fin d, (v ij.1*(Pi.single j 1 : Fin d→ℂ) ij.2)*H ij)=((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H (r,j))) v := by
  classical
  rw [Fintype.sum_prod_type]
  change (∑ i,∑ k,(v i*(Pi.single j (1:ℂ) : Fin d→ℂ) k)*H (i,k))=∑ i,v i*H (i,j)
  simp [Pi.single_apply,mul_ite,ite_mul]

private lemma difference_eval {a d : ℕ} (v : Fin a→ℂ) (H : Fin a × Fin d→ℂ) (i j : Fin d) :
    (∑ ij : Fin a × Fin d, (v ij.1*(Pi.single i 1-Pi.single j 1 : Fin d→ℂ) ij.2)*H ij) =
      ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H (r,i))) v - ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H (r,j))) v := by
  simp only [Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib,point_eval]

theorem from_scalar_tests {a d m : ℕ} (ha : 3≤a)
    (L : Fin (d+2)→Module.Dual ℂ (Fin a→ℂ))
    (rows : Fin m→Fin a→ℂ) (label : Fin m↪Fin (d+2))
    (zeros : ∀ i t,L i (rows t)=0 ↔ i=label t)
    (pair : ∀ j : Fin (d+1),LinearIndependent ℂ ![L 0,L j.succ])
    (columns : ∀ j : Fin (d+1), ∃ b : Fin (a-2)→Fin a→ℂ,
      ∀ f : Module.Dual ℂ (Fin a→ℂ), (∀ k,f (b k)=0) → ∃ u v : ℂ, f=u • L 0+v • L j.succ)
    (links : ∀ j : Fin d, ∃ x : Fin a→ℂ, L 0 x=1 ∧ L ((0:Fin (d+1)).succ) x=0 ∧
      L j.succ.succ x=0) :
    ∃ X : Fin ((a-1)*(d+1)-1)→Fin a→ℂ, ∃ Y : Fin ((a-1)*(d+1)-1)→Fin (d+1)→ℂ,
      ∀ H : Fin m→Fin a × Fin (d+1)→ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (d+1), (X s ij.1*Y s ij.2)*H t ij=0) →
        (∀ t j, ∑ i,rows t i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let S := (Fin (d+1) × Fin (a-2)) ⊕ Fin d
  have calcN : (d+1)*(a-2)+d+1=(a-1)*(d+1) := by
    rw [show a-1=(a-2)+1 by omega]
    ring
  let e : S ≃ Fin ((a-1)*(d+1)-1) := Fintype.equivOfCardEq (by
    simp only [S,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega)
  choose b hb using columns
  choose w hw using links
  let x : S→Fin a→ℂ := Sum.elim (fun jk => b jk.1 jk.2) w
  let y : S→Fin (d+1)→ℂ := Sum.elim (fun jk => Pi.single jk.1 1)
    (fun k => Pi.single k.succ 1-Pi.single 0 1)
  refine ⟨fun s => x (e.symm s),fun s => y (e.symm s),?_⟩
  intro H prod mark total
  have vanish (t : Fin m) (s : S) : ∑ ij : Fin a × Fin (d+1), (x s ij.1*y s ij.2)*H t ij=0 := by
    simpa only [Equiv.symm_apply_apply] using prod t (e s)
  have allk (t : Fin m) (j : Fin (d+1)) (k : Fin (a-2)) : ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j))) (b j k)=0 :=
    (point_eval (b j k) (H t) j).symm.trans (vanish t (.inl (j,k)))
  choose u v represent using fun t j => hb j (((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j)))) (allk t j)
  have same (t : Fin m) (j : Fin (d+1)) : u t j=u t 0 := by
    cases j using Fin.cases with
    | zero => rfl
    | succ k =>
      have a0 := (difference_eval (w k) (H t) k.succ 0).symm.trans (vanish t (.inr k))
      rw [represent,represent] at a0
      obtain ⟨h0,h1,h2⟩ := hw k
      simpa only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h0,h1,h2,mul_one,mul_zero,add_zero,sub_eq_zero]
        using a0
  let coeff (t : Fin m) : Fin (d+2)→ℂ := Fin.cases (u t 0) (v t)
  apply tagged_columns L rows label zeros pair H coeff _ mark total
  intro t j
  change ((dotProductBilin ℂ ℂ).flip (fun r : Fin a => H t (r,j)))=u t 0 • L 0 + v t j • L j.succ
  rw [← same t j]
  exact represent t j

end CriticalLastSlice.TwoPlanes.Cross

namespace CriticalLastSlice.TwoPlanes.Cross

theorem exists_cross {a d m : ℕ} (ha : 3≤a) (hm : m≤d+2)
    (rows : Fin m→Fin a→ℂ) (nonzero : ∀ t,rows t≠0)
    (distinct : ∀ s t : Fin m,s≠t → rows s ∉ Submodule.span ℂ {rows t}) :
    ∃ X : Fin ((a-1)*(d+1)-1)→Fin a→ℂ, ∃ Y : Fin ((a-1)*(d+1)-1)→Fin (d+1)→ℂ,
      ∀ H : Fin m→Fin a × Fin (d+1)→ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (d+1), (X s ij.1*Y s ij.2)*H t ij=0) →
        (∀ t j, ∑ i,rows t i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  classical
  obtain ⟨L,inc,gen⟩ := TwoNormalAvoiding.choose_forms (d:=d+1) ha hm rows nonzero distinct
  let label : Fin m ↪ Fin (d+2) := Fin.castLEEmb hm
  have zero (i : Fin (d+2)) (t : Fin m) : L i (rows t)=0 ↔ i=label t := by
    rw [inc]
    exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have pair (j : Fin (d+1)) : LinearIndependent ℂ ![L 0,L j.succ] := by
    let e : Fin 2 ↪ Fin (d+2) := {
      toFun := ![0,j.succ]
      inj' := by
        intro u v h
        fin_cases u <;> fin_cases v
        · rfl
        · have bad : (0:ℕ) = j.val+1 := congrArg Fin.val h
          omega
        · have bad : j.val+1 = (0:ℕ) := congrArg Fin.val h
          omega
        · rfl }
    have result := TwoNormalAvoiding.independent_of_injective_tuple L gen e (by simp)
    have eq : (fun i => L (e i))=![L 0,L j.succ] := by funext i; fin_cases i <;> rfl
    exact eq ▸ result
  apply from_scalar_tests ha L rows label zero pair
  · intro j
    obtain ⟨B,_,_,all⟩ := CriticalLastSlice.TwoPlanes.common_kernel_basis (L 0) (L j.succ) (pair j)
    exact ⟨B,fun f => (all f).mp⟩
  · intro j
    let e : Fin 3 ↪ Fin (d+2) := {
      toFun := ![0,(0:Fin (d+1)).succ,j.succ.succ]
      inj' := by
        intro u v h
        fin_cases u <;> fin_cases v
        · rfl
        · have bad : (0:ℕ) = (1:ℕ) := congrArg Fin.val h
          omega
        · have bad : (0:ℕ) = j.val+2 := congrArg Fin.val h
          omega
        · have bad : (1:ℕ) = (0:ℕ) := congrArg Fin.val h
          omega
        · rfl
        · have bad : (1:ℕ) = j.val+2 := congrArg Fin.val h
          omega
        · have bad : j.val+2 = (0:ℕ) := congrArg Fin.val h
          omega
        · have bad : j.val+2 = (1:ℕ) := congrArg Fin.val h
          omega
        · rfl }
    have result := TwoNormalAvoiding.independent_of_injective_tuple L gen e (by simp)
    have eq : (fun i => L (e i))=![L 0,L ((0:Fin (d+1)).succ),L j.succ.succ] := by
      funext i; fin_cases i <;> rfl
    exact CriticalLastSlice.TwoPlanes.dual_separate_three _ _ _ (eq ▸ result)

theorem exists_cross_width {a width m : ℕ} (ha : 3≤a) (positive : 0<width) (hm : m≤width+1)
    (rows : Fin m→Fin a→ℂ) (nonzero : ∀ t,rows t≠0)
    (distinct : ∀ s t : Fin m,s≠t → rows s ∉ Submodule.span ℂ {rows t}) :
    ∃ X : Fin ((a-1)*width-1)→Fin a→ℂ, ∃ Y : Fin ((a-1)*width-1)→Fin width→ℂ,
      ∀ H : Fin m→Fin a × Fin width→ℂ,
        (∀ t s, ∑ ij : Fin a × Fin width, (X s ij.1*Y s ij.2)*H t ij=0) →
        (∀ t j, ∑ i,rows t i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  exact exists_cross ha hm rows nonzero distinct

end CriticalLastSlice.TwoPlanes.Cross

namespace CriticalLastSlice.TwoPlanes.Cross

theorem split_marked {a b w m : ℕ} (ha : 3≤a) (hb : 0<b) (hw : 0<w) (hm : m≤w+1)
    (first : Fin m↪Fin ((a-1)*(b-1)))
    (x : Fin ((a-1)*(b-1))→Fin a→ℂ) (y : Fin ((a-1)*(b-1))→Fin b→ℂ)
    (old : ∀ H : Fin m→Fin a × Fin b→ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j,y (first t) j*H t (i,j)=0) →
      (∀ t j, ∑ i,x (first t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0)
    (nz : ∀ t,x (first t)≠0)
    (sep : ∀ s t : Fin m,s≠t → x (first s) ∉ Submodule.span ℂ {x (first t)}) :
    ∃ label : Fin m↪Fin ((a-1)*(b+w-1)-1),
    ∃ X : Fin ((a-1)*(b+w-1)-1)→Fin a→ℂ, ∃ Y : Fin ((a-1)*(b+w-1)-1)→Fin (b+w)→ℂ,
      ∀ H : Fin m→Fin a × Fin (b+w)→ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (b+w), (X s ij.1*Y s ij.2)*H t ij=0) →
        (∀ t i, ∑ j,Y (label t) j*H t (i,j)=0) →
        (∀ t j, ∑ i,X (label t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let r := (a-1)*(b-1)
  let c := (a-1)*w-1
  let n := (a-1)*(b+w-1)-1
  have pos : 1≤(a-1)*w := Nat.mul_pos (by omega) hw
  have dim : r+c=n := by
    have id : (a-1)*(b+w-1)=(a-1)*(b-1)+(a-1)*w := by
      rw [show b+w-1=(b-1)+w by omega,Nat.mul_add]
    dsimp [r,c,n]
    omega
  let S := Fin r ⊕ Fin c
  let J := Fin b ⊕ Fin w
  let e : J ≃ Fin (b+w) := finSumFinEquiv
  let f : S ≃ Fin n := finSumFinEquiv.trans (finCongr dim)
  let label : Fin m ↪ Fin n := {
    toFun := fun t => f (.inl (first t))
    inj' := fun _ _ he => first.injective (Sum.inl.inj (f.injective he)) }
  have first_back (t : Fin m) : f.symm (label t)=Sum.inl (first t) := f.symm_apply_apply _
  obtain ⟨xc,yc,cross⟩ := exists_cross_width ha hw hm (fun t => x (first t)) nz sep
  let XX : S → Fin a → ℂ := Sum.elim x xc
  let YY : S → J → ℂ := Sum.elim (fun s => Sum.elim (y s) (fun _ => 0))
                                     (fun s => Sum.elim (fun _ => 0) (yc s))
  refine ⟨label,fun s => XX (f.symm s),fun s j => YY (f.symm s) (e.symm j),?_⟩
  intro H prod rows cols sum
  let left (t : Fin m) (ij : Fin a × Fin b) := H t (ij.1,e (.inl ij.2))
  let right (t : Fin m) (ij : Fin a × Fin w) := H t (ij.1,e (.inr ij.2))
  have both (t : Fin m) (s : S) :
      ∑ i,∑ j : J,(XX s i*YY s j)*H t (i,e j)=0 := by
    have h := prod t (f s)
    rw [Fintype.sum_prod_type] at h
    simp only [Equiv.symm_apply_apply] at h
    calc
      _ = ∑ i,∑ j : Fin (b+w),(XX s i*YY s (e.symm j))*H t (i,j) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun j => (XX s i*YY s (e.symm j))*H t (i,j))
      _ = 0 := h
  have left_prod (t : Fin m) (s : Fin r) :
      ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*left t ij=0 := by
    simpa only [left,J,Fintype.sum_prod_type,Fintype.sum_sum_type,XX,YY,Sum.elim_inl,Sum.elim_inr,
      mul_zero,zero_mul,Finset.sum_const_zero,add_zero] using both t (.inl s)
  have right_prod (t : Fin m) (s : Fin c) :
      ∑ ij : Fin a × Fin w,(xc s ij.1*yc s ij.2)*right t ij=0 := by
    simpa only [right,J,Fintype.sum_prod_type,Fintype.sum_sum_type,XX,YY,Sum.elim_inl,Sum.elim_inr,
      mul_zero,zero_mul,Finset.sum_const_zero,zero_add] using both t (.inr s)
  have row (t : Fin m) (i : Fin a) : ∑ j, y (first t) j*left t (i,j)=0 := by
    have h := rows t i
    rw [← e.sum_comp] at h
    simpa only [left,J,first_back,Equiv.symm_apply_apply,Fintype.sum_sum_type,
      YY,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] using h
  have lcol (t : Fin m) (j : Fin b) : ∑ i, x (first t) i*left t (i,j)=0 := by
    simpa only [left,XX,first_back,Equiv.symm_apply_apply,Sum.elim_inl]
      using cols t (e (.inl j))
  have rcol (t : Fin m) (j : Fin w) : ∑ i, x (first t) i*right t (i,j)=0 := by
    simpa only [right,XX,first_back,Equiv.symm_apply_apply,Sum.elim_inl]
      using cols t (e (.inr j))
  have left_sum : ∑ t,left t=0 := by
    funext ij
    simpa only [Finset.sum_apply,left,Pi.zero_apply] using congrFun sum (ij.1,e (.inl ij.2))
  have right_sum : ∑ t,right t=0 := by
    funext ij
    simpa only [Finset.sum_apply,right,Pi.zero_apply] using congrFun sum (ij.1,e (.inr ij.2))
  have lz := old left left_prod row lcol left_sum
  have rz := cross right right_prod rcol right_sum
  funext t ij
  obtain ⟨i,j⟩ := ij
  obtain ⟨u|v,rfl⟩ := e.surjective j
  · exact congrFun (congrFun lz t) (i,u)
  · exact congrFun (congrFun rz t) (i,v)

end CriticalLastSlice.TwoPlanes.Cross

namespace CriticalLastSlice.TwoPlanes.Cross

theorem rectangular_widths {a b : ℕ} (ha : 3≤a) (gap : a+3≤b)
    (size : 4≤a ∨ 8≤b) (exception : b+2≠3*a) :
    let m := (a+b)/2
    ∃ u w : ℕ, u+w=b ∧ 3≤u ∧ 4≤ max a u ∧ 0<w ∧
      m≤ max a u-1+min (min a u) (max a u-1) ∧ m≤w+1 := by
  intro m
  let u := b+1-m
  let w := m-1
  have hm : m=(a+b)/2 := rfl
  have hu : u=b+1-m := rfl
  have hw : w=m-1 := rfl
  refine ⟨u,w,by omega,by omega,?_,by omega,?_,by omega⟩
  · rcases size with h|h
    · exact h.trans (le_max_left _ _)
    · by_cases h' : 4≤a
      · exact h'.trans (le_max_left _ _)
      · exact (show 4≤u by omega).trans (le_max_right _ _)
  · rcases lt_trichotomy a u with lt | eq | gt
    · rw [max_eq_right lt.le,min_eq_left lt.le,min_eq_left (by omega : a≤u-1)]
      omega
    · rw [← eq,max_self,min_self,min_eq_right (Nat.sub_le a 1)]
      omega
    · rw [max_eq_left gt.le,min_eq_right gt.le,min_eq_left (by omega : u≤a-1)]
      omega

end CriticalLastSlice.TwoPlanes.Cross

namespace CriticalLastSlice.TwoPlanes.Cross

theorem rectangular_batch {a b₁ w m : ℕ} (ha : 3≤a) (hb : 3≤b₁) (big : 4≤ max a b₁)
    (hw : 0<w) (core : m≤ max a b₁-1+min (min a b₁) (max a b₁-1)) (tail : m≤w+1) :
    ∃ label : Fin m↪Fin ((a-1)*(b₁+w-1)-1),
    ∃ X : Fin ((a-1)*(b₁+w-1)-1)→Fin a→ℂ, ∃ Y : Fin ((a-1)*(b₁+w-1)-1)→Fin (b₁+w)→ℂ,
      ∀ H : Fin m→Fin a × Fin (b₁+w)→ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (b₁+w), (X s ij.1*Y s ij.2)*H t ij=0) →
        (∀ t i, ∑ j,Y (label t) j*H t (i,j)=0) →
        (∀ t j, ∑ i,X (label t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨first,x,y,old,nz,separate⟩ := LastSliceTwo.exists_finite_batch_separated ha hb big core
  apply split_marked ha (by omega) hw tail first x y old nz
  intro s t ne membership
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp membership
  exact separate s t ne c hc.symm

theorem half_batch {a b : ℕ} (ha : 3≤a) (gap : a+3≤b) (size : 4≤a ∨ 8≤b)
    (exception : b+2≠3*a) :
    let m := (a+b)/2
    ∃ label : Fin m↪Fin ((a-1)*(b-1)-1),
    ∃ X : Fin ((a-1)*(b-1)-1)→Fin a→ℂ, ∃ Y : Fin ((a-1)*(b-1)-1)→Fin b→ℂ,
      ∀ H : Fin m→Fin a × Fin b→ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b, (X s ij.1*Y s ij.2)*H t ij=0) →
        (∀ t i, ∑ j,Y (label t) j*H t (i,j)=0) →
        (∀ t j, ∑ i,X (label t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨u,w,dim,hu,big,hw,core,tail⟩ := rectangular_widths ha gap size exception
  subst b
  exact rectangular_batch ha hu big hw core tail

end CriticalLastSlice.TwoPlanes.Cross

namespace CriticalLastSlice.CyclicFlow

theorem harmonic_shift {G K : Type*} [AddGroup G] [Finite G] [Field K] [CharZero K]
    (h : G) (f : G → K) (harmonic : ∀ i, f (i+h)+f (i-h)=2*f i) (i : G) :
    f (i+h) = f i := by
  let u (m : ℕ) := f (i+m • h)
  have recurrence (m : ℕ) : u (m+2)+u m=2*u (m+1) := by
    have next : i+(m+1) • h+h=i+(m+2) • h := by rw [succ_nsmul h (m+1),add_assoc]
    have prev : i+(m+1) • h-h=i+m • h := by rw [succ_nsmul,← add_assoc,add_sub_cancel_right]
    have eq := harmonic (i+(m+1) • h)
    rwa [next,prev] at eq
  have affine (m : ℕ) : u m = u 0 + (m:K)*(u 1-u 0) := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m hm hs =>
      have eq := recurrence m
      rw [hm,hs] at eq
      push_cast at eq ⊢
      linear_combination eq
  have period : u (addOrderOf h) = u 0 := by simp [u]
  have slope := affine (addOrderOf h)
  rw [period] at slope
  have zero : (addOrderOf h : K)*(u 1-u 0)=0 := by linear_combination -slope
  have positive : (addOrderOf h : K) ≠ 0 := Nat.cast_ne_zero.mpr (addOrderOf_pos h).ne'
  have same := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left positive)
  simpa [u] using same

theorem constant_of_shift_one {k : ℕ} [NeZero k] {S : Type*} (f : ZMod k → S)
    (step : ∀ i, f (i+1)=f i) (i : ZMod k) : f i=f 0 := by
  have all (m : ℕ) : f (m : ZMod k)=f 0 := by
    induction m with
    | zero => simp
    | succ m prev => rw [Nat.cast_succ,step,prev]
  simpa only [ZMod.natCast_zmod_val] using all i.val

theorem inverse_two_add_self {k : ℕ} (odd : Odd k) : (2 : ZMod k)⁻¹+(2 : ZMod k)⁻¹=1 := by
  rw [← two_mul]
  exact ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr odd)

theorem constant_of_half_shift {k : ℕ} [NeZero k] {S : Type*} (h : ZMod k) (half : h+h=1)
    (f : ZMod k → S) (step : ∀ i, f (i+h)=f i) (i : ZMod k) : f i=f 0 := by
  apply constant_of_shift_one f _ i
  intro j
  calc
    f (j+1) = f ((j+h)+h) := by rw [add_assoc,half]
    _ = f (j+h) := step _
    _ = f j := step _

end CriticalLastSlice.CyclicFlow

namespace CriticalLastSlice.CyclicFlow

theorem middle_harmonic {k : ℕ} {K : Type*} [CommRing K] (h : ZMod k) (half : h+h=1)
    (A B C : ZMod k → K) (left : ∀ i, A i+B i+C i=0)
    (right : ∀ i, A i+B (i-1)+C (i-2)=0) (color : ∀ i, A i+B (i-h)+C (i-1)=0)
    (j : ZMod k) : B (j+h)+B (j-h)=2*B j := by
  have prev : j+1-2=j-1 := by ring
  have mid : j+1-h=j+h := by rw [← half]; abel
  have nextRight := right (j+1)
  have nextColor := color (j+1)
  rw [add_sub_cancel_right,prev] at nextRight
  rw [add_sub_cancel_right,mid] at nextColor
  linear_combination nextColor - nextRight + color j - left j

theorem weights_constant {k : ℕ} [NeZero k] {K : Type*} [Field K] [CharZero K]
    (h : ZMod k) (half : h+h=1) (A B C : ZMod k → K)
    (left : ∀ i, A i+B i+C i=0) (right : ∀ i, A i+B (i-1)+C (i-2)=0)
    (color : ∀ i, A i+B (i-h)+C (i-1)=0) :
    (∀ i, A i=A 0 ∧ B i=B 0 ∧ C i=C 0) ∧ A 0+B 0+C 0=0 := by
  have harmonic := middle_harmonic h half A B C left right color
  have bconst := constant_of_half_shift h half B (harmonic_shift h B harmonic)
  have cstep (j : ZMod k) : C (j+1)=C j := by
    have e₁ := left (j+1)
    have e₂ := color (j+1)
    rw [bconst (j+1)] at e₁
    rw [bconst (j+1-h),add_sub_cancel_right] at e₂
    linear_combination e₁ - e₂
  have cconst := constant_of_shift_one C cstep
  refine ⟨fun i => ⟨?_,bconst i,cconst i⟩,left 0⟩
  have e := left i
  rw [bconst i,cconst i] at e
  linear_combination e - left 0

theorem profiles_iff_constants {k : ℕ} [NeZero k] {K : Type*} [Field K] [CharZero K]
    (h : ZMod k) (half : h+h=1) (A B C : ZMod k → K) :
    ((∀ i, A i+B i+C i=0) ∧ (∀ i, A i+B (i-1)+C (i-2)=0) ∧
      (∀ i, A i+B (i-h)+C (i-1)=0)) ↔
    (∀ i, A i=A 0 ∧ B i=B 0 ∧ C i=C 0) ∧ A 0+B 0+C 0=0 := by
  constructor
  · rintro ⟨left,right,color⟩
    exact weights_constant h half A B C left right color
  · rintro ⟨constant,zero⟩
    have all (i j l : ZMod k) : A i+B j+C l=0 := by
      rw [(constant i).1,(constant j).2.1,(constant l).2.2]
      exact zero
    exact ⟨fun i => all i i i, fun i => all i (i-1) (i-2), fun i => all i (i-h) (i-1)⟩

end CriticalLastSlice.CyclicFlow

namespace CriticalLastSlice.CyclicFlow

theorem color_eq_iff {k : ℕ} (h : ZMod k) (half : h+h=1) (i d j : ZMod k) :
    i+(i+d)=j+j ↔ i=j-h*d := by
  have inv : 2*h=1 := (two_mul h).trans half
  constructor
  · intro he
    linear_combination h*he + (j-i)*inv
  · rintro rfl
    linear_combination -d*inv

theorem right_vertex_sum {k : ℕ} [NeZero k] {S : Type*} [AddCommMonoid S]
    (A B C : ZMod k → S) (j : ZMod k) :
    (∑ i : ZMod k, ((if i=j then A i else 0) + (if i+1=j then B i else 0) +
      (if i+2=j then C i else 0))) = A j+B (j-1)+C (j-2) := by
  have one (i : ZMod k) : i+1=j ↔ i=j-1 := eq_sub_iff_add_eq.symm
  have two (i : ZMod k) : i+2=j ↔ i=j-2 := eq_sub_iff_add_eq.symm
  simp [one,two,Finset.sum_add_distrib]

theorem color_sum {k : ℕ} [NeZero k] {S : Type*} [AddCommMonoid S]
    (h : ZMod k) (half : h+h=1) (A B C : ZMod k → S) (j : ZMod k) :
    (∑ i : ZMod k, ((if i+i=j+j then A i else 0) + (if i+(i+1)=j+j then B i else 0) +
      (if i+(i+2)=j+j then C i else 0))) = A j+B (j-h)+C (j-1) := by
  have zero (i : ZMod k) : i+i=j+j ↔ i=j := by simpa using color_eq_iff h half i 0 j
  have one (i : ZMod k) : i+(i+1)=j+j ↔ i=j-h := by simpa using color_eq_iff h half i 1 j
  have two (i : ZMod k) : i+(i+2)=j+j ↔ i=j-1 := by simpa only [mul_two,half] using color_eq_iff h half i 2 j
  simp only [zero,one,two,Finset.sum_add_distrib]
  simp

theorem color_sum_at {k : ℕ} [NeZero k] {S : Type*} [AddCommMonoid S]
    (h : ZMod k) (half : h+h=1) (A B C : ZMod k → S) (s : ZMod k) :
    (∑ i : ZMod k, ((if i+i=s then A i else 0) + (if i+(i+1)=s then B i else 0) +
      (if i+(i+2)=s then C i else 0))) = A (h*s)+B (h*s-h)+C (h*s-1) := by
  have double : h*s+h*s=s := by rw [← add_mul,half,one_mul]
  simpa only [double] using color_sum h half A B C (h*s)

theorem fiber_sums_iff_constants {k : ℕ} [NeZero k] {K : Type*} [Field K] [CharZero K]
    (h : ZMod k) (half : h+h=1) (A B C : ZMod k → K) :
    ((∀ i, A i+B i+C i=0) ∧
      (∀ j, (∑ i : ZMod k, ((if i=j then A i else 0) + (if i+1=j then B i else 0) +
        (if i+2=j then C i else 0)))=0) ∧
      (∀ s, (∑ i : ZMod k, ((if i+i=s then A i else 0) + (if i+(i+1)=s then B i else 0) +
        (if i+(i+2)=s then C i else 0)))=0)) ↔
    (∀ i, A i=A 0 ∧ B i=B 0 ∧ C i=C 0) ∧ A 0+B 0+C 0=0 := by
  constructor
  · rintro ⟨left,right,color⟩
    exact weights_constant h half A B C left
      (fun j => (right_vertex_sum A B C j).symm.trans (right j))
      (fun j => (color_sum h half A B C j).symm.trans (color (j+j)))
  · intro constants
    obtain ⟨left,right,color⟩ := (profiles_iff_constants h half A B C).mpr constants
    exact ⟨left,fun j => (right_vertex_sum A B C j).trans (right j),
      fun s => (color_sum_at h half A B C s).trans (color (h*s))⟩

end CriticalLastSlice.CyclicFlow

namespace CriticalLastSlice.TwoPlanes

theorem character_add {k : ℕ} [NeZero k] (t s u : ZMod k) :
    ZMod.stdAddChar (t*(s+u)) = ZMod.stdAddChar (t*s)*ZMod.stdAddChar (t*u) := by
  rw [mul_add, AddChar.map_add_eq_mul]

theorem character_ne_zero {k : ℕ} [NeZero k] (t s : ZMod k) : ZMod.stdAddChar (t*s) ≠ 0 :=
  (AddChar.val_isUnit _ _).ne_zero

theorem character_inv {k : ℕ} [NeZero k] (t s : ZMod k) :
    (ZMod.stdAddChar (t*s))⁻¹ = ZMod.stdAddChar (t*(-s)) := by
  rw [mul_neg, AddChar.map_neg_eq_inv]

theorem character_separates {k : ℕ} [NeZero k] (v : ZMod k → ℂ)
    (h : ∀ s, ∑ t, ZMod.stdAddChar (t*s)*v t = 0) : v = 0 := by
  apply ZMod.dft.injective
  rw [map_zero]
  funext s
  rw [ZMod.dft_apply]
  simpa only [mul_neg,smul_eq_mul,Pi.zero_apply] using h (-s)

theorem character_inv_separates {k : ℕ} [NeZero k] (v : ZMod k → ℂ)
    (h : ∀ s, ∑ t, (ZMod.stdAddChar (t*s))⁻¹*v t = 0) : v = 0 := by
  apply character_separates v
  intro s
  simpa only [character_inv,neg_neg] using h (-s)

theorem character_color_sums_iff {k : ℕ} [NeZero k] {E : Type*} [Fintype E]
    (c : E → ZMod k) (w : E → ℂ) :
    (∀ t : ZMod k, ∑ e, ZMod.stdAddChar (t*c e)*w e = 0) ↔
      ∀ s : ZMod k, (∑ e, if c e = s then w e else 0) = 0 := by
  classical
  let v (s : ZMod k) := ∑ e, if c e = s then w e else 0
  have grouped (t : ZMod k) : (∑ s, ZMod.stdAddChar (s*t)*v s) =
      ∑ e, ZMod.stdAddChar (t*c e)*w e := by
    simp only [v,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_ite,mul_comm (c e) t]
  constructor
  · intro h
    have zero := character_separates v (fun t => (grouped t).trans (h t))
    exact fun s => congrFun zero s
  · intro h t
    rw [← grouped]
    exact Finset.sum_eq_zero fun s _ => by rw [show v s = 0 from h s,mul_zero]

theorem character_planes_direct {k : ℕ} [NeZero k] {E : Type*} (color : E → ZMod k)
    (S : Submodule ℂ (E → ℂ))
    (fiber : ∀ (s : ZMod k) (f : E → ℂ), f ∈ S → (∀ e, color e = s → f e = 0) → f = 0)
    (F : ZMod k → E → ℂ) (member : ∀ t, F t ∈ S)
    (hsum : ∀ e, ∑ t, (ZMod.stdAddChar (t*color e))⁻¹*F t e = 0) : F = 0 := by
  classical
  let G (s : ZMod k) : E → ℂ := ∑ t, (ZMod.stdAddChar (t*s))⁻¹ • F t
  have hmem (s : ZMod k) : G s ∈ S := S.sum_mem fun t _ => S.smul_mem _ (member t)
  have evalG (s : ZMod k) (e : E) : G s e = ∑ t, (ZMod.stdAddChar (t*s))⁻¹*F t e := by
    simp [G,Finset.sum_apply]
  have zero (s : ZMod k) : G s = 0 := by
    apply fiber s _ (hmem s)
    intro e h
    rw [evalG,← h]
    exact hsum e
  funext t e
  have he := character_inv_separates (fun u => F u e) (fun s => (evalG s e).symm.trans (congrFun (zero s) e))
  exact congrFun he t

theorem character_tagged_normals_zero {k : ℕ} [NeZero k] {E : Type*} (color : E → ZMod k)
    (S : Submodule ℂ (E → ℂ))
    (fiber : ∀ (s : ZMod k) (f : E → ℂ), f ∈ S → (∀ e, color e = s → f e = 0) → f = 0)
    (F : ZMod k → E → ℂ) (member : ∀ t, (fun e => ZMod.stdAddChar (t*color e)*F t e) ∈ S)
    (hsum : ∀ e, ∑ t, F t e = 0) : F = 0 := by
  let G (t : ZMod k) (e : E) := ZMod.stdAddChar (t*color e)*F t e
  have relation (e : E) : ∑ t, (ZMod.stdAddChar (t*color e))⁻¹*G t e = 0 := by
    simpa only [G,← mul_assoc,inv_mul_cancel₀ (character_ne_zero _ _),one_mul] using hsum e
  have hG := character_planes_direct color S fiber G member relation
  funext t e
  have z : ZMod.stdAddChar (t*color e)*F t e = 0 := congrFun (congrFun hG t) e
  exact (mul_eq_zero.mp z).resolve_left (character_ne_zero _ _)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem character_twisted_balances {k : ℕ} [NeZero k] {E I J : Type*}
    [Fintype E] [DecidableEq I] [DecidableEq J] (left : E → I) (right : E → J)
    (a : I → ZMod k) (b : J → ZMod k) (tag : ZMod k) (F : E → ℂ)
    (rows : ∀ i : I, (∑ e, if left e = i then ZMod.stdAddChar (tag*b (right e))*F e else 0) = 0)
    (cols : ∀ j : J, (∑ e, if right e = j then ZMod.stdAddChar (tag*a (left e))*F e else 0) = 0)
    (marks : ∀ t : ZMod k, ∑ e, (ZMod.stdAddChar (t*a (left e))*
      ZMod.stdAddChar (t*b (right e)))*F e = 0) :
    let c := fun e => a (left e)+b (right e)
    let G := fun e => ZMod.stdAddChar (tag*c e)*F e
    (∀ i, (∑ e, if left e = i then G e else 0) = 0) ∧
    (∀ j, (∑ e, if right e = j then G e else 0) = 0) ∧
    (∀ s, (∑ e, if c e = s then G e else 0) = 0) := by
  dsimp only
  let c (e : E) := a (left e)+b (right e)
  have colors := (character_color_sums_iff c F).mp (fun t => by simpa only [c,character_add] using marks t)
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := congrArg (fun z : ℂ => ZMod.stdAddChar (tag*a i)*z) (rows i)
    simp only [Finset.mul_sum,mul_zero] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : left e = i <;> simp [he,character_add,mul_assoc]
  · intro j
    have h := congrArg (fun z : ℂ => ZMod.stdAddChar (tag*b j)*z) (cols j)
    simp only [Finset.mul_sum,mul_zero] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : right e = j <;> simp [he,character_add,mul_assoc,mul_left_comm]
  · intro s
    have h := congrArg (fun z : ℂ => ZMod.stdAddChar (tag*s)*z) (colors s)
    simp only [Finset.mul_sum,mul_zero] at h
    change (∑ e, if c e = s then ZMod.stdAddChar (tag*c e)*F e else 0) = 0
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = s <;> simp [he]

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem bipartite_character_batch {k : ℕ} [NeZero k] {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (edge : A × B → Prop) (a : A → ZMod k) (b : B → ZMod k)
    (fiber : ∀ (s : ZMod k) (w : A × B → ℂ), (∀ ij, ¬edge ij → w ij = 0) →
      (∀ i, ∑ j, w (i,j) = 0) → (∀ j, ∑ i, w (i,j) = 0) →
      (∀ c : ZMod k, (∑ ij : A × B, if a ij.1+b ij.2 = c then w ij else 0) = 0) →
      (∀ ij, a ij.1+b ij.2 = s → w ij = 0) → w = 0) :
    let X : ({ij : A × B // ¬edge ij} ⊕ ZMod k) → A → ℂ :=
      Sum.elim (fun p i => if i=p.val.1 then 1 else 0) (fun t i => ZMod.stdAddChar (t*a i))
    let Y : ({ij : A × B // ¬edge ij} ⊕ ZMod k) → B → ℂ :=
      Sum.elim (fun p j => if j=p.val.2 then 1 else 0) (fun t j => ZMod.stdAddChar (t*b j))
    ∀ F : ZMod k → A × B → ℂ, (∀ t s, ∑ ij : A × B, (X s ij.1*Y s ij.2)*F t ij = 0) →
      (∀ t i, ∑ j, Y (.inr t) j*F t (i,j) = 0) → (∀ t j, ∑ i, X (.inr t) i*F t (i,j) = 0) →
      (∀ ij, ∑ t, F t ij = 0) → F = 0 := by
  classical
  intro X Y F products rows cols relation
  let color (p : A × B) := a p.1+b p.2
  let support (s : ZMod k) := (Finset.univ : Finset (A × B)).filter (fun e => color e=s)
  let S : Submodule ℂ (A × B → ℂ) := {
    carrier := {w | (∀ ij, ¬edge ij → w ij = 0) ∧
      (∀ i, ∑ j, w (i,j) = 0) ∧ (∀ j, ∑ i, w (i,j) = 0) ∧
      (∀ s, ∑ ij ∈ support s, w ij = 0)}
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg
      exact ⟨fun e he => by simp only [Pi.add_apply,hf.1 e he,hg.1 e he,add_zero],
        fun i => by simp only [Pi.add_apply,Finset.sum_add_distrib,hf.2.1 i,hg.2.1 i,add_zero],
        fun j => by simp only [Pi.add_apply,Finset.sum_add_distrib,hf.2.2.1 j,hg.2.2.1 j,add_zero],
        fun s => by simp only [Pi.add_apply,Finset.sum_add_distrib,hf.2.2.2 s,hg.2.2.2 s,add_zero]⟩
    smul_mem' := by
      intro t f hf
      exact ⟨fun e he => by simp only [Pi.smul_apply,smul_eq_mul,hf.1 e he,mul_zero],
        fun i => by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hf.2.1 i,mul_zero],
        fun j => by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hf.2.2.1 j,mul_zero],
        fun s => by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hf.2.2.2 s,mul_zero]⟩ }
  have zeros (t : ZMod k) (e : A × B) (he : ¬edge e) : F t e = 0 := by
    obtain ⟨i,j⟩ := e
    have h := products t (Sum.inl ⟨(i,j),he⟩)
    simpa [X,Y,Fintype.sum_prod_type,ite_mul,mul_ite,Finset.sum_ite_irrel] using h
  apply character_tagged_normals_zero color S _ F _ relation
  · intro s w hw seen
    exact fiber s w hw.1 hw.2.1 hw.2.2.1 (fun c => by
      simpa only [support,Finset.sum_filter,color] using hw.2.2.2 c) seen
  · intro t
    have weightedRow (i : A) : (∑ e : A × B, if e.1 = i then ZMod.stdAddChar (t*b e.2)*F t e else 0) = 0 := by
      simpa [Fintype.sum_prod_type,Finset.sum_ite_irrel,Y] using rows t i
    have weightedCol (j : B) : (∑ e : A × B, if e.2 = j then ZMod.stdAddChar (t*a e.1)*F t e else 0) = 0 := by
      simpa [Fintype.sum_prod_type,X] using cols t j
    have bal := character_twisted_balances Prod.fst Prod.snd a b t (F t) weightedRow weightedCol
      (fun v => products t (.inr v))
    refine ⟨fun e h => by simp only [zeros t e h,mul_zero],?_,?_,?_⟩
    · intro i
      simpa [Fintype.sum_prod_type,Finset.sum_ite_irrel,color] using bal.1 i
    · intro j
      simpa [Fintype.sum_prod_type,color] using bal.2.1 j
    · intro s
      simpa only [support,Finset.sum_filter,color] using bal.2.2 s

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem square_nonedge_card (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Fintype.card {ij : ZMod k × ZMod k // ¬ (ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2)} =
      k*(k-3) := by
  classical
  let ban : Finset (ZMod k) := {0,1,2}
  have distinct (u v : ℕ) (hu : u<k) (hv : v<k) (hne : u ≠ v) :
      (u : ZMod k) ≠ (v : ZMod k) := by
    intro h
    exact hne ((ZMod.val_natCast_of_lt hu).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt hv)))
  have h01 : (0 : ZMod k) ≠ 1 := by simpa only [Nat.cast_zero,Nat.cast_one] using distinct 0 1 (by omega) (by omega) (by decide)
  have h02 : (0 : ZMod k) ≠ 2 := by simpa only [Nat.cast_zero,Nat.cast_ofNat] using distinct 0 2 (by omega) (by omega) (by decide)
  have h12 : (1 : ZMod k) ≠ 2 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using distinct 1 2 (by omega) (by omega) (by decide)
  have size : ban.card = 3 := by simp [ban,h01,h02,h12]
  let rem := {j : ZMod k // j ∈ banᶜ}
  have convert (i j : ZMod k) :
      (j-i ∈ banᶜ) ↔ ¬(j=i ∨ j=i+1 ∨ j=i+2) := by
    have shift (c : ZMod k) : j-i=c ↔ j=i+c := by rw [sub_eq_iff_eq_add,add_comm c i]
    simp only [ban,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,shift,add_zero]
  let e : {ij : ZMod k × ZMod k // ¬(ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2)} ≃ ZMod k × rem :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2-p.val.1,(convert _ _).mpr p.property⟩⟩
      invFun := fun z => ⟨(z.1,z.1+z.2.val),(convert _ _).mp (by simp)⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,h⟩
        apply Subtype.ext
        exact Prod.ext rfl (by dsimp; abel)
      right_inv := by
        rintro ⟨i,j⟩
        exact Prod.ext rfl (Subtype.ext (by dsimp; abel)) }
  have rest : Fintype.card rem=k-3 := by
    change Fintype.card (↥(banᶜ) : Type) = _
    rw [Fintype.card_coe,Finset.card_compl,size,ZMod.card]
  rw [Fintype.card_congr e,Fintype.card_prod,ZMod.card,rest]

theorem square_point_card (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    Fintype.card ({ij : ZMod k × ZMod k // ¬(ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2)} ⊕ ZMod k) =
      k*k-2*k := by
  rw [Fintype.card_sum,square_nonedge_card k hk,ZMod.card]
  have eq := congrArg (fun t => k*t) (Nat.sub_add_cancel hk)
  rw [Nat.mul_add] at eq
  omega

theorem square_card_of_level {k r : ℕ} (hk : 3 ≤ k) (level : r+1=(k-1)*(k-1)) :
    r=k*k-2*k := by
  have h : k-1+1=k := Nat.sub_add_cancel (by omega)
  have z : k*k = (k-1)*(k-1)+2*(k-1)+1 := by
    conv_lhs => rw [← h]
    ring
  omega

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem batch_of_character_fibers {k : ℕ} [NeZero k] {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (edge : A × B → Prop) (a : A → ZMod k) (b : B → ZMod k)
    (fiber : ∀ (s : ZMod k) (w : A × B → ℂ), (∀ ij, ¬edge ij → w ij = 0) →
      (∀ i, ∑ j, w (i,j)=0) → (∀ j, ∑ i, w (i,j)=0) →
      (∀ c : ZMod k, (∑ ij : A × B, if a ij.1+b ij.2=c then w ij else 0)=0) →
      (∀ ij, a ij.1+b ij.2=s → w ij=0) → w=0) :
    let P := {ij : A × B // ¬edge ij} ⊕ ZMod k
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : ZMod k → A × B → ℂ,
      (∀ t s, ∑ ij : A × B, (x s ij.1*y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, y (.inr t) j*H t (i,j)=0) →
      (∀ t j, ∑ i, x (.inr t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 := by
  intro P
  let X : P → A → ℂ :=
    Sum.elim (fun p i => if i=p.val.1 then 1 else 0) (fun t i => ZMod.stdAddChar (t*a i))
  let Y : P → B → ℂ :=
    Sum.elim (fun p j => if j=p.val.2 then 1 else 0) (fun t j => ZMod.stdAddChar (t*b j))
  refine ⟨X,Y,?_⟩
  intro H products rows cols total
  exact bipartite_character_batch edge a b fiber H products rows cols
    (fun ij => by simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun total ij)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

private theorem three_values {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℂ)
    (a b c : I) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (off : ∀ i, i≠a → i≠b → i≠c → f i=0) :
    ∑ i, f i = f a+f b+f c := by
  have unpack (i : I) : f i =
      (if i=a then f a else 0)+(if i=b then f b else 0)+(if i=c then f c else 0) := by
    by_cases ia : i=a
    · subst i
      simp [ab,ac]
    by_cases ib : i=b
    · subst i
      simp [ia,bc]
    by_cases ic : i=c
    · subst i
      simp [ia,ib]
    · simp [ia,ib,ic,off i ia ib ic]
  calc
    _ = ∑ i, ((if i=a then f a else 0)+(if i=b then f b else 0)+(if i=c then f c else 0)) :=
      Finset.sum_congr rfl fun i _ => unpack i
    _ = _ := by simp [Finset.sum_add_distrib]

theorem square_color_detects {k : ℕ} [NeZero k] (hk : 3 ≤ k) (odd : Odd k)
    (s : ZMod k) (w : ZMod k × ZMod k → ℂ)
    (off : ∀ ij, ¬(ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2) → w ij=0)
    (left : ∀ i, ∑ j,w (i,j)=0) (right : ∀ j, ∑ i,w (i,j)=0)
    (color : ∀ z : ZMod k, (∑ ij : ZMod k × ZMod k, if ij.1+ij.2=z then w ij else 0)=0)
    (van : ∀ ij, ij.1+ij.2=s → w ij=0) : w=0 := by
  classical
  let h : ZMod k := (2 : ZMod k)⁻¹
  have half : h+h=1 := CyclicFlow.inverse_two_add_self odd
  let A (i : ZMod k) := w (i,i)
  let B (i : ZMod k) := w (i,i+1)
  let C (i : ZMod k) := w (i,i+2)
  have small (d : ℕ) (pos : 0<d) (lt : d<k) : (d : ZMod k)≠0 := by
    intro zero
    exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff d k).mp zero))
  have nz1 : (1 : ZMod k)≠0 := by simpa using small 1 (by decide) (by omega)
  have nz2 : (2 : ZMod k)≠0 := by simpa using small 2 (by decide) (by omega)
  have e01 (i : ZMod k) : i≠i+1 := by intro eq; apply nz1; linear_combination -eq
  have e02 (i : ZMod k) : i≠i+2 := by intro eq; apply nz2; linear_combination -eq
  have e12 (i : ZMod k) : i+1≠i+2 := by intro eq; apply nz1; linear_combination -eq
  have split (i j : ZMod k) : w (i,j) =
      (if i=j then A i else 0)+(if i+1=j then B i else 0)+(if i+2=j then C i else 0) := by
    by_cases v : i=j
    · subst j
      simp [A,(e01 i).symm,(e02 i).symm]
    by_cases u : i+1=j
    · subst j
      rw [if_neg (e01 i),if_pos rfl,if_neg (e12 i).symm,zero_add,add_zero]
    by_cases q : i+2=j
    · subst j
      simp [C,e02,e12]
    · simp [v,u,q,off (i,j) (by simp [Ne.symm v,Ne.symm u,Ne.symm q])]
  have left' (i : ZMod k) : A i+B i+C i=0 := by
    have eq := three_values (fun j => w (i,j)) i (i+1) (i+2) (e01 i) (e02 i) (e12 i)
      (fun j h0 h1 h2 => off (i,j) (by simp [h0,h1,h2]))
    exact eq.symm.trans (left i)
  have right' (j : ZMod k) : (∑ i : ZMod k, ((if i=j then A i else 0)+
      (if i+1=j then B i else 0)+(if i+2=j then C i else 0)))=0 := by
    exact (Finset.sum_congr rfl fun i _ => (split i j).symm).trans (right j)
  have color' (z : ZMod k) : (∑ i : ZMod k, ((if i+i=z then A i else 0)+
      (if i+(i+1)=z then B i else 0)+(if i+(i+2)=z then C i else 0)))=0 := by
    have each (i : ZMod k) : (∑ j : ZMod k, if i+j=z then w (i,j) else 0) =
        (if i+i=z then A i else 0)+(if i+(i+1)=z then B i else 0)+(if i+(i+2)=z then C i else 0) := by
      apply three_values (fun j => if i+j=z then w (i,j) else 0)
        i (i+1) (i+2) (e01 i) (e02 i) (e12 i)
      intro j h0 h1 h2
      simp [off (i,j) (by simp [h0,h1,h2])]
    have hz := color z
    rw [Fintype.sum_prod_type] at hz
    simpa only [each] using hz
  have constants := (CyclicFlow.fiber_sums_iff_constants h half A B C).mp ⟨left',right',color'⟩
  have reach (d : ZMod k) : ∃ i : ZMod k, i+(i+d)=s := by
    refine ⟨h*(s-d),?_⟩
    linear_combination (s-d)*half
  obtain ⟨i,hi⟩ := reach 0
  obtain ⟨j,hj⟩ := reach 1
  obtain ⟨l,hl⟩ := reach 2
  have a0 : A 0=0 := (constants.1 i).1.symm.trans (van (i,i) (by simpa using hi))
  have b0 : B 0=0 := (constants.1 j).2.1.symm.trans (van (j,j+1) hj)
  have c0 : C 0=0 := (constants.1 l).2.2.symm.trans (van (l,l+2) hl)
  funext ij
  rw [split ij.1 ij.2,(constants.1 ij.1).1,(constants.1 ij.1).2.1,(constants.1 ij.1).2.2,a0,b0,c0]
  simp

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

open Arxiv.«0805.3777»

theorem odd_square_batch (k : ℕ) [NeZero k] (hk : 3 ≤ k) (odd : Odd k) :
    let P := {ij : ZMod k × ZMod k // ¬(ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2)} ⊕ ZMod k
    ∃ x : P → ZMod k → ℂ, ∃ y : P → ZMod k → ℂ, ∀ H : ZMod k → ZMod k × ZMod k → ℂ,
      (∀ t s, ∑ ij : ZMod k × ZMod k, (x s ij.1*y s ij.2)*H t ij=0) →
      (∀ t i, ∑ j, y (.inr t) j*H t (i,j)=0) →
      (∀ t j, ∑ i, x (.inr t) i*H t (i,j)=0) → (∑ t,H t)=0 → H=0 :=
  batch_of_character_fibers (fun ij : ZMod k × ZMod k => ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2)
    id id (square_color_detects hk odd)

end CriticalLastSlice.TwoPlanes

namespace CriticalSquareFlows

theorem four : (∃ a b : ℕ, a+b+1=4 ∧ ∃ left : Fin 4→Fin a, ∃ right : Fin 4→Fin b,
    ∀ f : Fin 4→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin 4, (j.val=i.val+1 ∨ (i.val+1=4 ∧ j.val=0)) →
        f i=0 → f j=0 → f=0) := by
  let r : Fin 4 → Fin 2 := ![0,1,0,1]
  refine ⟨1,2,by decide,fun _ => 0,r,?_⟩
  intro f _ sums i j adj fi fj
  have even := sums 0
  have odd := sums 1
  norm_num [r,Fin.sum_univ_succ] at even odd
  change f 0+f 2=0 at even
  change f 1+f 3=0 at odd
  have f2 : f 2= -f 0 := by linear_combination even
  have f3 : f 3= -f 1 := by linear_combination odd
  suffices f 0=0 ∧ f 1=0 by
    funext t
    fin_cases t <;> simp_all
  fin_cases i <;> fin_cases j <;> norm_num at adj <;> simp_all

theorem six : (∃ a b : ℕ, a+b+1=6 ∧ ∃ left : Fin 6→Fin a, ∃ right : Fin 6→Fin b,
    ∀ f : Fin 6→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin 6, (j.val=i.val+1 ∨ (i.val+1=6 ∧ j.val=0)) →
        f i=0 → f j=0 → f=0) := by
  let p : Fin 6→Fin 2 := ![0,0,0,1,1,1]
  let q : Fin 6→Fin 3 := ![0,1,2,0,1,2]
  refine ⟨2,3,by decide,p,q,?_⟩
  intro f sums₁ sums₂ i j adj fi fj
  have head := sums₁ 0
  have p₀ := sums₂ 0
  have p₁ := sums₂ 1
  have p₂ := sums₂ 2
  norm_num [p,q,Fin.sum_univ_succ] at head p₀ p₁ p₂
  simp only [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,add_zero,zero_add] at p₀ p₁ p₂
  change f 0+(f 1+f 2)=0 at head
  change f 0+f 3=0 at p₀
  change f 1+f 4=0 at p₁
  change f 2+f 5=0 at p₂
  have third : f 2= -(f 0)-f 1 := by linear_combination head
  have n₀ : f 3= -f 0 := by linear_combination p₀
  have n₁ : f 4= -f 1 := by linear_combination p₁
  have n₂ : f 5= -f 2 := by linear_combination p₂
  suffices f 0=0 ∧ f 1=0 by
    funext t
    fin_cases t <;> simp_all
  fin_cases i <;> fin_cases j <;> norm_num at adj <;> simp_all

theorem all_even_of_step (step : ∀ n,2≤n→(∃ a b : ℕ, a+b+1=n ∧ ∃ left : Fin n→Fin a, ∃ right : Fin n→Fin b,
    ∀ f : Fin n→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin n, (j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) →
        f i=0 → f j=0 → f=0)→(∃ a b : ℕ, a+b+1=(n+4) ∧ ∃ left : Fin (n+4)→Fin a, ∃ right : Fin (n+4)→Fin b,
    ∀ f : Fin (n+4)→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin (n+4), (j.val=i.val+1 ∨ (i.val+1=(n+4) ∧ j.val=0)) →
        f i=0 → f j=0 → f=0))
    (n : ℕ) (large : 4≤n) (even : Even n) : (∃ a b : ℕ, a+b+1=n ∧ ∃ left : Fin n→Fin a, ∃ right : Fin n→Fin b,
    ∀ f : Fin n→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin n, (j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) →
        f i=0 → f j=0 → f=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<8
    · obtain rfl | rfl : n=4 ∨ n=6 := by obtain ⟨k,hk⟩ := even; omega
      · exact four
      · exact six
    obtain ⟨j,rfl⟩ : ∃ j,n=j+4 := ⟨n-4,by omega⟩
    have par : Even j := by
      obtain ⟨k,hk⟩ := even
      exact ⟨k-2,by omega⟩
    exact step j (by omega) (ih j (by omega) (by omega) par)

end CriticalSquareFlows

namespace CriticalSquareFlows

private theorem split_vertex_sum {S T E V W : Type*} [Fintype S] [Fintype T] [Fintype E]
    [DecidableEq V] [DecidableEq W] (edges : S ⊕ T ≃ E) (vertices : V ≃ W)
    (p : S→V) (q : T→V) (F : E→ℂ)
    (vsum : ∀ w : W,(∑ j : E,if vertices ((edges.symm j).elim p q)=w then F j else 0)=0)
    (v : V) :
    (∑ s : S,if p s=v then F (edges (.inl s)) else 0) +
      (∑ z : T,if q z=v then F (edges (.inr z)) else 0)=0 := by
  have h := vsum (vertices v)
  rw [← edges.sum_comp (fun j : E => if vertices ((edges.symm j).elim p q)=vertices v then F j else 0)] at h
  simp only [Fintype.sum_sum_type,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] at h
  have test (z : V) (x : ℂ) :
      (if z=v then x else 0)=(if vertices z=vertices v then x else 0) := by
    by_cases hz : z=v
    · subst z; simp
    · simp [hz,vertices.injective.ne hz]
  calc
    _ = (∑ s : S,if vertices (p s)=vertices v then F (edges (.inl s)) else 0) +
      (∑ z : T,if vertices (q z)=vertices v then F (edges (.inr z)) else 0) := by
        exact congrArg₂ (·+·) (Finset.sum_congr rfl (fun s _ => test (p s) _))
          (Finset.sum_congr rfl (fun z _ => test (q z) _))
    _ = 0 := h

private theorem sum_six (f : Fin 6→ℂ) :
    (∑ i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp [Fin.sum_univ_succ]

theorem subdivide {n : ℕ} (two : 2≤n) : (∃ a b : ℕ, a+b+1=n ∧ ∃ left : Fin n→Fin a, ∃ right : Fin n→Fin b,
    ∀ f : Fin n→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin n, (j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) →
        f i=0 → f j=0 → f=0) → (∃ a b : ℕ, a+b+1=(n+4) ∧ ∃ left : Fin (n+4)→Fin a, ∃ right : Fin (n+4)→Fin b,
    ∀ f : Fin (n+4)→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin (n+4), (j.val=i.val+1 ∨ (i.val+1=(n+4) ∧ j.val=0)) →
        f i=0 → f j=0 → f=0) := by
  classical
  rintro ⟨a,b,size,left,right,detect⟩
  let k := n-2
  let old : Fin 2 ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (by dsimp [k];omega))
  let added : Fin 6 ⊕ Fin k ≃ Fin (n+4) := finSumFinEquiv.trans (finCongr (by dsimp [k];omega))
  let i₀ := old (.inl 0)
  let i₁ := old (.inl 1)
  let oldtail (z : Fin k) := old (.inr z)
  let lhead : Fin 6 → Fin a ⊕ Fin 2 :=
    ![.inl (left i₀),.inl (left i₁),.inr 0,.inr 1,.inr 0,.inr 1]
  let rhead : Fin 6 → Fin b ⊕ Fin 2 :=
    ![.inr 0,.inr 1,.inr 0,.inr 1,.inl (right i₀),.inl (right i₁)]
  let ltail (z : Fin k) : Fin a ⊕ Fin 2 := .inl (left (oldtail z))
  let rtail (z : Fin k) : Fin b ⊕ Fin 2 := .inl (right (oldtail z))
  let left' (e : Fin (n+4)) := finSumFinEquiv ((added.symm e).elim lhead ltail)
  let right' (e : Fin (n+4)) := finSumFinEquiv ((added.symm e).elim rhead rtail)
  refine ⟨a+2,b+2,by omega,left',right',?_⟩
  intro F leftZero rightZero
  let x (j : Fin 6) := F (added (.inl j))
  let y (j : Fin k) := F (added (.inr j))
  have leftSum (v : Fin a ⊕ Fin 2) :
      (∑ j : Fin 6,if lhead j=v then x j else 0)+(∑ j : Fin k,if ltail j=v then y j else 0)=0 :=
    split_vertex_sum added finSumFinEquiv lhead ltail F leftZero v
  have rightSum (v : Fin b ⊕ Fin 2) :
      (∑ j : Fin 6,if rhead j=v then x j else 0)+(∑ j : Fin k,if rtail j=v then y j else 0)=0 :=
    split_vertex_sum added finSumFinEquiv rhead rtail F rightZero v
  have rr₀ : x 0+x 2=0 := by simpa [sum_six,rhead,rtail] using rightSum (.inr 0)
  have rr₁ : x 1+x 3=0 := by simpa [sum_six,rhead,rtail] using rightSum (.inr 1)
  have ll₀ : x 2+x 4=0 := by simpa [sum_six,lhead,ltail] using leftSum (.inr 0)
  have ll₁ : x 3+x 5=0 := by simpa [sum_six,lhead,ltail] using leftSum (.inr 1)
  have tie₀ : x 0=x 4 := by linear_combination rr₀-ll₀
  have tie₁ : x 1=x 5 := by linear_combination rr₁-ll₁
  let shift (j : Fin n) : Fin (n+4) := ⟨4+j.val,by have := j.isLt; omega⟩
  let f (j : Fin n) := F (shift j)
  have first₀ : f i₀=x 4 := congrArg F (Fin.ext rfl)
  have first₁ : f i₁=x 5 := congrArg F (Fin.ext rfl)
  have tail (z : Fin k) : f (oldtail z)=y z := congrArg F (Fin.ext (by change 4+(2+z.val)=6+z.val; omega))
  have originalL (v : Fin a) : (∑ j,if left j=v then f j else 0)=0 := by
    rw [← old.sum_comp (fun j : Fin n => if left j=v then f j else 0),Fintype.sum_sum_type,Fin.sum_univ_two]
    change (if left i₀=v then f i₀ else 0)+(if left i₁=v then f i₁ else 0) +
      (∑ z : Fin k, if left (oldtail z)=v then f (oldtail z) else 0)=0
    simpa [sum_six,lhead,ltail,tie₀,tie₁,first₀,first₁,tail] using leftSum (.inl v)
  have originalR (v : Fin b) : (∑ j,if right j=v then f j else 0)=0 := by
    rw [← old.sum_comp (fun j : Fin n => if right j=v then f j else 0),Fintype.sum_sum_type,Fin.sum_univ_two]
    change (if right i₀=v then f i₀ else 0)+(if right i₁=v then f i₁ else 0) +
      (∑ z : Fin k, if right (oldtail z)=v then f (oldtail z) else 0)=0
    simpa [sum_six,rhead,rtail,first₀,first₁,tail] using rightSum (.inl v)
  let project (j : Fin (n+4)) : Fin n :=
    ⟨if j.val<4 then j.val%2 else j.val-4,by split <;> have := j.isLt <;> omega⟩
  have early (s : Fin 4) :
      F (added (.inl ⟨s.val,by have := s.isLt; omega⟩))=0 ↔
        f (old (.inl ⟨s.val%2,Nat.mod_lt _ (by decide)⟩))=0 := by
    fin_cases s
    · change x 0=0 ↔ f i₀=0
      rw [first₀,tie₀]
    · change x 1=0 ↔ f i₁=0
      rw [first₁,tie₁]
    · change x 2=0 ↔ f i₀=0
      rw [first₀,eq_neg_of_add_eq_zero_left ll₀,neg_eq_zero]
    · change x 3=0 ↔ f i₁=0
      rw [first₁,eq_neg_of_add_eq_zero_left ll₁,neg_eq_zero]
  have zeroes (j : Fin (n+4)) : F j=0 ↔ f (project j)=0 := by
    by_cases sm : j.val<4
    · let s : Fin 4 := ⟨j.val,sm⟩
      have aeq : added (.inl (⟨s.val,by have := s.isLt; omega⟩ : Fin 6))=j := Fin.ext rfl
      have peq : old (.inl (⟨s.val%2,Nat.mod_lt _ (by decide)⟩ : Fin 2))=project j := by
        apply Fin.ext
        change j.val%2=(if j.val<4 then j.val%2 else j.val-4)
        rw [if_pos sm]
      simpa only [aeq,peq] using early s
    · have eq : shift (project j)=j := by
        apply Fin.ext
        change 4+(if j.val<4 then j.val%2 else j.val-4)=j.val
        rw [if_neg sm]
        omega
      change F j=0 ↔ F (shift (project j))=0
      rw [eq]
  intro i j adj zi zj
  have adjacent :
      ((project j).val=(project i).val+1 ∨ ((project i).val+1=n ∧ (project j).val=0)) ∨
      ((project i).val=(project j).val+1 ∨ ((project j).val+1=n ∧ (project i).val=0)) := by
    dsimp only [project]
    split_ifs <;> omega
  have orig : f=0 := by
    rcases adjacent with hn|hn
    · exact detect f originalL originalR _ _ hn ((zeroes i).mp zi) ((zeroes j).mp zj)
    · exact detect f originalL originalR _ _ hn ((zeroes j).mp zj) ((zeroes i).mp zi)
  funext e
  exact (zeroes e).mpr (congrFun orig (project e))

end CriticalSquareFlows

namespace CriticalSquareFlows

private lemma cyclic_detector {k a b : ℕ} [NeZero k] (hk : 4 ≤ k)
    (left : Fin k → Fin a) (right : Fin k → Fin b) (d : (∀ f : Fin k→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin k, (j.val=i.val+1 ∨ (i.val+1=k ∧ j.val=0)) →
        f i=0 → f j=0 → f=0)) :
    ∃ L : ZMod k → Fin a, ∃ R : ZMod k → Fin b, ∀ f : ZMod k → ℂ,
      (∀ i, (∑ j, if L j=i then f j else 0)=0) →
      (∀ i, (∑ j, if R j=i then f j else 0)=0) →
      ∀ j, f j=0 → f (j+1)=0 → f=0 := by
  classical
  let z : Fin k ≃ ZMod k := {
    toFun := fun j => (j.val : ZMod k)
    invFun := fun j => ⟨j.val,j.val_lt⟩
    left_inv := by intro j; apply Fin.ext; simp [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
    right_inv := fun j => ZMod.natCast_zmod_val j }
  refine ⟨fun j => left (z.symm j),fun j => right (z.symm j),?_⟩
  intro f lzero rzero j h₀ h₁
  let F (i : Fin k) := f (z i)
  have balance {n : ℕ} (m : Fin k → Fin n)
      (zero : ∀ i, (∑ j, if m (z.symm j)=i then f j else 0)=0) (i : Fin n) :
      (∑ s : Fin k, if m s=i then F s else 0)=0 := by
    have h := zero i
    rw [←z.sum_comp] at h
    simpa only [F,Equiv.symm_apply_apply] using h
  have adj : (z.symm (j+1)).val=(z.symm j).val+1 ∨ ((z.symm j).val+1=k ∧ (z.symm (j+1)).val=0) := by
    change (j+1).val=j.val+1 ∨ (j.val+1=k ∧ (j+1).val=0)
    rw [ZMod.val_add,ZMod.val_one'' (by omega : k≠1)]
    by_cases lt : j.val+1<k
    · exact Or.inl (Nat.mod_eq_of_lt lt)
    · have eq : j.val+1=k := by have := j.val_lt; omega
      exact Or.inr ⟨eq,by rw [eq,Nat.mod_self]⟩
  have all := d F (balance left lzero) (balance right rzero) (z.symm j) (z.symm (j+1)) adj
    (by simpa only [F,Equiv.apply_symm_apply] using h₀) (by simpa only [F,Equiv.apply_symm_apply] using h₁)
  funext v
  simpa only [F,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun all (z.symm v)

private lemma profile_vanish {k a b : ℕ} [NeZero k]
    (L : ZMod k → Fin a) (R : ZMod k → Fin b)
    (detect : ∀ f : ZMod k → ℂ, (∀ i, (∑ j, if L j=i then f j else 0)=0) →
      (∀ i, (∑ j, if R j=i then f j else 0)=0) → ∀ j, f j=0 → f (j+1)=0 → f=0)
    (A B C : ZMod k → ℂ) (col : ∀ j, A j+B j+C j=0)
    (color : ∀ j, A j+B (j-1)+C (j-2)=0)
    (left : ∀ i, (∑ j, if L (j-1)=i then A j else 0)=0) (middle : (∑ j,B j)=0)
    (right : ∀ i, (∑ j, if R j=i then C j else 0)=0)
    (s : ZMod k) (atA : A s=0) (atC : C (s-2)=0) : A=0 ∧ B=0 ∧ C=0 := by
  classical
  have bottom : (∑ j,C j)=0 := by
    have all : (∑ i : Fin b, ∑ j, if R j=i then C j else 0)=0 := by simp only [right,Finset.sum_const_zero]
    rw [Finset.sum_comm] at all
    simpa using all
  let D (j : ZMod k) := B j+C j+C (j-1)
  have step (j : ZMod k) : D (j+1)=D j := by
    have one := col (j+1)
    have two := color (j+1)
    rw [add_sub_cancel_right,show j+1-2=j-1 by ring] at two
    dsimp only [D]
    rw [add_sub_cancel_right]
    linear_combination one-two
  have constant (j : ZMod k) : D j=D 0 := by
    have fromNat (n : ℕ) : D (n : ZMod k)=D 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,step,ih]
    simpa only [ZMod.natCast_zmod_val] using fromNat j.val
  have shifted : (∑ j : ZMod k, C (j-1))=∑ j,C j := by
    exact Equiv.sum_comp (Equiv.subRight (1 : ZMod k)) C
  have sumD : (∑ j,D j)=0 := by
    simp only [D,Finset.sum_add_distrib,shifted,middle,bottom,add_zero]
  have van : D 0=0 := by
    have prod : (k:ℂ)*D 0=0 := by
      simpa only [constant,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] using sumD
    exact (mul_eq_zero.mp prod).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne k))
  have equal (j : ZMod k) : A j=C (j-1) := by
    have z := (constant j).trans van
    dsimp only [D] at z
    linear_combination col j-z
  have Lzero (i : Fin a) : (∑ j, if L j=i then C j else 0)=0 := by
    have h := left i
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod k))] at h
    change (∑ j : ZMod k, if L (j+1-1)=i then A (j+1) else 0)=0 at h
    simpa only [equal,add_sub_cancel_right] using h
  have last := detect C Lzero right (s-2) atC (by
    rw [show s-2+1=s-1 by ring,←equal,atA])
  have first : A=0 := by funext j; rw [equal,last]; rfl
  refine ⟨first,?_,last⟩
  funext j
  have h := col j
  simpa only [first,last,Pi.zero_apply,zero_add,add_zero] using h

end CriticalSquareFlows

namespace CriticalSquareFlows

lemma physical_graph {k : ℕ} [NeZero k] (hk : 4 ≤ k) (flow : (∃ a b : ℕ, a+b+1=k ∧ ∃ left : Fin k→Fin a, ∃ right : Fin k→Fin b,
    ∀ f : Fin k→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin k, (j.val=i.val+1 ∨ (i.val+1=k ∧ j.val=0)) →
        f i=0 → f j=0 → f=0)) :
    ∃ a b : ℕ, a+b+1=k ∧
    ∃ edge : ((Fin a ⊕ (Unit ⊕ Fin b)) × ZMod k) → Bool,
    ∃ label : (Fin a ⊕ (Unit ⊕ Fin b)) → ZMod k,
      Fintype.card {ij // edge ij=true}=3*k ∧
      ∀ (s : ZMod k) (w : (Fin a ⊕ (Unit ⊕ Fin b)) × ZMod k → ℂ),
        (∀ ij, ¬edge ij=true → w ij=0) →
        (∀ i, (∑ j, w (i,j))=0) → (∀ j, (∑ i, w (i,j))=0) →
        (∀ c : ZMod k, (∑ ij, if label ij.1+ij.2=c then w ij else 0)=0) →
        (∀ ij, label ij.1+ij.2=s → w ij=0) → w=0 := by
  classical
  obtain ⟨a,b,vertices,left,right,d⟩ := flow
  obtain ⟨L,R,detect⟩ := cyclic_detector hk left right d
  let I := Fin a ⊕ (Unit ⊕ Fin b)
  let lo (j : ZMod k) : I := .inl (L (j-1))
  let mid : I := .inr (.inl ())
  let hi (j : ZMod k) : I := .inr (.inr (R j))
  let edge (ij : I × ZMod k) := decide (ij.1=lo ij.2 ∨ ij.1=mid ∨ ij.1=hi ij.2)
  let label : I → ZMod k := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  refine ⟨a,b,vertices,edge,label,?_,?_⟩
  · let row (t : Fin 3) (j : ZMod k) := ![lo j,mid,hi j] t
    let kind : I → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
    have tag (t : Fin 3) (j : ZMod k) : kind (row t j)=t := by fin_cases t <;> rfl
    let put (u : Fin 3 × ZMod k) : {ij // edge ij=true} :=
      ⟨(row u.1 u.2,u.2),by rcases u with ⟨t,j⟩; fin_cases t <;> simp [edge,row,Matrix.cons_val_two]⟩
    have recover (u : Fin 3 × ZMod k) : (kind (put u).val.1,(put u).val.2)=u := by
      obtain ⟨t,j⟩ := u
      change (kind (row t j),j)=(t,j)
      rw [tag]
    have inj : Function.Injective put := fun u v eq =>
      (recover u).symm.trans ((congrArg (fun (z : {ij // edge ij=true}) => (kind z.val.1,z.val.2)) eq).trans (recover v))
    have onto : Function.Surjective put := by
      rintro ⟨⟨i,j⟩,he⟩
      have alt : i=lo j ∨ i=mid ∨ i=hi j := of_decide_eq_true he
      rcases alt with rfl|rfl|rfl
      · exact ⟨(0,j),rfl⟩
      · exact ⟨(1,j),rfl⟩
      · exact ⟨(2,j),rfl⟩
    rw [← Fintype.card_congr (Equiv.ofBijective put ⟨inj,onto⟩),Fintype.card_prod,Fintype.card_fin,ZMod.card]
  · intro s w off rows cols colors black
    let A (j : ZMod k) := w (lo j,j)
    let B (j : ZMod k) := w (mid,j)
    let C (j : ZMod k) := w (hi j,j)
    have lo_mid (j : ZMod k) : lo j≠mid := Sum.inl_ne_inr
    have lo_hi (j : ZMod k) : lo j≠hi j := Sum.inl_ne_inr
    have mid_hi (j : ZMod k) : mid≠hi j := fun z => Sum.inl_ne_inr (Sum.inr.inj z)
    have expand (i : I) (j : ZMod k) : w (i,j)=(if i=lo j then A j else 0)+
        (if i=mid then B j else 0)+(if i=hi j then C j else 0) := by
      by_cases a₀ : i=lo j
      · subst i; rw [if_pos rfl,if_neg (lo_mid j),if_neg (lo_hi j),add_zero,add_zero]
      by_cases b₀ : i=mid
      · subst i; rw [if_neg a₀,if_pos rfl,if_neg (mid_hi j),zero_add,add_zero]
      by_cases c₀ : i=hi j
      · subst i; rw [if_neg a₀,if_neg b₀,if_pos rfl,zero_add,zero_add]
      have outside : ¬edge (i,j)=true := by simp [edge,a₀,b₀,c₀]
      rw [off _ outside,if_neg a₀,if_neg b₀,if_neg c₀,add_zero,add_zero]
    have moment (j : ZMod k) (f : I → ℂ) :
        (∑ i : I, f i*w (i,j))=f (lo j)*A j+f mid*B j+f (hi j)*C j := by
      simp only [expand,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
      rw [Fintype.sum_ite_eq' (lo j) (fun i => f i*A j),Fintype.sum_ite_eq' mid (fun i => f i*B j),
        Fintype.sum_ite_eq' (hi j) (fun i => f i*C j)]
    have col (j : ZMod k) : A j+B j+C j=0 := by
      have h := moment j (fun _ => 1)
      simp only [one_mul] at h
      exact h.symm.trans (cols j)
    have sel (c j : ZMod k) : (∑ i, if label i+j=c then w (i,j) else 0) =
        (if (0 : ZMod k)+j=c then A j else 0)+(if 1+j=c then B j else 0)+(if 2+j=c then C j else 0) := by
      let gate (t : ZMod k) : ℂ := if t+j=c then 1 else 0
      have action (t : ZMod k) (v : ℂ) : gate t*v=(if t+j=c then v else 0) := by
        by_cases h : t+j=c <;> simp [gate,h]
      calc
        _ = ∑ i, gate (label i)*w (i,j) := Finset.sum_congr rfl fun i _ => (action (label i) _).symm
        _ = _ := by
          rw [moment j (fun i => gate (label i))]
          change gate 0*A j+gate 1*B j+gate 2*C j=_
          rw [action,action,action]
    have select (a c : ZMod k) (f : ZMod k → ℂ) :
        (∑ j, if a+j=c then f j else 0)=f (c-a) := by
      have iff (j : ZMod k) : a+j=c ↔ j=c-a := by rw [eq_sub_iff_add_eq,add_comm j a]
      simp [iff]
    have color (c : ZMod k) : A c+B (c-1)+C (c-2)=0 := by
      have h := colors c
      rw [Fintype.sum_prod_type,Finset.sum_comm] at h
      have bycol : (∑ j, ∑ i : I, if label i+j=c then w (i,j) else 0) =
          ∑ j, ((if (0:ZMod k)+j=c then A j else 0)+(if 1+j=c then B j else 0)+(if 2+j=c then C j else 0)) :=
        Finset.sum_congr rfl fun j _ => sel c j
      have z := bycol.symm.trans h
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,select,select,select,sub_zero] at z
      exact z
    have lzero (v : Fin a) : (∑ j, if L (j-1)=v then A j else 0)=0 := by
      have atL (j : ZMod k) : w ((.inl v : I),j)=(if L (j-1)=v then A j else 0) := by
        have eq : (.inl v : I)=lo j ↔ L (j-1)=v :=
          ⟨fun z => (Sum.inl.inj z).symm,fun z => congrArg Sum.inl z.symm⟩
        have ne₁ : (.inl v : I)≠mid := Sum.inl_ne_inr
        have ne₂ : (.inl v : I)≠hi j := Sum.inl_ne_inr
        rw [expand,if_neg ne₁,if_neg ne₂,add_zero,add_zero]
        by_cases h : L (j-1)=v
        · rw [if_pos (eq.mpr h),if_pos h]
        · rw [if_neg (fun z => h (eq.mp z)),if_neg h]
      exact (Finset.sum_congr rfl (fun j _ => atL j)).symm.trans (rows (.inl v))
    have mzero : (∑ j,B j)=0 := rows mid
    have rzero (v : Fin b) : (∑ j, if R j=v then C j else 0)=0 := by
      have atR (j : ZMod k) : w ((.inr (.inr v) : I),j)=(if R j=v then C j else 0) := by
        have eq : (.inr (.inr v) : I)=hi j ↔ R j=v :=
          ⟨fun z => (Sum.inr.inj (Sum.inr.inj z)).symm,fun z => congrArg Sum.inr (congrArg Sum.inr z.symm)⟩
        have ne₀ : (.inr (.inr v) : I)≠lo j := Sum.inr_ne_inl
        have ne₁ : (.inr (.inr v) : I)≠mid := fun z => Sum.inr_ne_inl (Sum.inr.inj z)
        rw [expand,if_neg ne₀,if_neg ne₁,zero_add,zero_add]
        by_cases h : R j=v
        · rw [if_pos (eq.mpr h),if_pos h]
        · rw [if_neg (fun z => h (eq.mp z)),if_neg h]
      exact (Finset.sum_congr rfl (fun j _ => atR j)).symm.trans (rows (.inr (.inr v)))
    have atA : A s=0 := black (lo s,s) (by change 0+s=s; rw [zero_add])
    have atC : C (s-2)=0 := black (hi (s-2),s-2) (by change 2+(s-2)=s; ring)
    obtain ⟨Az,Bz,Cz⟩ := profile_vanish L R detect A B C col color lzero mzero rzero s atA atC
    funext ⟨i,j⟩
    rw [expand,Az,Bz,Cz]
    simp

end CriticalSquareFlows

namespace CriticalSquareFlows

private lemma transport_marked {A B P Q A' B' P' Q' : Type*}
    [Fintype A] [Fintype B] [Fintype Q] [Fintype A'] [Fintype B'] [Fintype Q']
    (ea : A ≃ A') (eb : B ≃ B') (ep : P ≃ P') (em : Q' ≃ Q) (first : Q ↪ P)
    (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A × B → ℂ,
      (∀ t s, (∑ ij : A × B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) :
    ∃ label : Q' ↪ P', ∃ X : P' → A' → ℂ, ∃ Y : P' → B' → ℂ, ∀ H : Q' → A' × B' → ℂ,
      (∀ t s, (∑ ij : A' × B', (X s ij.1*Y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, Y (label t) j*H t (i,j))=0) → (∀ t j, (∑ i, X (label t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  obtain ⟨x,y,direct⟩ := one
  let label := (em.toEmbedding.trans first).trans ep.toEmbedding
  let X (s : P') (i : A') := x (ep.symm s) (ea.symm i)
  let Y (s : P') (j : B') := y (ep.symm s) (eb.symm j)
  have tag (t : Q') : label t=ep (first (em t)) := rfl
  refine ⟨label,X,Y,?_⟩
  intro H outer row col total
  let pull (t : Q) (ij : A × B) := H (em.symm t) (ea ij.1,eb ij.2)
  have out (t : Q) (s : P) : (∑ ij : A×B, (x s ij.1*y s ij.2)*pull t ij)=0 := by
    have h := outer (em.symm t) (ep s)
    rw [← (ea.prodCongr eb).sum_comp] at h
    simpa only [pull,X,Y,Equiv.prodCongr_apply,Prod.map,Equiv.symm_apply_apply] using h
  have rows (t : Q) (i : A) : (∑ j, y (first t) j*pull t (i,j))=0 := by
    have h := row (em.symm t) (ea i)
    rw [← eb.sum_comp] at h
    simpa only [tag,Y,pull,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using h
  have cols (t : Q) (j : B) : (∑ i, x (first t) i*pull t (i,j))=0 := by
    have h := col (em.symm t) (eb j)
    rw [← ea.sum_comp] at h
    simpa only [tag,X,pull,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using h
  have trace : (∑ t,pull t)=0 := by
    funext ij
    have h := congrFun total (ea ij.1,eb ij.2)
    rw [Finset.sum_apply,← em.symm.sum_comp] at h
    simpa only [pull,Finset.sum_apply,Pi.zero_apply] using h
  have zero := direct pull out rows cols trace
  funext t ij
  simpa only [pull,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta,Pi.zero_apply] using
    congrFun (congrFun zero (em t)) (ea.symm ij.1,eb.symm ij.2)

lemma square_marked_batch {k r : ℕ} (hk : 4 ≤ k) (level : r+1=(k-1)*(k-1)) (flow : (∃ a b : ℕ, a+b+1=k ∧ ∃ left : Fin k→Fin a, ∃ right : Fin k→Fin b,
    ∀ f : Fin k→ℂ,
    (∀ i, (∑ j,if left j=i then f j else 0)=0) →
    (∀ i, (∑ j,if right j=i then f j else 0)=0) →
    ∀ i j : Fin k, (j.val=i.val+1 ∨ (i.val+1=k ∧ j.val=0)) →
        f i=0 → f j=0 → f=0)) :
    ∃ first : Fin k ↪ Fin r, ∃ x : Fin r → Fin k → ℂ, ∃ y : Fin r → Fin k → ℂ,
    ∀ H : Fin k → Fin k × Fin k → ℂ,
      (∀ t s, (∑ ij : Fin k × Fin k, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0 := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨a,b,vertices,edge,label,edges,fiber⟩ := physical_graph hk flow
  let I := Fin a ⊕ (Unit ⊕ Fin b)
  let P := {ij : I × ZMod k // ¬edge ij=true} ⊕ ZMod k
  have ca : Fintype.card I=k := by simp [I]; omega
  have cp : Fintype.card P=r := by
    have dim : k*k=(k-1)*(k-1)+(k-1)+(k-1)+1 := by
      calc
        _ = (k-1+1)*(k-1+1) := by rw [show k-1+1=k by omega]
        _ = _ := by ring
    have room : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    simp only [P,Fintype.card_sum,Fintype.card_subtype_compl,Fintype.card_prod,ca,ZMod.card]
    change k*k - Fintype.card {ij : I × ZMod k // edge ij=true} + k = r
    rw [show Fintype.card {ij : I × ZMod k // edge ij=true}=3*k from edges]
    omega
  let ea : I ≃ Fin k := Fintype.equivFinOfCardEq ca
  let eb : ZMod k ≃ Fin k := Fintype.equivFinOfCardEq (ZMod.card k)
  let ep : P ≃ Fin r := Fintype.equivFinOfCardEq cp
  let first : ZMod k ↪ P := Function.Embedding.inr
  exact transport_marked ea eb ep eb.symm first
    (CriticalLastSlice.TwoPlanes.batch_of_character_fibers (fun ij => edge ij=true) label id fiber)

end CriticalSquareFlows

namespace CriticalSquareFlows

theorem common_last_column_tests {a m : ℕ} (ha : 0<a) (v : Fin m → Fin a → ℂ)
    (nonzero : ∀ t, v t≠0) :
    ∃ W : Fin (a-1) → Fin a → ℂ, ∀ (t : Fin m) (g : Fin a → ℂ),
      (∀ j, ∑ i, W j i*g i=0) → (∑ i, v t i*g i)=0 → g=0 := by
  classical
  let _ : NeZero a := ⟨ha.ne'⟩
  let pts : Option (Fin m) → Fin a → ℂ := fun t => t.elim 1 v
  have all (t : Option (Fin m)) : pts t≠0 := by
    cases t with | none => exact one_ne_zero | some s => exact nonzero s
  obtain ⟨h,regular⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℂ) pts all
  have hn : h≠0 := fun hz => regular .none (by rw [hz,LinearMap.zero_apply])
  have transverse (t : Fin m) : h (v t) ≠ 0 := regular (.some t)
  have dim : Module.finrank ℂ h.ker=a-1 := by
    have eq := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at eq
    omega
  let B := (Module.finBasis ℂ h.ker).reindex (finCongr dim)
  refine ⟨fun j => (B j : Fin a → ℂ),?_⟩
  intro t g basis old
  let L : (Fin a → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun q => ∑ i,q i*g i
    map_add' := by intro u v; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c v; simp [mul_assoc,Finset.mul_sum] }
  have on_hyperplane : L.comp h.ker.subtype=0 :=
    B.ext fun j => basis j
  have atPoint : L (v t)=0 := old
  have kill (p : Fin a → ℂ) : L p=0 := by
    let c := h p / h (v t)
    let q := p-c • v t
    have hq : q∈h.ker := by
      change h (p-c • v t)=0
      rw [map_sub,map_smul,smul_eq_mul,show c*h (v t)=h p from div_mul_cancel₀ _ (transverse t),sub_self]
    have zero : L q=0 := LinearMap.congr_fun on_hyperplane ⟨q,hq⟩
    simpa only [q,map_sub,map_smul,atPoint,smul_zero,sub_zero] using zero
  funext i
  have eq := kill (Pi.single i 1)
  change (∑ j, (Pi.single i 1 : Fin a → ℂ) j*g j)=0 at eq
  simpa [Pi.single_apply,ite_mul] using eq

theorem add_one_column {a b r m : ℕ} (ha : 0<a)
    (one : ∃ mark : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin m → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    ∃ mark : Fin m ↪ Fin (r+(a-1)), ∃ x : Fin (r+(a-1)) → Fin a → ℂ,
      ∃ y : Fin (r+(a-1)) → Fin (b+1) → ℂ, ∀ F : Fin m → Fin a × Fin (b+1) → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin (b+1),(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0 := by
  classical
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨first,x₀,y,direct⟩ := one
  let x (s : Fin r) : Fin a → ℂ := if x₀ s=0 then 1 else x₀ s
  have xn (s : Fin r) : x s≠0 := by
    by_cases hz : x₀ s=0 <;> simp [x,hz]
  obtain ⟨W,test⟩ := common_last_column_tests ha (fun t => x (first t)) (fun t => xn (first t))
  let M := first.trans (Fin.castAddEmb (a-1))
  let X : Fin (r+(a-1)) → Fin a → ℂ := Fin.append x W
  let Y : Fin (r+(a-1)) → Fin (b+1) → ℂ :=
    Fin.append (fun s => Fin.snoc (y s) 0) (fun _ => Fin.snoc (0 : Fin b → ℂ) 1)
  have mark_val (t : Fin m) : M t=Fin.castAdd (a-1) (first t) := rfl
  refine ⟨M,X,Y,?_⟩
  intro F products rows cols total
  let old (t : Fin m) (ij : Fin a × Fin b) := F t (ij.1,ij.2.castSucc)
  have oldsum : ∑ t,old t=0 := by
    funext ij
    simpa only [old,Finset.sum_apply,Pi.zero_apply] using congrFun total (ij.1,ij.2.castSucc)
  have oldzero : old=0 := by
    apply direct old _ _ _ oldsum
    · intro t s
      by_cases zero : x₀ s=0
      · simp [zero]
      · have eq := products t (Fin.castAdd (a-1) s)
        simpa only [X,Y,Fin.append_left,Fintype.sum_prod_type,Fin.sum_univ_castSucc,Fin.snoc_castSucc,
          Fin.snoc_last,mul_zero,zero_mul,add_zero,old,x,if_neg zero] using eq
    · intro t i
      simpa only [Y,mark_val,Fin.append_left,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
        zero_mul,add_zero,old] using rows t i
    · intro t j
      by_cases zero : x₀ (first t)=0
      · simp [zero]
      · simpa only [X,mark_val,Fin.append_left,x,if_neg zero,old] using cols t j.castSucc
  have last (t : Fin m) : (fun i => F t (i,Fin.last b))=0 := by
    apply test t
    · intro j
      have eq := products t (Fin.natAdd r j)
      simpa only [X,Y,Fin.append_right,Fintype.sum_prod_type,Fin.sum_univ_castSucc,Fin.snoc_castSucc,
        Fin.snoc_last,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,mul_one] using eq
    · simpa only [X,mark_val,Fin.append_left] using cols t (Fin.last b)
  funext t ij
  obtain ⟨i,j⟩ := ij
  exact Fin.lastCases (motive:=fun j => F t (i,j)=0) (congrFun (last t) i)
    (fun k => congrFun (congrFun oldzero t) (i,k)) j

theorem near_square_of_square (k : ℕ) (hk : 2 ≤ k)
    (one : let r := (k-1)*(k-1)-1
      ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r → Fin k → ℂ, ∃ y : Fin r → Fin k → ℂ,
      ∀ F : Fin k → Fin k × Fin k → ℂ,
        (∀ t s, ∑ ij : Fin k × Fin k,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    let b := k+1
    let r := (k-1)*(b-1)-1
    let h := (k+b)/2
    ∃ mark : Fin h ↪ Fin r, ∃ x : Fin r → Fin k → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin h → Fin k × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin k × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0 := by
  dsimp only
  have sides : (k+(k+1))/2=k := by omega
  have diff : ((k-1)*(k-1)-1)+(k-1)=(k-1)*((k+1)-1)-1 := by
    have pos : 0<(k-1)*(k-1) := Nat.mul_pos (by omega) (by omega)
    have sum := congrArg (fun j : ℕ => (k-1)*j) (Nat.sub_add_cancel (show 1≤k by omega))
    rw [Nat.mul_add,Nat.mul_one] at sum
    rw [Nat.add_sub_cancel]
    omega
  rw [sides,←diff]
  exact add_one_column (by omega : 0<k) one

end CriticalSquareFlows

namespace CriticalSquareFlows

open _root_.FriedlandOrdinaryH1.CriticalLastSlice.TwoPlanes

theorem odd_square_marking (k : ℕ) (hk : 3≤k) (odd : Odd k) :
    let r := (k-1)*(k-1)-1
    ∃ mark : Fin k ↪ Fin r, ∃ x : Fin r → Fin k → ℂ, ∃ y : Fin r → Fin k → ℂ,
    ∀ F : Fin k → Fin k × Fin k → ℂ,
      (∀ t s, ∑ ij : Fin k × Fin k,(x s ij.1*y s ij.2)*F t ij=0) →
      (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
      (∑ t,F t)=0 → F=0 := by
  classical
  intro r
  let _ : NeZero k := ⟨by omega⟩
  let P := {ij : ZMod k × ZMod k // ¬(ij.2=ij.1 ∨ ij.2=ij.1+1 ∨ ij.2=ij.1+2)} ⊕ ZMod k
  have lev : r+1=(k-1)*(k-1) := by
    have pos := Nat.mul_pos (show 0<k-1 by omega) (show 0<k-1 by omega)
    dsimp [r]
    omega
  have size : Fintype.card P=r := (square_point_card k hk).trans (square_card_of_level hk lev).symm
  let ea : ZMod k ≃ Fin k := Fintype.equivFinOfCardEq (ZMod.card k)
  let ep : P ≃ Fin r := Fintype.equivFinOfCardEq size
  exact transport_marked ea ea ep ea.symm Function.Embedding.inr (odd_square_batch k hk odd)

end CriticalSquareFlows

namespace CriticalSquareFlows

open Arxiv.«0805.3777»

theorem all_square_marking {k r : ℕ} (hk : 4≤k) (level : r+1=(k-1)*(k-1)) :
    ∃ first : Fin k ↪ Fin r, ∃ x : Fin r→Fin k→ℂ, ∃ y : Fin r→Fin k→ℂ,
  ∀ H : Fin k→Fin k × Fin k→ℂ,
    (∀ t s, (∑ ij : Fin k × Fin k,(x s ij.1*y s ij.2)*H t ij)=0) →
    (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
    (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  rcases Nat.even_or_odd k with even | odd
  · exact square_marked_batch hk level
      (all_even_of_step (fun _ two flow => subdivide two flow) k hk even)
  have eq : r=(k-1)*(k-1)-1 := by omega
  rw [eq]
  exact odd_square_marking k (by omega) odd

end CriticalSquareFlows

namespace CriticalSquareFlows

private lemma zero_theta (v : Fin 3 → ℂ) (total : v 0+v 1+v 2=0) (a b : Fin 3)
    (distinct : a≠b) (first : v a=0) (second : v b=0) : v=0 := by
  have choices (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases choices a with rfl | rfl | rfl <;> rcases choices b with rfl | rfl | rfl <;> first
    | exact False.elim (distinct rfl)
    | funext t; change v t=0; rcases choices t with rfl | rfl | rfl <;> first | exact first | exact second | linear_combination total-first-second

private lemma theta_detect {n : ℕ} (path : Fin n → Fin 3) (v : Fin 3 → ℂ) (f : Fin n → ℂ)
    (total : v 0+v 1+v 2=0) (values : ∀ i, f i=0 ↔ v (path i)=0)
    (different : ∀ i j : Fin n, (j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) → path i≠path j) :
    ∀ i j : Fin n, (j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) → f i=0 → f j=0 → f=0 := by
  intro i j adjacent hi hj
  have vanishes := zero_theta v total (path i) (path j) (different i j adjacent) ((values i).mp hi) ((values j).mp hj)
  funext e
  exact (values e).mpr (congrFun vanishes (path e))

theorem chord_four : (∃ a b : ℕ, a+b+1=4 ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin 4→Fin a, ∃ right : Fin 4→Fin b,
    ∀ f : Fin 4→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin 4,(j.val=i.val+1 ∨ (i.val+1=4 ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) := by
  let l : Fin 4 → Fin 2 := ![0,0,1,0]
  let r : Fin 4 → Fin 1 := fun _ => 0
  refine ⟨2,1,by decide,0,1,0,l,r,?_⟩
  intro f left _
  have flow := left 0
  have through := left 1
  norm_num [l,Fin.sum_univ_succ] at flow through
  change f 0+(f 1+f 3)=0 at flow
  change -f 0+f 2=0 at through
  have c₂ : f 2=f 0 := by linear_combination through
  let path : Fin 4 → Fin 3 := ![0,1,0,2]
  let v : Fin 3 → ℂ := ![f 0,f 1,f 3]
  apply theta_detect path v f _ _ (by decide)
  · change f 0+f 1+f 3=0
    linear_combination flow
  · intro i
    fin_cases i
    · rfl
    · rfl
    · change f 2=0 ↔ f 0=0
      rw [c₂]
    · rfl

theorem chord_five : (∃ a b : ℕ, a+b+1=5 ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin 5→Fin a, ∃ right : Fin 5→Fin b,
    ∀ f : Fin 5→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin 5,(j.val=i.val+1 ∨ (i.val+1=5 ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) := by
  let l : Fin 5 → Fin 2 := ![0,0,0,1,1]
  let r : Fin 5 → Fin 2 := ![0,0,1,0,1]
  refine ⟨2,2,by decide,0,1,0,l,r,?_⟩
  intro f left right
  have flow := left 0
  have arm₀ := right 0
  have arm₁ := right 1
  norm_num [l,Fin.sum_univ_succ] at flow
  norm_num [r,Fin.sum_univ_succ] at arm₀ arm₁
  change f 0+(f 1+f 2)=0 at flow
  change f 1+f 3=0 at arm₀
  change f 2+f 4=0 at arm₁
  have a₃ : f 3= -f 1 := by linear_combination arm₀
  have b₄ : f 4= -f 2 := by linear_combination arm₁
  let path : Fin 5 → Fin 3 := ![0,1,2,1,2]
  let v : Fin 3 → ℂ := ![f 0,f 1,f 2]
  apply theta_detect path v f _ _ (by decide)
  · change f 0+f 1+f 2=0
    linear_combination flow
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change f 3=0 ↔ f 1=0
      rw [a₃,neg_eq_zero]
    · change f 4=0 ↔ f 2=0
      rw [b₄,neg_eq_zero]

theorem chord_six : (∃ a b : ℕ, a+b+1=6 ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin 6→Fin a, ∃ right : Fin 6→Fin b,
    ∀ f : Fin 6→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin 6,(j.val=i.val+1 ∨ (i.val+1=6 ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) := by
  let l : Fin 6 → Fin 3 := ![0,0,1,2,0,2]
  let r : Fin 6 → Fin 2 := ![0,1,0,1,0,0]
  refine ⟨3,2,by decide,0,1,0,l,r,?_⟩
  intro f left right
  have flow := left 0
  have through := left 1
  have last := left 2
  have middle := right 1
  norm_num [l,Fin.sum_univ_succ,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at flow through last
  norm_num [r,Fin.sum_univ_succ] at middle
  change f 0+(f 1+f 4)=0 at flow
  change -f 0+f 2=0 at through
  change f 3+f 5=0 at last
  change f 1+f 3=0 at middle
  have c₂ : f 2=f 0 := by linear_combination through
  have a₃ : f 3= -f 1 := by linear_combination middle
  have a₅ : f 5=f 1 := by linear_combination last-middle
  let path : Fin 6 → Fin 3 := ![0,1,0,1,2,1]
  let v : Fin 3 → ℂ := ![f 0,f 1,f 4]
  apply theta_detect path v f _ _ (by decide)
  · change f 0+f 1+f 4=0
    linear_combination flow
  · intro i
    fin_cases i
    · rfl
    · rfl
    · change f 2=0 ↔ f 0=0
      rw [c₂]
    · change f 3=0 ↔ f 1=0
      rw [a₃,neg_eq_zero]
    · rfl
    · change f 5=0 ↔ f 1=0
      rw [a₅]

theorem chord_seven : (∃ a b : ℕ, a+b+1=7 ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin 7→Fin a, ∃ right : Fin 7→Fin b,
    ∀ f : Fin 7→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin 7,(j.val=i.val+1 ∨ (i.val+1=7 ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) := by
  let l : Fin 7 → Fin 3 := ![0,0,2,0,1,1,1]
  let r : Fin 7 → Fin 3 := ![0,0,2,1,2,0,1]
  refine ⟨3,3,by decide,0,2,0,l,r,?_⟩
  intro f left right
  have flow := left 0
  have through := left 2
  have cEnd := right 2
  have aEnd := right 0
  have bEnd := right 1
  norm_num [l,Fin.sum_univ_succ,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at flow through
  norm_num [r,Fin.sum_univ_succ,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at cEnd aEnd bEnd
  change f 0+(f 1+f 3)=0 at flow
  change -f 0+f 2=0 at through
  change f 2+f 4=0 at cEnd
  change f 1+f 5=0 at aEnd
  change f 3+f 6=0 at bEnd
  have c₂ : f 2=f 0 := by linear_combination through
  have c₄ : f 4= -f 0 := by linear_combination cEnd-through
  have a₅ : f 5= -f 1 := by linear_combination aEnd
  have b₆ : f 6= -f 3 := by linear_combination bEnd
  let path : Fin 7 → Fin 3 := ![0,1,0,2,0,1,2]
  let v : Fin 3 → ℂ := ![f 0,f 1,f 3]
  apply theta_detect path v f _ _ (by decide)
  · change f 0+f 1+f 3=0
    linear_combination flow
  · intro i
    fin_cases i
    · rfl
    · rfl
    · change f 2=0 ↔ f 0=0
      rw [c₂]
    · rfl
    · change f 4=0 ↔ f 0=0
      rw [c₄,neg_eq_zero]
    · change f 5=0 ↔ f 1=0
      rw [a₅,neg_eq_zero]
    · change f 6=0 ↔ f 3=0
      rw [b₆,neg_eq_zero]

end CriticalSquareFlows

namespace CriticalSquareFlows

private theorem chord_sum_seven (f : Fin 7→ℂ) :
    (∑ i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+f 6))))) := by
  simp [Fin.sum_univ_succ]

private theorem same_ite {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (x y : V) (z : ℂ) :
    (if e x=e y then z else 0)=(if x=y then z else 0) := by
  by_cases h : x=y
  · subst y; simp
  · simp [h,e.injective.ne h]

theorem chord_subdivide {n : ℕ} (hn : 3≤n) : (∃ a b : ℕ, a+b+1=n ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin n→Fin a, ∃ right : Fin n→Fin b,
    ∀ f : Fin n→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin n,(j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) → (∃ a b : ℕ, a+b+1=(n+4) ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin (n+4)→Fin a, ∃ right : Fin (n+4)→Fin b,
    ∀ f : Fin (n+4)→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin (n+4),(j.val=i.val+1 ∨ (i.val+1=(n+4) ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) := by
  classical
  rintro ⟨a,b,size,source,sink,wit,left,right,detect⟩
  let k := n-3
  let old : Fin 3 ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (by dsimp [k];omega))
  let added : Fin 7 ⊕ Fin k ≃ Fin (n+4) := finSumFinEquiv.trans (finCongr (by dsimp [k];omega))
  let va : (Fin a ⊕ Fin 2) ≃ Fin (a+2) := finSumFinEquiv
  let vb : (Fin b ⊕ Fin 2) ≃ Fin (b+2) := finSumFinEquiv
  let i₀ := old (.inl 0)
  let i₁ := old (.inl 1)
  let i₂ := old (.inl 2)
  let oldtail (z : Fin k) := old (.inr z)
  let lhead : Fin 7 → Fin a ⊕ Fin 2 :=
    ![.inl (left i₀),.inl (left i₁),.inl (left i₂),.inr 0,.inr 1,.inr 0,.inr 1]
  let rhead : Fin 7 → Fin b ⊕ Fin 2 :=
    ![.inl (right i₀),.inr 0,.inr 1,.inr 0,.inr 1,.inl (right i₁),.inl (right i₂)]
  let ltail (z : Fin k) : Fin a ⊕ Fin 2 := .inl (left (oldtail z))
  let rtail (z : Fin k) : Fin b ⊕ Fin 2 := .inl (right (oldtail z))
  let left' (e : Fin (n+4)) := va ((added.symm e).elim lhead ltail)
  let right' (e : Fin (n+4)) := vb ((added.symm e).elim rhead rtail)
  refine ⟨a+2,b+2,by omega,va (.inl source),va (.inl sink),vb (.inl wit),left',right',?_⟩
  intro F leftZero rightZero
  let x (j : Fin 7) := F (added (.inl j))
  let y (j : Fin k) := F (added (.inr j))
  have total (φ : Fin (n+4)→ℂ) : (∑ j,φ j)=
      (∑ i : Fin 7,φ (added (.inl i)))+∑ z : Fin k,φ (added (.inr z)) := by
    rw [← added.sum_comp φ,Fintype.sum_sum_type]
  have atPrefix (i : Fin 7) : (added (.inl i)).val=i.val := rfl
  have away (z : Fin k) : (added (.inr z)).val≠0 := by change 7+z.val≠0; omega
  have leftSum (v : Fin a ⊕ Fin 2) :
      (∑ j : Fin 7,if j.val=0 then
          (if (.inl source : Fin a ⊕ Fin 2)=v then x j else 0)-(if (.inl sink : Fin a ⊕ Fin 2)=v then x j else 0)
        else if lhead j=v then x j else 0)+
      (∑ j : Fin k,if ltail j=v then y j else 0)=0 := by
    have h := leftZero (va v)
    rw [total] at h
    simpa only [left',Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,atPrefix,if_neg (away _),
      same_ite va,x,y] using h
  have rightSum (v : Fin b ⊕ Fin 2) :
      (∑ j : Fin 7,if j.val≠0 then (if rhead j=v then x j else 0) else 0)+
      (∑ j : Fin k,if rtail j=v then y j else 0)=0 := by
    have h := rightZero (vb v)
    rw [total] at h
    simpa only [right',Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,atPrefix,ite_and,
      if_pos (away _),same_ite vb,x,y] using h
  have rr₀ : x 1+x 3=0 := by simpa [chord_sum_seven,rhead,rtail] using rightSum (.inr 0)
  have rr₁ : x 2+x 4=0 := by simpa [chord_sum_seven,rhead,rtail] using rightSum (.inr 1)
  have ll₀ : x 3+x 5=0 := by simpa [chord_sum_seven,lhead,ltail] using leftSum (.inr 0)
  have ll₁ : x 4+x 6=0 := by simpa [chord_sum_seven,lhead,ltail] using leftSum (.inr 1)
  have tie₀ : x 1=x 5 := by linear_combination rr₀-ll₀
  have tie₁ : x 2=x 6 := by linear_combination rr₁-ll₁
  let shift (j : Fin n) : Fin (n+4) := ⟨if j.val=0 then 0 else 4+j.val,by split <;> have := j.isLt <;> omega⟩
  let f (j : Fin n) := F (shift j)
  have first₀ : f i₀=x 0 := congrArg F (Fin.ext rfl)
  have first₁ : f i₁=x 5 := congrArg F (Fin.ext rfl)
  have first₂ : f i₂=x 6 := congrArg F (Fin.ext rfl)
  have tail (z : Fin k) : f (oldtail z)=y z := congrArg F (Fin.ext (by
    change (if 3+z.val=0 then 0 else 4+(3+z.val))=7+z.val
    split <;> omega))
  have oldPrefix (j : Fin 3) : (old (.inl j)).val=j.val := rfl
  have oldAway (z : Fin k) : (old (.inr z)).val≠0 := by change 3+z.val≠0; omega
  have oldLeft (v : Fin a) : (∑ j : Fin n,if j.val=0 then (if source=v then f j else 0)-
        (if sink=v then f j else 0) else if left j=v then f j else 0)=0 := by
    rw [← old.sum_comp (fun j : Fin n => if j.val=0 then (if source=v then f j else 0)-
        (if sink=v then f j else 0) else if left j=v then f j else 0),Fintype.sum_sum_type,Fin.sum_univ_three]
    have h := leftSum (.inl v)
    simp [chord_sum_seven,lhead,ltail,tie₀,tie₁] at h
    simp only [oldPrefix,if_neg (oldAway _)]
    change
      ((if source=v then f i₀ else 0)-(if sink=v then f i₀ else 0)+(if left i₁=v then f i₁ else 0)+
       (if left i₂=v then f i₂ else 0))+(∑ z : Fin k,if left (oldtail z)=v then f (oldtail z) else 0)=0
    simpa only [first₀,first₁,first₂,tail,add_assoc] using h
  have oldRight (v : Fin b) : (∑ j : Fin n,if j.val≠0 ∧ right j=v then f j else 0)=0 := by
    rw [← old.sum_comp (fun j : Fin n => if j.val≠0 ∧ right j=v then f j else 0),Fintype.sum_sum_type,
      Fin.sum_univ_three]
    have h := rightSum (.inl v)
    simp [chord_sum_seven,rhead,rtail] at h
    simp only [oldPrefix,ite_and,if_pos (oldAway _)]
    change (0+(if right i₁=v then f i₁ else 0)+(if right i₂=v then f i₂ else 0))+
      (∑ z : Fin k,if right (oldtail z)=v then f (oldtail z) else 0)=0
    simpa only [first₁,first₂,tail,zero_add] using h
  let project (e : Fin (n+4)) : Fin n :=
    ⟨if e.val=0 then 0 else if e.val<5 then (e.val-1)%2+1 else e.val-4,by
      split_ifs <;> have := e.isLt <;> omega⟩
  have early (s : Fin 5) :
      F (added (.inl ⟨s.val,by have := s.isLt; omega⟩))=0 ↔
      f (project (added (.inl ⟨s.val,by have := s.isLt; omega⟩)))=0 := by
    fin_cases s
    · change x 0=0 ↔ f i₀=0
      rw [first₀]
    · change x 1=0 ↔ f i₁=0
      rw [first₁,tie₀]
    · change x 2=0 ↔ f i₂=0
      rw [first₂,tie₁]
    · have eq : project (added (.inl (3 : Fin 7)))=i₁ := by
        apply Fin.ext
        change (if (3:ℕ)=0 then 0 else if 3<5 then (3-1)%2+1 else 3-4)=1
        decide
      change x 3=0 ↔ f (project (added (.inl (3:Fin 7))))=0
      rw [eq,first₁,eq_neg_of_add_eq_zero_left ll₀,neg_eq_zero]
    · have eq : project (added (.inl (4 : Fin 7)))=i₂ := by
        apply Fin.ext
        change (if (4:ℕ)=0 then 0 else if 4<5 then (4-1)%2+1 else 4-4)=2
        decide
      change x 4=0 ↔ f (project (added (.inl (4:Fin 7))))=0
      rw [eq,first₂,eq_neg_of_add_eq_zero_left ll₁,neg_eq_zero]
  have zeroes (i : Fin (n+4)) : F i=0 ↔ f (project i)=0 := by
    by_cases sm : i.val<5
    · let s : Fin 5 := ⟨i.val,sm⟩
      have eq : added (.inl (⟨s.val,by have := s.isLt;omega⟩ : Fin 7))=i := Fin.ext rfl
      simpa only [eq] using early s
    · have eq : shift (project i)=i := by
        apply Fin.ext
        change (if (if i.val=0 then 0 else if i.val<5 then (i.val-1)%2+1 else i.val-4)=0
          then 0 else 4+(if i.val=0 then 0 else if i.val<5 then (i.val-1)%2+1 else i.val-4))=i.val
        split_ifs <;> omega
      change F i=0 ↔ F (shift (project i))=0
      rw [eq]
  intro i j adj zi zj
  have edge :
      ((project j).val=(project i).val+1 ∨ ((project i).val+1=n ∧ (project j).val=0)) ∨
      ((project i).val=(project j).val+1 ∨ ((project j).val+1=n ∧ (project i).val=0)) := by
    dsimp only [project]
    split_ifs <;> omega
  have orig : f=0 := by
    rcases edge with h|h
    · exact detect f oldLeft oldRight _ _ h ((zeroes i).mp zi) ((zeroes j).mp zj)
    · exact detect f oldLeft oldRight _ _ h ((zeroes j).mp zj) ((zeroes i).mp zi)
  funext e
  exact (zeroes e).mpr (congrFun orig (project e))

end CriticalSquareFlows

namespace CriticalSquareFlows

theorem all_chords (n : ℕ) (hn : 4≤n) : (∃ a b : ℕ, a+b+1=n ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin n→Fin a, ∃ right : Fin n→Fin b,
    ∀ f : Fin n→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin n,(j.val=i.val+1 ∨ (i.val+1=n ∧ j.val=0)) →
       f i=0 → f j=0 → f=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<8
    · obtain rfl | rfl | rfl | rfl : n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
      · exact chord_four
      · exact chord_five
      · exact chord_six
      · exact chord_seven
    · obtain ⟨j,rfl⟩ : ∃ j,n=j+4 := ⟨n-4,by omega⟩
      exact chord_subdivide (by omega : 3≤j) (ih j (by omega) (by omega))

end CriticalSquareFlows

namespace CriticalSquareFlows

private theorem split_chord_value {n : ℕ} (origin : Fin n) (atZero : origin.val=0)
    (u v : Fin n→ℂ) :
    (∑ j,if j.val=0 then u j else v j)=u origin+(∑ j,if j.val≠0 then v j else 0) := by
  classical
  have split (j : Fin n) : (if j.val=0 then u j else v j)=
      (if j=origin then u origin else 0)+(if j.val≠0 then v j else 0) := by
    by_cases h : j=origin
    · subst j; simp [atZero]
    · have nz : j.val≠0 := fun e => h (Fin.ext (e.trans atZero.symm))
      simp [h,nz]
  simp only [split,Finset.sum_add_distrib]
  simp

private theorem labeled_chord_values {n : ℕ} (origin : Fin n) (atZero : origin.val=0)
    {V : Type*} [DecidableEq V] (special v : V) (side : Fin n→V) (f : Fin n→ℂ) :
    (∑ j,if (if j.val=0 then special else side j)=v then f j else 0)=
      (if special=v then f origin else 0)+(∑ j,if j.val≠0 ∧ side j=v then f j else 0) := by
  classical
  calc
    _ = ∑ j,if j.val=0 then (if special=v then f j else 0) else (if side j=v then f j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val=0 <;> simp [h]
    _ = _ := by
      rw [split_chord_value origin atZero]
      simp only [ite_and]

theorem chord_profile_detector {k : ℕ} [NeZero k] (hk : 5≤k) (hc : (∃ a b : ℕ, a+b+1=(k-1) ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin (k-1)→Fin a, ∃ right : Fin (k-1)→Fin b,
    ∀ f : Fin (k-1)→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin (k-1),(j.val=i.val+1 ∨ (i.val+1=(k-1) ∧ j.val=0)) →
       f i=0 → f j=0 → f=0)) :
    ∃ a b : ℕ,a+b+1=k-1 ∧ ∃ center : Fin b,∃ L : ZMod k→Fin a,∃ R : ZMod k→Fin b,
      ∀ A C : ZMod k→ℂ,∀ D : ℂ,
        (∀ j,j≠1 → A j=C (j-1)) → A 1= -C 1 → C 0= -C (-1) → D= -C 1+C (-1) →
        (∀ i,(∑ j,if L j=i then A j else 0)=0) →
        (∀ i,(∑ j,if R j=i then C j else 0)+(if center=i then D else 0)=0) →
        ∀ s : ZMod k,A s=0 → C (s-2)=0 → C=0 := by
  classical
  let n := k-1
  let zero : Fin n := ⟨0,by dsimp [n]; omega⟩
  let last : Fin n := ⟨n-1,by dsimp [n]; omega⟩
  obtain ⟨a,b,size,source,sink,center,left,right,detect⟩ := hc
  let toZ : Fin k ≃ ZMod k :=
    { toFun := fun j => (j.val:ZMod k)
      invFun := fun j => ⟨j.val,j.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := ZMod.natCast_zmod_val }
  let E : Fin 1 ⊕ Fin n ≃ ZMod k :=
    (finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))).trans toZ
  let E' := E.trans (Equiv.addRight (1:ZMod k))
  let node (e : Fin n) := ((1+e.val:ℕ):ZMod k)
  have initial (s : Fin 1) : E (.inl s)=0 := by
    change (s.val:ZMod k)=0
    rw [show s.val=0 by have := s.isLt; omega,Nat.cast_zero]
  have atEdge (s : Fin n) : E (.inr s)=node s := rfl
  have moved (s : Fin 1 ⊕ Fin n) : E' s=E s+1 := rfl
  have origin : node zero=1 := by change ((1+0:ℕ):ZMod k)=1; simp
  have final : node last=(-1:ZMod k) := by
    have lim : (1+last.val)+1=k := by dsimp [last,n]; omega
    have z : node last+1=0 := by rw [show node last+1=(((1+last.val)+1:ℕ):ZMod k) by simp [node],lim,ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left z
  let ltag : Fin 1 ⊕ Fin n → Fin a :=
    Sum.elim (fun _ => sink) (fun j => if j.val=0 then source else left j)
  let rtag : Fin 1 ⊕ Fin n → Fin b :=
    Sum.elim (fun _ => center) (fun j => if j.val=0 then center else right j)
  let L (j : ZMod k) := ltag (E'.symm j)
  let R (j : ZMod k) := rtag (E.symm j)
  refine ⟨a,b,size,center,L,R,?_⟩
  intro A C D ordinary sinkValue zeroValue correction leftRows rightRows
  let f (j : Fin n) := C (node j)
  have fzero : f zero=C 1 := by simp only [f,origin]
  have flast : f last=C (-1) := by simp only [f,final]
  have edgeVal (j : Fin n) : A (node j+1)=f j := by
    have nz : node j≠0 := by
      intro eq
      have bound : 1+j.val<k := by have := j.isLt; dsimp [n] at this; omega
      have vals := congrArg ZMod.val eq
      change (((1+j.val:ℕ):ZMod k)).val=(0:ZMod k).val at vals
      rw [ZMod.val_natCast_of_lt bound,ZMod.val_zero] at vals
      omega
    have ne : node j+1≠(1:ZMod k) := fun h => nz (by linear_combination h)
    simpa only [add_sub_cancel_right] using ordinary (node j+1) ne
  have oldLeft (v : Fin a) : (∑ j : Fin n,if j.val=0 then (if source=v then f j else 0)-
      (if sink=v then f j else 0) else if left j=v then f j else 0)=0 := by
    have row := leftRows v
    rw [← E'.sum_comp (fun j => if L j=v then A j else 0),Fintype.sum_sum_type] at row
    simp only [L,Equiv.symm_apply_apply,ltag,Sum.elim_inl,Sum.elim_inr] at row
    simp only [moved,initial,atEdge,zero_add,edgeVal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul] at row
    rw [labeled_chord_values zero rfl source v left f,sinkValue,← fzero] at row
    rw [split_chord_value zero rfl]
    simp only [ite_and] at row
    by_cases sv : source=v <;> by_cases tv : sink=v <;> simp [sv,tv] at row ⊢ <;> linear_combination row
  have oldRight (v : Fin b) : (∑ j : Fin n,if j.val≠0 ∧ right j=v then f j else 0)=0 := by
    have row := rightRows v
    rw [← E.sum_comp (fun j => if R j=v then C j else 0),Fintype.sum_sum_type] at row
    simp only [R,Equiv.symm_apply_apply,rtag,Sum.elim_inl,Sum.elim_inr] at row
    simp only [initial,atEdge,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul] at row
    change (if center=v then C 0 else 0)+
      (∑ j : Fin n,if (if j.val=0 then center else right j)=v then f j else 0)+
      (if center=v then D else 0)=0 at row
    rw [labeled_chord_values zero rfl center v right f] at row
    by_cases cv : center=v
    · simp only [if_pos cv,fzero,zeroValue,correction] at row
      linear_combination row
    · simpa only [if_neg cv,zero_add,add_zero] using row
  intro s hA hC
  have lastFirst (atEnd : f last=0) (atStart : f zero=0) : f=0 :=
    detect f oldLeft oldRight last zero (.inr ⟨by dsimp [last,n]; omega,rfl⟩) atEnd atStart
  have killed : f=0 := by
    obtain ⟨u|e,rfl⟩ := E'.surjective s
    · rw [moved,initial,zero_add] at hA hC
      rw [sinkValue,neg_eq_zero] at hA
      exact lastFirst (by simpa only [flast,show (1:ZMod k)-2= -1 by ring] using hC)
        (fzero.trans hA)
    · rw [moved,atEdge] at hA hC
      rw [edgeVal] at hA
      by_cases iszero : e.val=0
      · have ez : e=zero := Fin.ext iszero
        subst e
        rw [origin,show (1:ZMod k)+1-2=0 by ring,zeroValue,neg_eq_zero] at hC
        exact lastFirst (flast.trans hC) hA
      · let prev : Fin n := ⟨e.val-1,by have := e.isLt; omega⟩
        have inc : e.val=prev.val+1 := by dsimp [prev]; omega
        have eq : node e+1-2=node prev := by
          change ((1+e.val:ℕ):ZMod k)+1-2=((1+prev.val:ℕ):ZMod k)
          rw [inc,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
          ring
        rw [eq] at hC
        exact detect f oldLeft oldRight prev e (Or.inl inc) hC hA
  funext j
  obtain ⟨u|e,rfl⟩ := E.surjective j
  · rw [initial,zeroValue,← flast,congrFun killed last,Pi.zero_apply,neg_zero]
    rfl
  · exact congrFun killed e

end CriticalSquareFlows

namespace CriticalSquareFlows

theorem chord_balances {k : ℕ} [NeZero k] (hk : 5≤k)
    (A B C : ZMod k→ℂ)
    (first : A 0+C 0=0) (second : A 1+C 1=0) (duplicate : B 0+B 1=0)
    (ordinary : ∀ j,j≠0 → j≠1 → A j+B j+C j=0)
    (color : ∀ j,A j+B (j-1)+C (j-2)=0)
    (middle : (∑ j,B j)=B 1) (bottom : (∑ j,C j)+B 1=0) :
    (∀ j,j≠1 → A j=C (j-1)) ∧ A 1= -C 1 ∧ C 0= -C (-1) ∧ B 1= -C 1+C (-1) := by
  classical
  have : Fact (1<k) := ⟨by omega⟩
  let D := B 1
  let E (j : ZMod k) := if j=1 then D else 0
  let Z (j : ZMod k) := if j=0 then D else 0
  have cols (j : ZMod k) : A j+B j+C j=E j-Z j := by
    by_cases zero : j=0
    · subst j
      simp only [E,Z,D,zero_ne_one,if_false,if_true,zero_sub]
      linear_combination first+duplicate
    by_cases one : j=1
    · subst j
      simp only [E,Z,D,one_ne_zero,if_false,if_true,sub_zero]
      linear_combination second
    simpa only [E,Z,zero,one,if_false,sub_zero] using ordinary j zero one
  let K (j : ZMod k) := B j+C j+C (j-1)+Z j
  have step (j : ZMod k) : K (j+1)=K j := by
    have c := cols (j+1)
    have w := color (j+1)
    rw [add_sub_cancel_right,show j+1-2=j-1 by ring] at w
    have shift : E (j+1)=Z j := by
      change (if j+1=1 then D else 0)=(if j=0 then D else 0)
      simp
    rw [shift] at c
    dsimp only [K]
    rw [add_sub_cancel_right]
    linear_combination c-w
  have fixed (j : ZMod k) : K j=K 0 := by
    have nat (v : ℕ) : K (v:ZMod k)=K 0 := by
      induction v with
      | zero => simp
      | succ v ih => rw [Nat.cast_succ,step,ih]
    simpa only [ZMod.natCast_zmod_val] using nat j.val
  have sc : (∑ j : ZMod k,C (j-1))=∑ j,C j := (Equiv.subRight (1:ZMod k)).sum_comp C
  have sz : (∑ j,Z j)=D := by simp [Z]
  have sumK : (∑ j,K j)=0 := by
    simp only [K,Finset.sum_add_distrib,sc,sz,middle,D]
    linear_combination 2*bottom
  have kk : K 0=0 := by
    have z : (k:ℂ)*K 0=0 := by
      simpa only [fixed,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] using sumK
    exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne k))
  have allA (j : ZMod k) : A j=C (j-1)+E j := by
    have z := (fixed j).trans kk
    dsimp only [K] at z
    linear_combination cols j-z
  have regular (j : ZMod k) (one : j≠1) : A j=C (j-1) := by simpa only [E,if_neg one,add_zero] using allA j
  have left : A 1= -C 1 := eq_neg_of_add_eq_zero_left second
  have initial : C 0= -C (-1) := by
    have z := regular 0 zero_ne_one
    rw [zero_sub] at z
    linear_combination first-z
  refine ⟨regular,left,initial,?_⟩
  have z := allA 1
  simp only [sub_self,E,if_true,D] at z
  linear_combination left-initial-z

end CriticalSquareFlows

namespace CriticalSquareFlows

private theorem sum_of_supported {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    (put : E↪A) (f : A→ℂ) (outside : ∀ x,x∉Finset.univ.map put → f x=0) :
    (∑ x,f x)=∑ z,f (put z) := by
  calc
    _=∑ x ∈ Finset.univ.map put,f x := (Finset.sum_subset (Finset.subset_univ _)
      (fun x _ => outside x)).symm
    _=_ := Finset.sum_map ..

theorem chord_graph_of_profile {k a b : ℕ} [NeZero k] (hk : 5≤k)
    (center : Fin b) (L : ZMod k→Fin a) (R : ZMod k→Fin b)
    (detect : ∀ A C : ZMod k→ℂ,∀ D : ℂ,
      (∀ j,j≠1 → A j=C (j-1)) → A 1= -C 1 → C 0= -C (-1) → D= -C 1+C (-1) →
      (∀ i,(∑ j,if L j=i then A j else 0)=0) →
      (∀ i,(∑ j,if R j=i then C j else 0)+(if center=i then D else 0)=0) →
      ∀ s : ZMod k,A s=0 → C (s-2)=0 → C=0) :
    let I := Fin a ⊕ (Unit ⊕ Fin b)
    let J := ZMod k ⊕ Unit
    ∃ edge : I×J→Bool, ∃ l : I→ZMod k, ∃ r : J→ZMod k,
    Fintype.card {ij // edge ij=true}=3*k ∧
    ∀ s : ZMod k,∀ w : I×J→ℂ, (∀ ij,¬edge ij=true → w ij=0) →
      (∀ i,(∑ j,w (i,j))=0) → (∀ j,(∑ i,w (i,j))=0) →
      (∀ c : ZMod k,(∑ ij,if l ij.1+r ij.2=c then w ij else 0)=0) →
      (∀ ij,l ij.1+r ij.2=s → w ij=0) → w=0 := by
  classical
  dsimp only
  have : Fact (1<k) := ⟨by omega⟩
  let low (j : ZMod k) : (Fin a ⊕ (Unit ⊕ Fin b)) := .inl (L j)
  let mid : (Fin a ⊕ (Unit ⊕ Fin b)) := .inr (.inl ())
  let high (j : ZMod k) : (Fin a ⊕ (Unit ⊕ Fin b)) := .inr (.inr (R j))
  let hub : (Fin a ⊕ (Unit ⊕ Fin b)) := .inr (.inr center)
  let dup : (ZMod k ⊕ Unit) := .inr ()
  let base (j : ZMod k) : (ZMod k ⊕ Unit) := .inl j
  let eA (j : ZMod k) : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit) := (low j,base j)
  let eB (j : ZMod k) : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit) := ((if j=1 then hub else mid),(if j=0 ∨ j=1 then dup else base j))
  let eC (j : ZMod k) : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit) := (high j,base j)
  let put (p : Fin 3 × ZMod k) : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit) := ![eA p.2,eB p.2,eC p.2] p.1
  let kind : (Fin a ⊕ (Unit ⊕ Fin b))→Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  let get (ij : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit)) : Fin 3 × ZMod k :=
    ij.2.elim (fun j => (kind ij.1,j)) (fun _ => (1,if kind ij.1=1 then 0 else 1))
  have recover (p : Fin 3 × ZMod k) : get (put p)=p := by
    obtain ⟨u,j⟩ := p
    fin_cases u
    · rfl
    · by_cases one : j=1
      · subst j
        simp [put,eB,get,kind,dup,hub]
      · by_cases zero : j=0
        · subst j
          simp [put,eB,get,kind,dup,mid,zero_ne_one]
        · simp [put,eB,get,kind,base,mid,zero,one]
    · rfl
  let emb : (Fin 3 × ZMod k) ↪ (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit) := ⟨put,fun _ _ h => (recover _).symm.trans ((congrArg get h).trans (recover _))⟩
  let active := Finset.univ.map emb
  let edge (p : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit)) := decide (p∈active)
  let l : (Fin a ⊕ (Unit ⊕ Fin b))→ZMod k := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  let r : (ZMod k ⊕ Unit)→ZMod k := Sum.elim id (fun _ => 0)
  refine ⟨edge,l,r,?_,?_⟩
  · have conv : {p // edge p=true} ≃ (↥active : Type) :=
      Equiv.subtypeEquivRight (fun _ => decide_eq_true_iff)
    rw [Fintype.card_congr conv,Fintype.card_coe,Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  · intro s w off rows cols colors black
    let A (j : ZMod k) := w (eA j)
    let B (j : ZMod k) := w (eB j)
    let C (j : ZMod k) := w (eC j)
    have test {U : Type} [DecidableEq U] (f : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit)→U) (z : U) :
        (∑ ij,if f ij=z then w ij else 0)=
        (∑ j,if f (eA j)=z then A j else 0)+(∑ j,if f (eB j)=z then B j else 0)+
          (∑ j,if f (eC j)=z then C j else 0) := by
      let gated (ij : (Fin a ⊕ (Unit ⊕ Fin b))×(ZMod k ⊕ Unit)) : ℂ := if f ij=z then w ij else 0
      have h := sum_of_supported emb gated (fun ij hx => by
        have wz : w ij=0 := off ij (by simpa only [edge,decide_eq_true_eq] using hx)
        simp [gated,wz])
      change (∑ p,gated p)=∑ u : Fin 3 × ZMod k,gated (put u) at h
      conv_rhs at h => rw [Fintype.sum_prod_type]
      change (∑ p,gated p)=_
      rw [h]
      simp [gated,put,A,B,C,Fin.sum_univ_succ,add_assoc]
      rfl'
    have lr (i : (Fin a ⊕ (Unit ⊕ Fin b))) :
        (∑ j,if (eA j).1=i then A j else 0)+(∑ j,if (eB j).1=i then B j else 0)+
          (∑ j,if (eC j).1=i then C j else 0)=0 := by
      apply (test Prod.fst i).symm.trans
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simpa using rows i
    have cl (j : (ZMod k ⊕ Unit)) :
        (∑ q,if (eA q).2=j then A q else 0)+(∑ q,if (eB q).2=j then B q else 0)+
          (∑ q,if (eC q).2=j then C q else 0)=0 := by
      apply (test Prod.snd j).symm.trans
      rw [Fintype.sum_prod_type]
      simpa using cols j
    have baseB (j q : ZMod k) :
        (if (eB q).2=base j then B q else 0) =
        (if q=j then (if j=0 ∨ j=1 then 0 else B j) else 0) := by
      by_cases eq : q=j
      · subst q
        by_cases cut : j=0 ∨ j=1 <;> simp [eB,base,dup,cut]
      · by_cases cut : q=0 ∨ q=1 <;> simp [eB,base,dup,cut,eq]
    have columns (j : ZMod k) : A j+(if j=0 ∨ j=1 then 0 else B j)+C j=0 := by
      have h := cl (base j)
      simp only [baseB] at h
      simpa [eA,eC,base] using h
    have first : A 0+C 0=0 := by simpa using columns 0
    have second : A 1+C 1=0 := by simpa using columns 1
    have plain (j : ZMod k) (z : j≠0) (o : j≠1) : A j+B j+C j=0 := by simpa [z,o] using columns j
    have dupB (j : ZMod k) : (if (eB j).2=dup then B j else 0)=
        (if j=0 then B 0 else 0)+(if j=1 then B 1 else 0) := by
      by_cases zero : j=0
      · subst j
        simp [eB,dup,zero_ne_one]
      by_cases one : j=1
      · subst j
        simp [eB,dup,one_ne_zero]
      · simp [eB,dup,base,zero,one]
    have dupEq : B 0+B 1=0 := by
      have h := cl dup
      simp only [dupB,Finset.sum_add_distrib] at h
      simpa [eA,eC,base,dup] using h
    have leftZero (i : Fin a) : (∑ j,if L j=i then A j else 0)=0 := by
      have other (j : ZMod k) : (eB j).1≠(.inl i : (Fin a ⊕ (Unit ⊕ Fin b))) := by
        change (if j=1 then hub else mid)≠_
        split <;> exact Sum.inr_ne_inl
      have h := lr (Sum.inl i)
      simpa [eA,eC,low,high,other] using h
    have central (j : ZMod k) : (if (eB j).1=mid then B j else 0)=B j-(if j=1 then B 1 else 0) := by
      by_cases one : j=1
      · subst j
        simp [eB,hub,mid]
      · simp [eB,one]
    have midSum : (∑ j,B j)=B 1 := by
      have h := lr mid
      simp only [central,Finset.sum_sub_distrib] at h
      simpa [eA,eC,low,high,mid,sub_eq_zero] using h
    have midRight (j : ZMod k) (i : Fin b) :
        (if (eB j).1=(.inr (.inr i) : (Fin a ⊕ (Unit ⊕ Fin b))) then B j else 0)=
        (if j=1 then (if center=i then B 1 else 0) else 0) := by
      by_cases one : j=1
      · subst j
        by_cases own : center=i <;> simp [eB,hub,own]
      · simp [eB,mid,one]
    have rightZero (i : Fin b) : (∑ j,if R j=i then C j else 0)+(if center=i then B 1 else 0)=0 := by
      have h := lr (Sum.inr (Sum.inr i))
      simp only [midRight] at h
      simpa [eA,eC,low,high,add_comm] using h
    have bottom : (∑ j,C j)+B 1=0 := by
      have h : (∑ i : Fin b,((∑ j,if R j=i then C j else 0)+(if center=i then B 1 else 0)))=0 := by
        simp only [rightZero,Finset.sum_const_zero]
      rw [Finset.sum_add_distrib,Finset.sum_comm] at h
      simpa using h
    have aColor (j : ZMod k) : l (eA j).1+r (eA j).2=j := by change 0+j=j;rw [zero_add]
    have cColor (j : ZMod k) : l (eC j).1+r (eC j).2=2+j := rfl
    have bColor (j : ZMod k) : l (eB j).1+r (eB j).2=1+j := by
      by_cases one : j=1
      · subst j
        change l (if (1:ZMod k)=1 then hub else mid)+r (if (1:ZMod k)=0 ∨ 1=1 then dup else base 1)=1+1
        simp [l,r,hub,dup]
        ring
      · by_cases zero : j=0
        · subst j
          simp [eB,l,r,mid,dup,zero_ne_one]
        · simp [eB,l,r,mid,base,zero,one]
    have select (d c : ZMod k) (F : ZMod k→ℂ) : (∑ j,if d+j=c then F j else 0)=F (c-d) := by
      have iff (j : ZMod k) : d+j=c ↔ j=c-d := by rw [eq_sub_iff_add_eq,add_comm j d]
      simp [iff]
    have moment (c : ZMod k) : A c+B (c-1)+C (c-2)=0 := by
      have eq := (test (fun ij => l ij.1+r ij.2) c).symm.trans (colors c)
      simpa only [aColor,bColor,cColor,select,Finset.sum_ite_eq',Finset.mem_univ,if_true] using eq
    have atA : A s=0 := black (eA s) (aColor s)
    have atC : C (s-2)=0 := black (eC (s-2)) (by rw [cColor];ring)
    obtain ⟨equal,one,zero,diff⟩ := chord_balances hk A B C first second dupEq plain moment midSum bottom
    have cZero := detect A C (B 1) equal one zero diff leftZero rightZero s atA atC
    have aZero (j : ZMod k) : A j=0 := by
      by_cases same : j=1
      · simp only [same,one,cZero,Pi.zero_apply,neg_zero]
      · simp only [equal j same,cZero,Pi.zero_apply]
    have bZero (j : ZMod k) : B j=0 := by
      have d0 : B 1=0 := by simpa only [cZero,Pi.zero_apply,neg_zero,zero_add] using diff
      by_cases o : j=1
      · simpa only [o] using d0
      by_cases z : j=0
      · simpa only [z,d0,add_zero] using dupEq
      · simpa only [aZero,cZero,Pi.zero_apply,zero_add,add_zero] using plain j z o
    funext ij
    by_cases inRange : ij∈active
    · obtain ⟨⟨q,j⟩,_,rfl⟩ := Finset.mem_map.mp inRange
      fin_cases q
      · exact aZero j
      · exact bZero j
      · exact congrFun cZero j
    · exact off ij (by simpa only [edge,decide_eq_true_eq] using inRange)

end CriticalSquareFlows

namespace CriticalSquareFlows

theorem rectangular_chord_graph {k : ℕ} [NeZero k] (hk : 5≤k) (flow : (∃ a b : ℕ, a+b+1=(k-1) ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin (k-1)→Fin a, ∃ right : Fin (k-1)→Fin b,
    ∀ f : Fin (k-1)→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin (k-1),(j.val=i.val+1 ∨ (i.val+1=(k-1) ∧ j.val=0)) →
       f i=0 → f j=0 → f=0)) :
    ∃ a b : ℕ, a+b+1=k-1 ∧
      ∃ edge : ((Fin a ⊕ (Unit ⊕ Fin b)) × (ZMod k ⊕ Unit))→Bool,
      ∃ l : (Fin a ⊕ (Unit ⊕ Fin b))→ZMod k, ∃ r : (ZMod k ⊕ Unit)→ZMod k,
      Fintype.card {ij // edge ij=true}=3*k ∧
      ∀ s : ZMod k,∀ w : (Fin a ⊕ (Unit ⊕ Fin b)) × (ZMod k ⊕ Unit)→ℂ,
        (∀ ij,¬edge ij=true → w ij=0) → (∀ i,(∑ j,w (i,j))=0) → (∀ j,(∑ i,w (i,j))=0) →
        (∀ c : ZMod k,(∑ ij,if l ij.1+r ij.2=c then w ij else 0)=0) →
        (∀ ij,l ij.1+r ij.2=s → w ij=0) → w=0 := by
  obtain ⟨a,b,count,center,L,R,detect⟩ := chord_profile_detector hk flow
  exact ⟨a,b,count,chord_graph_of_profile hk center L R detect⟩

theorem chord_marked_batch {k r : ℕ} (hk : 5≤k) (level : r+1=(k-2)*k) (flow : (∃ a b : ℕ, a+b+1=(k-1) ∧ ∃ source sink : Fin a, ∃ _ : Fin b,
    ∃ left : Fin (k-1)→Fin a, ∃ right : Fin (k-1)→Fin b,
    ∀ f : Fin (k-1)→ℂ,
    (∀ i,(∑ j,if j.val=0 then (if source=i then f j else 0)-(if sink=i then f j else 0)
        else if left j=i then f j else 0)=0) →
    (∀ i,(∑ j,if j.val≠0 ∧ right j=i then f j else 0)=0) →
    ∀ i j : Fin (k-1),(j.val=i.val+1 ∨ (i.val+1=(k-1) ∧ j.val=0)) →
       f i=0 → f j=0 → f=0)) :
    ∃ first : Fin k ↪ Fin r, ∃ x : Fin r→Fin (k-1)→ℂ, ∃ y : Fin r→Fin (k+1)→ℂ,
    ∀ F : Fin k→Fin (k-1) × Fin (k+1)→ℂ,
      (∀ t s, (∑ ij,(x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j,y (first t) j*F t (i,j))=0) →
      (∀ t j, (∑ i,x (first t) i*F t (i,j))=0) →
      (∑ t,F t)=0 → F=0 := by
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨a,b,vertices,edge,l,q,edges,fiber⟩ := rectangular_chord_graph hk flow
  let I := Fin a ⊕ (Unit ⊕ Fin b)
  let J := ZMod k ⊕ Unit
  let P := {ij : I×J // ¬edge ij=true} ⊕ ZMod k
  have ca : Fintype.card I=k-1 := by simp [I];omega
  have cb : Fintype.card J=k+1 := by simp [J,ZMod.card]
  have dim : (k-1)*(k+1)=r+2*k := by
    have e1 := congrArg (fun n : ℕ => n*k) (Nat.sub_add_cancel (by omega : 2≤k))
    have e2 := congrArg (fun n : ℕ => n*(k+1)) (Nat.sub_add_cancel (by omega : 1≤k))
    nlinarith only [e1,e2,level]
  have room := Nat.mul_le_mul_right k (show 3≤k-2 by omega)
  have edges' : Fintype.card {ij : I×J // edge ij=true}=3*k := edges
  have cp : Fintype.card P=r := by
    simp only [P,Fintype.card_sum,Fintype.card_subtype_compl,Fintype.card_prod,ca,cb,ZMod.card,edges',dim]
    omega
  let ea : I ≃ Fin (k-1) := Fintype.equivFinOfCardEq ca
  let eb : J ≃ Fin (k+1) := Fintype.equivFinOfCardEq cb
  let ep : P ≃ Fin r := Fintype.equivFinOfCardEq cp
  let first : ZMod k ↪ P := Function.Embedding.inr
  exact transport_marked ea eb ep (ZMod.finEquiv k).toEquiv first
    (CriticalLastSlice.TwoPlanes.batch_of_character_fibers (fun ij => edge ij=true) l q fiber)

theorem all_chord_marked_batches {k r : ℕ} (hk : 5≤k) (level : r+1=(k-2)*k) :
    ∃ first : Fin k ↪ Fin r, ∃ x : Fin r→Fin (k-1)→ℂ, ∃ y : Fin r→Fin (k+1)→ℂ,
    ∀ F : Fin k→Fin (k-1) × Fin (k+1)→ℂ,
      (∀ t s, (∑ ij,(x s ij.1*y s ij.2)*F t ij)=0) →
      (∀ t i, (∑ j,y (first t) j*F t (i,j))=0) →
      (∀ t j, (∑ i,x (first t) i*F t (i,j))=0) →
      (∑ t,F t)=0 → F=0 :=
  chord_marked_batch hk level (all_chords (k-1) (by omega))

end CriticalSquareFlows

namespace CriticalExtreme

private lemma line0 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l1 : H (1,0)=0)
    (l2 : H (2,0)=0)
    (l3 : H (3,0)=0)
    (c1 : H (0,1)=0)
    (c2 : H (0,2)=0)
    (c3 : H (0,3)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0]] i j : ℂ)*H (2,1) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (2,1)
    linear_combination p0
  · change H (0,1)=(0 : ℂ)*H (2,1)
    linear_combination c1
  · change H (0,2)=(0 : ℂ)*H (2,1)
    linear_combination c2
  · change H (0,3)=(0 : ℂ)*H (2,1)
    linear_combination c3
  · change H (1,0)=(0 : ℂ)*H (2,1)
    linear_combination l1
  · change H (1,1)=(0 : ℂ)*H (2,1)
    linear_combination p1
  · change H (1,2)=(0 : ℂ)*H (2,1)
    linear_combination p0 - p2 + p3 + p7 - p8 - l1 - l2 + c2 + c3
  · change H (1,3)=(0 : ℂ)*H (2,1)
    linear_combination -2*p0 - p1 + p2 - p3 + p6 - p7 + p8 + l2 - c1 - 2*c2 - 2*c3
  · change H (2,0)=(0 : ℂ)*H (2,1)
    linear_combination l2
  · change H (2,1)=(1 : ℂ)*H (2,1)
    ring
  · change H (2,2)=(0 : ℂ)*H (2,1)
    linear_combination p2
  · change H (2,3)=(0 : ℂ)*H (2,1)
    linear_combination -p2 + p5 - c2 - c3
  · change H (3,0)=(0 : ℂ)*H (2,1)
    linear_combination l3
  · change H (3,1)=(0 : ℂ)*H (2,1)
    linear_combination -p1 + p2 - p3 + p4 + l1 + l2 + l3
  · change H (3,2)=(0 : ℂ)*H (2,1)
    linear_combination -p0 - p7 + p8 - l3 - c2 - c3
  · change H (3,3)=(0 : ℂ)*H (2,1)
    linear_combination p7

private lemma line1 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l0 : H (0,1)=0)
    (l2 : H (2,1)=0)
    (l3 : H (3,1)=0)
    (c0 : H (1,0)=0)
    (c2 : H (1,2)=0)
    (c3 : H (1,3)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]] i j : ℂ)*H (0,3) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (0,3)
    linear_combination p0
  · change H (0,1)=(0 : ℂ)*H (0,3)
    linear_combination l0
  · change H (0,2)=(-1 : ℂ)*H (0,3)
    linear_combination -p0 - p1 + p6 - l0 - c0 - c2 - c3
  · change H (0,3)=(1 : ℂ)*H (0,3)
    ring
  · change H (1,0)=(0 : ℂ)*H (0,3)
    linear_combination c0
  · change H (1,1)=(0 : ℂ)*H (0,3)
    linear_combination p1
  · change H (1,2)=(0 : ℂ)*H (0,3)
    linear_combination c2
  · change H (1,3)=(0 : ℂ)*H (0,3)
    linear_combination c3
  · change H (2,0)=(0 : ℂ)*H (0,3)
    linear_combination -p1 - p2 + p3 + p6 + p7 - p8 - l0 - 2*c0 - 2*c2 - c3
  · change H (2,1)=(0 : ℂ)*H (0,3)
    linear_combination l2
  · change H (2,2)=(0 : ℂ)*H (0,3)
    linear_combination p2
  · change H (2,3)=(0 : ℂ)*H (0,3)
    linear_combination p0 + p1 - p2 + p5 - p6 + l0 + c0 + c2 + c3
  · change H (3,0)=(0 : ℂ)*H (0,3)
    linear_combination 2*p1 - p4 - p6 - p7 + p8 + l0 + l3 + c0 + 2*c2 + c3
  · change H (3,1)=(0 : ℂ)*H (0,3)
    linear_combination l3
  · change H (3,2)=(0 : ℂ)*H (0,3)
    linear_combination -p1 + p4 - l3 - c2
  · change H (3,3)=(0 : ℂ)*H (0,3)
    linear_combination p7

private lemma line2 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l0 : H (0,2)=0)
    (l1 : H (1,2)=0)
    (l3 : H (3,2)=0)
    (c0 : H (2,0)=0)
    (c1 : H (2,1)=0)
    (c3 : H (2,3)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,-1,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0]] i j : ℂ)*H (1,3) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (1,3)
    linear_combination p0
  · change H (0,1)=(-1 : ℂ)*H (1,3)
    linear_combination -2*p0 - p1 + 3*p2 - p3 - 2*p5 + p6 - p7 + p8 + c0 + 2*c3
  · change H (0,2)=(0 : ℂ)*H (1,3)
    linear_combination l0
  · change H (0,3)=(0 : ℂ)*H (1,3)
    linear_combination -p2 + p5 - l0 - c3
  · change H (1,0)=(0 : ℂ)*H (1,3)
    linear_combination p0 - 2*p2 + p3 + p5 + p7 - p8 - l1 - c0 - c3
  · change H (1,1)=(0 : ℂ)*H (1,3)
    linear_combination p1
  · change H (1,2)=(0 : ℂ)*H (1,3)
    linear_combination l1
  · change H (1,3)=(1 : ℂ)*H (1,3)
    ring
  · change H (2,0)=(0 : ℂ)*H (1,3)
    linear_combination c0
  · change H (2,1)=(0 : ℂ)*H (1,3)
    linear_combination c1
  · change H (2,2)=(0 : ℂ)*H (1,3)
    linear_combination p2
  · change H (2,3)=(0 : ℂ)*H (1,3)
    linear_combination c3
  · change H (3,0)=(0 : ℂ)*H (1,3)
    linear_combination -p0 + p2 - p5 - p7 + p8 - l3 + c3
  · change H (3,1)=(0 : ℂ)*H (1,3)
    linear_combination -p1 + p4 - l1 - l3
  · change H (3,2)=(0 : ℂ)*H (1,3)
    linear_combination l3
  · change H (3,3)=(0 : ℂ)*H (1,3)
    linear_combination p7

private lemma line3 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l0 : H (0,0) + H (0,2)=0)
    (l1 : H (1,0) + H (1,2)=0)
    (l3 : H (3,0) + H (3,2)=0)
    (c0 : H (1,0) + H (2,0) + H (3,0)=0)
    (c1 : H (1,1) + H (2,1) + H (3,1)=0)
    (c3 : H (1,3) + H (2,3) + H (3,3)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,0,0,0],![1,0,-1,0],![0,0,0,0],![-1,0,1,0]] i j : ℂ)*H (3,2) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (3,2)
    linear_combination p0
  · change H (0,1)=(0 : ℂ)*H (3,2)
    linear_combination p0 - p1 - p2 + p5 + p6 + 3*p7 - 2*p8 - l1 + 2*l3 - c3
  · change H (0,2)=(0 : ℂ)*H (3,2)
    linear_combination -p0 + l0
  · change H (0,3)=(0 : ℂ)*H (3,2)
    linear_combination -p7 + p8 - l0 - l3
  · change H (1,0)=(1 : ℂ)*H (3,2)
    linear_combination p2 - p3 + l1 + c0
  · change H (1,1)=(0 : ℂ)*H (3,2)
    linear_combination p1
  · change H (1,2)=(-1 : ℂ)*H (3,2)
    linear_combination -p2 + p3 - c0
  · change H (1,3)=(0 : ℂ)*H (3,2)
    linear_combination -p0 + p2 - p5 - 2*p7 + p8 - l3 + c3
  · change H (2,0)=(0 : ℂ)*H (3,2)
    linear_combination -p2 + p3 - l1 - l3
  · change H (2,1)=(0 : ℂ)*H (3,2)
    linear_combination -p2 + p3 - p4 - c0 + c1
  · change H (2,2)=(0 : ℂ)*H (3,2)
    linear_combination p2
  · change H (2,3)=(0 : ℂ)*H (3,2)
    linear_combination p0 - p2 + p5 + p7 - p8 + l3
  · change H (3,0)=(-1 : ℂ)*H (3,2)
    linear_combination l3
  · change H (3,1)=(0 : ℂ)*H (3,2)
    linear_combination -p1 + p2 - p3 + p4 + c0
  · change H (3,2)=(1 : ℂ)*H (3,2)
    ring
  · change H (3,3)=(0 : ℂ)*H (3,2)
    linear_combination p7

private lemma line4 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l0 : H (0,1) + H (0,2)=0)
    (l2 : H (2,1) + H (2,2)=0)
    (l3 : H (3,1) + H (3,2)=0)
    (c0 : H (1,0) + H (3,0)=0)
    (c1 : H (1,1) + H (3,1)=0)
    (c3 : H (1,3) + H (3,3)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,2,-2,1],![-1,0,0,0],![0,0,0,1],![1,0,0,0]] i j : ℂ)*H (3,0) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (3,0)
    linear_combination p0
  · change H (0,1)=(2 : ℂ)*H (3,0)
    linear_combination p1 - p4 + p6 + 2*p7 - p8 + 2*l3 - c0 - c1 - c3
  · change H (0,2)=(-2 : ℂ)*H (3,0)
    linear_combination -p1 + p4 - p6 - 2*p7 + p8 + l0 - 2*l3 + c0 + c1 + c3
  · change H (0,3)=(1 : ℂ)*H (3,0)
    linear_combination -p0 - p4 + p6 + p7 - l0 + l3 - c0 - c3
  · change H (1,0)=(-1 : ℂ)*H (3,0)
    linear_combination c0
  · change H (1,1)=(0 : ℂ)*H (3,0)
    linear_combination p1
  · change H (1,2)=(0 : ℂ)*H (3,0)
    linear_combination -p1 + p4 - l3
  · change H (1,3)=(0 : ℂ)*H (3,0)
    linear_combination -p7 + c3
  · change H (2,0)=(0 : ℂ)*H (3,0)
    linear_combination -p2 + p3 - p4 - c0 + c1
  · change H (2,1)=(0 : ℂ)*H (3,0)
    linear_combination -p2 + l2
  · change H (2,2)=(0 : ℂ)*H (3,0)
    linear_combination p2
  · change H (2,3)=(1 : ℂ)*H (3,0)
    linear_combination p0 + p1 - p2 + p5 + p7 - p8 + l3 - c1
  · change H (3,0)=(1 : ℂ)*H (3,0)
    ring
  · change H (3,1)=(0 : ℂ)*H (3,0)
    linear_combination -p1 + c1
  · change H (3,2)=(0 : ℂ)*H (3,0)
    linear_combination p1 + l3 - c1
  · change H (3,3)=(0 : ℂ)*H (3,0)
    linear_combination p7

private lemma line5 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l1 : H (1,2) + H (1,3)=0)
    (l2 : H (2,2) + H (2,3)=0)
    (l3 : H (3,2) + H (3,3)=0)
    (c0 : H (0,0) + H (2,0)=0)
    (c1 : H (0,1) + H (2,1)=0)
    (c2 : H (0,2) + H (2,2)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,-1,0,0],![1,0,-1,1],![0,1,0,0],![0,1,0,0]] i j : ℂ)*H (3,1) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (3,1)
    linear_combination p0
  · change H (0,1)=(-1 : ℂ)*H (3,1)
    linear_combination -3*p0 - 2*p1 + p2 - p3 + p4 - 2*p5 + p6 + p8 - l1 + 2*l2 - l3 + c0
  · change H (0,2)=(0 : ℂ)*H (3,1)
    linear_combination -p2 + c2
  · change H (0,3)=(0 : ℂ)*H (3,1)
    linear_combination p2 + p5 - l2 - c2
  · change H (1,0)=(1 : ℂ)*H (3,1)
    linear_combination 2*p0 + p1 - p2 + p3 - p4 + p5 - p8 - l2 + l3 - c0
  · change H (1,1)=(0 : ℂ)*H (3,1)
    linear_combination p1
  · change H (1,2)=(-1 : ℂ)*H (3,1)
    linear_combination -p1 + p4 + p7 - l3
  · change H (1,3)=(1 : ℂ)*H (3,1)
    linear_combination p1 - p4 - p7 + l1 + l3
  · change H (2,0)=(0 : ℂ)*H (3,1)
    linear_combination -p0 + c0
  · change H (2,1)=(1 : ℂ)*H (3,1)
    linear_combination 3*p0 + 2*p1 - p2 + p3 - p4 + 2*p5 - p6 - p8 + l1 - 2*l2 + l3 - c0 + c1
  · change H (2,2)=(0 : ℂ)*H (3,1)
    linear_combination p2
  · change H (2,3)=(0 : ℂ)*H (3,1)
    linear_combination -p2 + l2
  · change H (3,0)=(0 : ℂ)*H (3,1)
    linear_combination -p0 - p5 + p8 + l2 - l3
  · change H (3,1)=(1 : ℂ)*H (3,1)
    ring
  · change H (3,2)=(0 : ℂ)*H (3,1)
    linear_combination -p7 + l3
  · change H (3,3)=(0 : ℂ)*H (3,1)
    linear_combination p7

private lemma line6 (H : Fin 4 × Fin 4 → ℂ)
    (p0 : H (0,0)=0)
    (p1 : H (1,1)=0)
    (p2 : H (2,2)=0)
    (p3 : H (1,0) + H (1,2) + H (2,0) + H (2,2) + H (3,0) + H (3,2)=0)
    (p4 : H (1,1) + H (1,2) + H (3,1) + H (3,2)=0)
    (p5 : H (0,2) + H (0,3) + H (2,2) + H (2,3)=0)
    (p6 : H (0,0) + H (0,1) + H (0,2) + H (0,3) + H (1,0) + H (1,1) + H (1,2) + H (1,3)=0)
    (p7 : H (3,3)=0)
    (p8 : H (0,0) + H (0,2) + H (0,3) + H (3,0) + H (3,2) + H (3,3)=0)
    (l0 : H (0,0) + H (0,1) + H (0,2) + H (0,3)=0)
    (l2 : H (2,0) + H (2,1) + H (2,2) + H (2,3)=0)
    (l3 : H (3,0) + H (3,1) + H (3,2) + H (3,3)=0)
    (c0 : H (0,0) + H (1,0)=0)
    (c1 : H (0,1) + H (1,1)=0)
    (c2 : H (0,2) + H (1,2)=0) :
    ∀ i j : Fin 4, H (i,j)=(![![0,0,1,-1],![0,0,-1,1],![1,-1,0,0],![-1,0,1,0]] i j : ℂ)*H (3,2) := by
  intro i j
  fin_cases i <;> fin_cases j
  · change H (0,0)=(0 : ℂ)*H (3,2)
    linear_combination p0
  · change H (0,1)=(0 : ℂ)*H (3,2)
    linear_combination -p1 + c1
  · change H (0,2)=(1 : ℂ)*H (3,2)
    linear_combination 2*p1 - p4 - p8 + l0 + l3 - c1 + c2
  · change H (0,3)=(-1 : ℂ)*H (3,2)
    linear_combination -p0 - p1 + p4 + p8 - l3 - c2
  · change H (1,0)=(0 : ℂ)*H (3,2)
    linear_combination -p0 + c0
  · change H (1,1)=(0 : ℂ)*H (3,2)
    linear_combination p1
  · change H (1,2)=(-1 : ℂ)*H (3,2)
    linear_combination -2*p1 + p4 + p8 - l0 - l3 + c1
  · change H (1,3)=(1 : ℂ)*H (3,2)
    linear_combination p0 + p1 - p4 + p6 - p8 + l3 - c0 - c1
  · change H (2,0)=(1 : ℂ)*H (3,2)
    linear_combination p0 + 3*p1 - p2 + p3 - p4 + p7 - 2*p8 + 2*l0 + l3 - c0 - 2*c1
  · change H (2,1)=(-1 : ℂ)*H (3,2)
    linear_combination -2*p0 - 2*p1 + p2 - p3 + p4 - p5 - p7 + 2*p8 - l0 + l2 - l3 + c0 + c1
  · change H (2,2)=(0 : ℂ)*H (3,2)
    linear_combination p2
  · change H (2,3)=(0 : ℂ)*H (3,2)
    linear_combination p0 - p1 - p2 + p5 - l0 + c1
  · change H (3,0)=(-1 : ℂ)*H (3,2)
    linear_combination -p1 - p7 + p8 - l0 + c1
  · change H (3,1)=(0 : ℂ)*H (3,2)
    linear_combination p1 - p8 + l0 + l3 - c1
  · change H (3,2)=(1 : ℂ)*H (3,2)
    ring
  · change H (3,3)=(0 : ℂ)*H (3,2)
    linear_combination p7

lemma four_square_marked :
    ∃ first : Fin 7 ↪ Fin 9, ∃ x : Fin 9 → Fin 4 → ℂ, ∃ y : Fin 9 → Fin 4 → ℂ,
    (∀ H : Fin 7 → Fin 4 × Fin 4 → ℂ,
      (∀ t s, (∑ ij : Fin 4 × Fin 4, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
      (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
    (∀ t, x (first t)≠0) ∧ (∀ i j, i≠j → ∀ c : ℂ, x (first i)≠c • x (first j)) := by
  let first : Fin 7 ↪ Fin 9 := Fin.castLEEmb (by decide)
  let X : Fin 9 → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,1,1,1],![0,1,0,1],![1,0,1,0],![1,1,0,0],![0,0,0,1],![1,0,0,1]]
  let Y : Fin 9 → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![1,0,1,0],![0,1,1,0],![0,0,1,1],![1,1,1,1],![0,0,0,1],![1,0,1,1]]
  let x (t : Fin 9) (i : Fin 4) := (X t i : ℂ)
  let y (t : Fin 9) (j : Fin 4) := (Y t j : ℂ)
  refine ⟨first,x,y,?_,?_,?_⟩
  · intro H outer row col total
    have p0 (t : Fin 7) : H t (0,0)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 0
    have p1 (t : Fin 7) : H t (1,1)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 1
    have p2 (t : Fin 7) : H t (2,2)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 2
    have p3 (t : Fin 7) : H t (1,0) + H t (1,2) + H t (2,0) + H t (2,2) + H t (3,0) + H t (3,2)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 3
    have p4 (t : Fin 7) : H t (1,1) + H t (1,2) + H t (3,1) + H t (3,2)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 4
    have p5 (t : Fin 7) : H t (0,2) + H t (0,3) + H t (2,2) + H t (2,3)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 5
    have p6 (t : Fin 7) : H t (0,0) + H t (0,1) + H t (0,2) + H t (0,3) + H t (1,0) + H t (1,1) + H t (1,2) + H t (1,3)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 6
    have p7 (t : Fin 7) : H t (3,3)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 7
    have p8 (t : Fin 7) : H t (0,0) + H t (0,2) + H t (0,3) + H t (3,0) + H t (3,2) + H t (3,3)=0 := by
      simpa [x,y,X,Y,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using outer t 8
    have l1_0 : H 0 (1,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 0 1
    have l2_0 : H 0 (2,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 0 2
    have l3_0 : H 0 (3,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 0 3
    have c1_0 : H 0 (0,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 0 1
    have c2_0 : H 0 (0,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 0 2
    have c3_0 : H 0 (0,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 0 3
    have h0 := line0 (H 0) (p0 0) (p1 0) (p2 0) (p3 0) (p4 0) (p5 0) (p6 0) (p7 0) (p8 0) l1_0 l2_0 l3_0 c1_0 c2_0 c3_0
    have l0_1 : H 1 (0,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 1 0
    have l2_1 : H 1 (2,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 1 2
    have l3_1 : H 1 (3,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 1 3
    have c0_1 : H 1 (1,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 1 0
    have c2_1 : H 1 (1,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 1 2
    have c3_1 : H 1 (1,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 1 3
    have h1 := line1 (H 1) (p0 1) (p1 1) (p2 1) (p3 1) (p4 1) (p5 1) (p6 1) (p7 1) (p8 1) l0_1 l2_1 l3_1 c0_1 c2_1 c3_1
    have l0_2 : H 2 (0,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 2 0
    have l1_2 : H 2 (1,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 2 1
    have l3_2 : H 2 (3,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 2 3
    have c0_2 : H 2 (2,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 2 0
    have c1_2 : H 2 (2,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 2 1
    have c3_2 : H 2 (2,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 2 3
    have h2 := line2 (H 2) (p0 2) (p1 2) (p2 2) (p3 2) (p4 2) (p5 2) (p6 2) (p7 2) (p8 2) l0_2 l1_2 l3_2 c0_2 c1_2 c3_2
    have l0_3 : H 3 (0,0) + H 3 (0,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 3 0
    have l1_3 : H 3 (1,0) + H 3 (1,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 3 1
    have l3_3 : H 3 (3,0) + H 3 (3,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 3 3
    have c0_3 : H 3 (1,0) + H 3 (2,0) + H 3 (3,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 3 0
    have c1_3 : H 3 (1,1) + H 3 (2,1) + H 3 (3,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 3 1
    have c3_3 : H 3 (1,3) + H 3 (2,3) + H 3 (3,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 3 3
    have h3 := line3 (H 3) (p0 3) (p1 3) (p2 3) (p3 3) (p4 3) (p5 3) (p6 3) (p7 3) (p8 3) l0_3 l1_3 l3_3 c0_3 c1_3 c3_3
    have l0_4 : H 4 (0,1) + H 4 (0,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 4 0
    have l2_4 : H 4 (2,1) + H 4 (2,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 4 2
    have l3_4 : H 4 (3,1) + H 4 (3,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 4 3
    have c0_4 : H 4 (1,0) + H 4 (3,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 4 0
    have c1_4 : H 4 (1,1) + H 4 (3,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 4 1
    have c3_4 : H 4 (1,3) + H 4 (3,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 4 3
    have h4 := line4 (H 4) (p0 4) (p1 4) (p2 4) (p3 4) (p4 4) (p5 4) (p6 4) (p7 4) (p8 4) l0_4 l2_4 l3_4 c0_4 c1_4 c3_4
    have l1_5 : H 5 (1,2) + H 5 (1,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 5 1
    have l2_5 : H 5 (2,2) + H 5 (2,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 5 2
    have l3_5 : H 5 (3,2) + H 5 (3,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 5 3
    have c0_5 : H 5 (0,0) + H 5 (2,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 5 0
    have c1_5 : H 5 (0,1) + H 5 (2,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 5 1
    have c2_5 : H 5 (0,2) + H 5 (2,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 5 2
    have h5 := line5 (H 5) (p0 5) (p1 5) (p2 5) (p3 5) (p4 5) (p5 5) (p6 5) (p7 5) (p8 5) l1_5 l2_5 l3_5 c0_5 c1_5 c2_5
    have l0_6 : H 6 (0,0) + H 6 (0,1) + H 6 (0,2) + H 6 (0,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 6 0
    have l2_6 : H 6 (2,0) + H 6 (2,1) + H 6 (2,2) + H 6 (2,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 6 2
    have l3_6 : H 6 (3,0) + H 6 (3,1) + H 6 (3,2) + H 6 (3,3)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using row 6 3
    have c0_6 : H 6 (0,0) + H 6 (1,0)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 6 0
    have c1_6 : H 6 (0,1) + H 6 (1,1)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 6 1
    have c2_6 : H 6 (0,2) + H 6 (1,2)=0 := by
      simpa [x,y,X,Y,first,Fin.castLEEmb,Fin.sum_univ_four,Matrix.cons_val_three,add_assoc] using col 6 2
    have h6 := line6 (H 6) (p0 6) (p1 6) (p2 6) (p3 6) (p4 6) (p5 6) (p6 6) (p7 6) (p8 6) l0_6 l2_6 l3_6 c0_6 c1_6 c2_6
    let N : Fin 7 → Fin 4 → Fin 4 → ℂ := ![![![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0]],![![0,0,-1,1],![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,-1,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![1,0,-1,0],![0,0,0,0],![-1,0,1,0]],![![0,2,-2,1],![-1,0,0,0],![0,0,0,1],![1,0,0,0]],![![0,-1,0,0],![1,0,-1,1],![0,1,0,0],![0,1,0,0]],![![0,0,1,-1],![0,0,-1,1],![1,-1,0,0],![-1,0,1,0]]]
    let p : Fin 7 → Fin 4 × Fin 4 := ![(2,1),(0,3),(1,3),(3,2),(3,0),(3,1),(3,2)]
    let scalar (t : Fin 7) := H t (p t)
    have lineValue (t : Fin 7) (i j : Fin 4) : H t (i,j)=N t i j*scalar t := by
      fin_cases t
      · exact h0 i j
      · exact h1 i j
      · exact h2 i j
      · exact h3 i j
      · exact h4 i j
      · exact h5 i j
      · exact h6 i j
    have z1 : -scalar 2 + 2*scalar 4 - scalar 5=0 := by
      have hz := congrFun total (0,1)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have z2 : -scalar 1 - 2*scalar 4 + scalar 6=0 := by
      have hz := congrFun total (0,2)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have z3 : scalar 1 + scalar 4 - scalar 6=0 := by
      have hz := congrFun total (0,3)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have z4 : scalar 3 - scalar 4 + scalar 5=0 := by
      have hz := congrFun total (1,0)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have z6 : -scalar 3 - scalar 5 - scalar 6=0 := by
      have hz := congrFun total (1,2)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have z9 : scalar 0 + scalar 5 - scalar 6=0 := by
      have hz := congrFun total (2,1)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have z12 : -scalar 3 + scalar 4 - scalar 6=0 := by
      have hz := congrFun total (3,0)
      simp only [Finset.sum_apply,Pi.zero_apply,lineValue] at hz
      simpa [N,Fin.sum_univ_succ,Matrix.cons_val_three,sub_eq_add_neg,add_assoc] using hz
    have zero (t : Fin 7) : scalar t=0 := by
      fin_cases t
      · change scalar 0=0
        linear_combination -z4 + z9 - z12
      · change scalar 1=0
        linear_combination 2*z2 + 3*z3 - z4 - z6
      · change scalar 2=0
        linear_combination -z1 - 3*z2 - 3*z3 + z6 - z12
      · change scalar 3=0
        linear_combination -2*z2 - 2*z3 + z4 + z6 - z12
      · change scalar 4=0
        linear_combination -z2 - z3
      · change scalar 5=0
        linear_combination z2 + z3 - z6 + z12
      · change scalar 6=0
        linear_combination z2 + z3 - z4 - z6
    funext t ⟨i,j⟩
    change H t (i,j)=0
    rw [lineValue,zero,mul_zero]
  · have exists_one : ∀ t : Fin 7, ∃ i, X (first t) i=1 := by decide +kernel
    intro t hz
    obtain ⟨i,hi⟩ := exists_one t
    have z := congrFun hz i
    change (X (first t) i : ℂ)=0 at z
    rw [hi,Nat.cast_one] at z
    exact one_ne_zero z
  · have exists_one : ∀ t : Fin 7, ∃ i, X (first t) i=1 := by decide +kernel
    have binary : ∀ t : Fin 7, ∀ i, X (first t) i=0 ∨ X (first t) i=1 := by decide +kernel
    have separated : ∀ t u : Fin 7, t≠u → ∃ i, X (first t) i≠X (first u) i := by decide +kernel
    intro t u htu c eq
    obtain ⟨i,hi⟩ := exists_one t
    have en := congrFun eq i
    change (X (first t) i : ℂ)=c*(X (first u) i : ℂ) at en
    rw [hi,Nat.cast_one] at en
    obtain h|h := binary u i
    · rw [h,Nat.cast_zero,mul_zero] at en
      exact one_ne_zero en
    · rw [h,Nat.cast_one,mul_one] at en
      obtain ⟨j,hj⟩ := separated t u htu
      apply hj
      have z := congrFun eq j
      change (X (first t) j : ℂ)=c*(X (first u) j : ℂ) at z
      rw [← en,one_mul] at z
      exact_mod_cast z

end CriticalExtreme

namespace CriticalSquareFlows

theorem four_by_ten :
    ∃ first : Fin 7 ↪ Fin 26, ∃ x : Fin 26 → Fin 4 → ℂ, ∃ y : Fin 26 → Fin 10 → ℂ,
    ∀ F : Fin 7 → Fin 4 × Fin 10 → ℂ,
      (∀ t s, ∑ ij : Fin 4 × Fin 10, (x s ij.1*y s ij.2)*F t ij=0) →
      (∀ t i, ∑ j,y (first t) j*F t (i,j)=0) →
      (∀ t j, ∑ i,x (first t) i*F t (i,j)=0) → (∑ t,F t)=0 → F=0 := by
  obtain ⟨first,x,y,independent,nz,separated⟩ := CriticalExtreme.four_square_marked
  apply CriticalLastSlice.TwoPlanes.Cross.split_marked (a:=4) (b:=4) (w:=6) (m:=7)
    (by decide) (by decide) (by decide) (by decide) first x y independent nz
  intro s t distinct member
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp member
  exact separated s t distinct c eq.symm

theorem near_markings {a b : ℕ} (ha : 4≤a) (order : a≤b) (close : b≤a+2) :
    let r := (a-1)*(b-1)-1
    let h := (a+b)/2
    ∃ mark : Fin h ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin h → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) → (∑ t,F t)=0 → F=0 := by
  let M (p q r m : ℕ) : Prop :=
    ∃ mark : Fin m ↪ Fin r, ∃ x : Fin r → Fin p → ℂ, ∃ y : Fin r → Fin q → ℂ,
      ∀ F : Fin m → Fin p × Fin q → ℂ,
        (∀ t s, ∑ ij : Fin p × Fin q,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) → (∑ t,F t)=0 → F=0
  change M a b ((a-1)*(b-1)-1) ((a+b)/2)
  have pos : 0<(a-1)*(a-1) := Nat.mul_pos (by omega) (by omega)
  have sq := all_square_marking (r:=(a-1)*(a-1)-1) ha (by omega)
  rcases (show b=a ∨ b=a+1 ∨ b=a+2 by omega) with eq|eq|eq
  · subst b
    rw [show (a+a)/2=a by omega]
    exact sq
  · subst b
    exact near_square_of_square a (by omega) sq
  · subst b
    rw [show (a+(a+2))/2=a+1 by omega,show a+2-1=a+1 by omega]
    have positive := Nat.mul_pos (show 0<a-1 by omega) (show 0<a+1 by omega)
    have span : M (a+1-1) (a+2) ((a-1)*(a+1)-1) (a+1) :=
      all_chord_marked_batches (k:=a+1) (by omega) (by
        rw [show a+1-2=a-1 by omega]; omega)
    rwa [show a+1-1=a by omega] at span

theorem ordinary_markings {a b : ℕ} (ha : 4≤a) (hab : a≤b)
    (exception : b+2=3*a → a=4) :
    let r := (a-1)*(b-1)-1
    let h := (a+b)/2
    ∃ mark : Fin h ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin h → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) → (∑ t,F t)=0 → F=0 := by
  by_cases near : b≤a+2
  · exact near_markings ha hab near
  by_cases ratio : b+2=3*a
  · obtain rfl : a=4 := exception ratio
    obtain rfl : b=10 := by omega
    exact four_by_ten
  exact CriticalLastSlice.TwoPlanes.Cross.half_batch (by omega) (by omega) (Or.inl ha) ratio

end CriticalSquareFlows

namespace CriticalExtreme

open MvPolynomial

private lemma rank_polynomial {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p : V → ℂ) (hi : Function.Injective (M.map (eval p)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q≠0 ∧ ∀ u : V → ℂ, eval u Q≠0 → Function.Injective (M.map (eval u)).mulVec := by
  classical
  let A := M.map (eval p)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hL
  let P := B.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ)
  have spec (u : V → ℂ) : eval u (P*M).det = (B*M.map (eval u)).det := by
    have hP : P.map (eval u)=B := by ext; simp [P,Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hP]
  have one : eval p (P*M).det=1 := (spec p).trans ((congrArg Matrix.det left).trans Matrix.det_one)
  refine ⟨(P*M).det,fun h => zero_ne_one (by simpa only [h,map_zero] using one),?_⟩
  intro u hu
  have nz : (B*M.map (eval u)).det≠0 := (spec u) ▸ hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x y he
  apply hinj
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

private lemma old_polynomial {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    (e : Q ↪ P) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : Q → A×B → ℂ,
        (∀ t s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H t ij)=0) →
        (∀ t i, (∑ j, p (e t,.inr j)*H t (i,j))=0) →
        (∀ t j, (∑ i, p (e t,.inl i)*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := (Q × (P ⊕ (A ⊕ B))) ⊕ (A × B)
  let Col := Q × (A × B)
  let M : Matrix Row Col (MvPolynomial V ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)
  let D (x : P → A → ℂ) (y : P → B → ℂ) : Prop := ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔
      D (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j)) := by
    apply LastSliceBatch.stack_injective_iff e (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j))
    intro row col
    change eval p (M row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [M,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [M,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [M,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [M,he]
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

private lemma pin_polynomial {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    (s₀ : P) (pin : A×B) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : A×B → ℂ,
      (∀ s, (∑ ij, (x s ij.1*y s ij.2)*H ij)=0) →
      (∀ i, (∑ j, y s₀ j*H (i,j))=0) → (∀ j, (∑ i, x s₀ i*H (i,j))=0) → H pin=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : A×B → ℂ, (∀ s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij)=0) →
        (∀ i, (∑ j, p (s₀,.inr j)*H (i,j))=0) →
        (∀ j, (∑ i, p (s₀,.inl i)*H (i,j))=0) → H pin=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := P ⊕ (A ⊕ (B ⊕ Unit))
  let M : Matrix Row (A×B) (MvPolynomial V ℂ) := fun r ij => r.elim
    (fun s => X (s,.inl ij.1)*X (s,.inr ij.2))
    (Sum.elim (fun i => if ij.1=i then X (s₀,.inr ij.2) else 0)
      (Sum.elim (fun j => if ij.2=j then X (s₀,.inl ij.1) else 0)
        (fun _ => if ij=pin then 1 else 0)))
  let null (p : V → ℂ) := ∀ H : A×B → ℂ, (∀ s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij)=0) →
    (∀ i, (∑ j, p (s₀,.inr j)*H (i,j))=0) → (∀ j, (∑ i, p (s₀,.inl i)*H (i,j))=0) → H pin=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔ null p := by
    let N := M.map (eval p)
    have outer (s : P) (H : A×B → ℂ) :
        N.mulVec H (.inl s)=(∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij) := by
      apply Finset.sum_congr rfl
      intro ij _
      change (eval p (M (.inl s) ij))*H ij=_
      rw [show M (.inl s) ij=X (s,.inl ij.1)*X (s,.inr ij.2) from rfl,map_mul,eval_X,eval_X]
    have row (i : A) (H : A×B → ℂ) : N.mulVec H (.inr (.inl i))=(∑ j, p (s₀,.inr j)*H (i,j)) := by
      change (∑ ij : A×B, eval p (if ij.1=i then X (s₀,.inr ij.2) else 0)*H ij)=_
      rw [Fintype.sum_prod_type]
      simp [apply_ite,ite_mul,Finset.sum_ite_irrel]
    have col (j : B) (H : A×B → ℂ) : N.mulVec H (.inr (.inr (.inl j)))=(∑ i, p (s₀,.inl i)*H (i,j)) := by
      change (∑ ij : A×B, eval p (if ij.2=j then X (s₀,.inl ij.1) else 0)*H ij)=_
      rw [Fintype.sum_prod_type]
      simp [apply_ite,ite_mul]
    have entry (H : A×B → ℂ) : N.mulVec H (.inr (.inr (.inr ())))=H pin := by
      change (∑ ij, eval p (if ij=pin then 1 else 0)*H ij)=_
      simp [apply_ite,ite_mul]
    change Function.Injective N.mulVecLin ↔ _
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    constructor
    · intro drop H pr le ri val
      apply drop H
      funext r
      rcases r with s|i|j|⟨⟩
      · exact (outer s H).trans (pr s)
      · exact (row i H).trans (le i)
      · exact (col j H).trans (ri j)
      · exact (entry H).trans val
    · intro cert H vanish
      exact cert H (fun s => (outer s H).symm.trans (congrFun vanish _))
        (fun i => (row i H).symm.trans (congrFun vanish _))
        (fun j => (col j H).symm.trans (congrFun vanish _)) ((entry H).symm.trans (congrFun vanish _))
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

end CriticalExtreme

namespace CriticalExtreme

open MvPolynomial

private lemma one_coordinate_free (d e : ℕ) (s₀ : Fin (d*e)) :
    ∃ pin : Fin (d+1) × Fin (e+1),
    ∃ x : Fin (d*e) → Fin (d+1) → ℂ, ∃ y : Fin (d*e) → Fin (e+1) → ℂ,
      ∀ H : Fin (d+1) × Fin (e+1) → ℂ, (∀ s, (∑ ij, (x s ij.1*y s ij.2)*H ij)=0) →
        (∀ i, (∑ j, y s₀ j*H (i,j))=0) → (∀ j, (∑ i, x s₀ i*H (i,j))=0) →
        H pin=0 → H=0 := by
  classical
  let pos : Fin (d*e) ≃ Fin d × Fin e := finProdFinEquiv.symm
  let a (s : Fin (d*e)) := if s=s₀ then Fin.last d else (pos s).1.castSucc
  let b (s : Fin (d*e)) := if s=s₀ then Fin.last e else (pos s).2.castSucc
  let x (s : Fin (d*e)) : Fin (d+1) → ℂ := Pi.single (a s) 1
  let y (s : Fin (d*e)) : Fin (e+1) → ℂ := Pi.single (b s) 1
  refine ⟨((pos s₀).1.castSucc,(pos s₀).2.castSucc),x,y,?_⟩
  intro H products rows cols pinned
  have val (s : Fin (d*e)) : H (a s,b s)=0 := by
    simpa [x,y,Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite,Finset.sum_ite_irrel] using products s
  have lastRow (j : Fin (e+1)) : H (Fin.last d,j)=0 := by
    simpa [x,a,Pi.single_apply,ite_mul] using cols j
  have lastCol (i : Fin (d+1)) : H (i,Fin.last e)=0 := by
    simpa [y,b,Pi.single_apply,ite_mul] using rows i
  have old (i : Fin d) (j : Fin e) : H (i.castSucc,j.castSucc)=0 := by
    let s := pos.symm (i,j)
    have loc : pos s=(i,j) := pos.apply_symm_apply _
    by_cases h : s=s₀
    · rwa [← h,loc] at pinned
    · simpa only [a,b,if_neg h,loc] using val s
  funext ⟨i,j⟩
  exact Fin.lastCases (lastRow j) (fun i => Fin.lastCases (lastCol i.castSucc) (old i) j) i

private lemma projective_polynomial {P I V : Type*} [Fintype P] (coord : P → I → V)
    (i₀ i₁ : I) (p₀ : V → ℂ) (one : ∀ t, p₀ (coord t i₀)=1)
    (different : Function.Injective (fun t => p₀ (coord t i₁))) :
    ∃ C : MvPolynomial V ℂ, C≠0 ∧ ∀ p : V → ℂ, eval p C≠0 →
      (∀ t, (fun i => p (coord t i))≠0) ∧
      ∀ t s, t≠s → ∀ c : ℂ, (fun i => p (coord t i))≠c • (fun i => p (coord s i)) := by
  classical
  let U := {ts : P×P // ts.1≠ts.2}
  let delta (z : U) : MvPolynomial V ℂ :=
    X (coord z.val.1 i₀)*X (coord z.val.2 i₁)-X (coord z.val.1 i₁)*X (coord z.val.2 i₀)
  let C : MvPolynomial V ℂ := (∏ t : P, X (coord t i₀))*(∏ z : U, delta z)
  have goodDelta (z : U) : eval p₀ (delta z) ≠ 0 := by
    simp only [delta,map_sub,map_mul,eval_X,one,one_mul,mul_one]
    exact sub_ne_zero.mpr (different.ne (Ne.symm z.property))
  have nonzero : eval p₀ C≠0 := by
    simp only [C,map_mul,map_prod,eval_X,one,Finset.prod_const_one,one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => goodDelta z
  refine ⟨C,fun h => nonzero (by rw [h,map_zero]),?_⟩
  intro p hp
  simp only [C,map_mul,map_prod,eval_X] at hp
  obtain ⟨lead,pairs⟩ := mul_ne_zero_iff.mp hp
  refine ⟨fun t ht => Finset.prod_ne_zero_iff.mp lead t (Finset.mem_univ _) (congrFun ht i₀),?_⟩
  intro t s hts c eq
  apply Finset.prod_ne_zero_iff.mp pairs (⟨(t,s),hts⟩ : U) (Finset.mem_univ _)
  have h₀ : p (coord t i₀)=c*p (coord s i₀) := congrFun eq i₀
  have h₁ : p (coord t i₁)=c*p (coord s i₁) := congrFun eq i₁
  simp only [delta,map_sub,map_mul,eval_X,h₀,h₁]
  ring

end CriticalExtreme

namespace CriticalExtreme

open MvPolynomial

private lemma prepare_one_more {d e m : ℕ} (hd : 0<d) (he : 0<e) (room : m<d*e)
    (old : ∃ mark : Fin m ↪ Fin (d*e), ∃ x : Fin (d*e) → Fin (d+1) → ℂ,
      ∃ y : Fin (d*e) → Fin (e+1) → ℂ, ∀ H : Fin m → Fin (d+1) × Fin (e+1) → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (mark t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (mark t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) :
    ∃ first : Fin (m+1) ↪ Fin (d*e), ∃ x : Fin (d*e) → Fin (d+1) → ℂ,
    ∃ y : Fin (d*e) → Fin (e+1) → ℂ, ∃ t₀ : Fin (m+1), ∃ ij₀ : Fin (d+1) × Fin (e+1),
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) ∧
      ∀ H : Fin (m+1) → Fin (d+1) × Fin (e+1) → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
        (∑ t,H t)=0 → H t₀ ij₀=0 → H=0 := by
  classical
  obtain ⟨mark,initial⟩ := old
  obtain ⟨s₀,unused⟩ : ∃ s : Fin (d*e), s ∉ Set.range mark := by
    by_contra! all
    have onto : Function.Surjective mark := all
    have bad := Fintype.card_le_of_surjective mark onto
    simp only [Fintype.card_fin] at bad
    omega
  let first : Fin (m+1) ↪ Fin (d*e) := Fin.Embedding.cons mark unused
  have newLabel : first 0=s₀ := rfl
  have oldLabel (i : Fin m) : first i.succ=mark i := rfl
  obtain ⟨P,Pnz,oldGood⟩ := old_polynomial mark initial
  obtain ⟨ij₀,extra⟩ := one_coordinate_free d e s₀
  obtain ⟨Q,Qnz,pinGood⟩ := pin_polynomial s₀ ij₀ extra
  let V := Fin (d*e) × (Fin (d+1) ⊕ Fin (e+1))
  let xi (s : Fin (d*e)) (i : Fin (d+1)) : V := (s,.inl i)
  let yi (s : Fin (d*e)) (j : Fin (e+1)) : V := (s,.inr j)
  let i₁ : Fin (d+1) := ⟨1,by omega⟩
  let j₁ : Fin (e+1) := ⟨1,by omega⟩
  let test (q : V) : ℂ := q.2.elim (fun i => if i.val=0 then 1 else (q.1.val : ℂ))
    (fun j => if j.val=0 then 1 else (q.1.val : ℂ))
  have inj : Function.Injective (fun (s : Fin (d*e)) => (s.val : ℂ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨S,Snz,xGood⟩ := projective_polynomial xi 0 i₁ test (fun _ => by simp [test,xi]) (by
    simpa [test,xi,i₁] using inj)
  obtain ⟨T,Tnz,yGood⟩ := projective_polynomial yi 0 j₁ test (fun _ => by simp [test,yi]) (by
    simpa [test,yi,j₁] using inj)
  obtain ⟨p,hp⟩ : ∃ p : V → ℂ, eval p (P*Q*S*T)≠0 := by
    by_contra! vanish
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero Pnz Qnz) Snz) Tnz)
      (MvPolynomial.funext fun p => by rw [vanish p,map_zero])
  simp only [map_mul,mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨pP,pQ⟩,pS⟩,pT⟩ := hp
  obtain ⟨xn,xd⟩ := xGood p pS
  obtain ⟨yn,yd⟩ := yGood p pT
  let x (s : Fin (d*e)) (i : Fin (d+1)) := p (xi s i)
  let y (s : Fin (d*e)) (j : Fin (e+1)) := p (yi s j)
  refine ⟨first,x,y,0,ij₀,fun t => xn (first t),
    fun t s h => xd (first t) (first s) (fun z => h (first.injective z)),
    fun t => yn (first t),fun t s h => yd (first t) (first s) (fun z => h (first.injective z)),?_⟩
  intro H products rows cols total pinned
  have zero₀ := pinGood p pQ (H 0) (products 0)
    (fun i => by simpa only [newLabel,y,yi] using rows 0 i)
    (fun j => by simpa only [newLabel,x,xi] using cols 0 j) pinned
  have sumOld : (∑ t : Fin m, H t.succ)=0 := by
    rwa [Fin.sum_univ_succ,zero₀,zero_add] at total
  have zeroOld := oldGood p pP (fun t : Fin m => H t.succ) (fun t => products t.succ)
    (fun t i => by simpa only [oldLabel,y,yi] using rows t.succ i)
    (fun t j => by simpa only [oldLabel,x,xi] using cols t.succ j) sumOld
  funext t
  change H t=0
  exact Fin.cases zero₀ (fun j => congrFun zeroOld j) t

lemma pinned_core (a : ℕ) (ha : 5 ≤ a) :
    let p := (a-2)*(a-1)
    let m := 2*a-1
    ∃ first : Fin m ↪ Fin p, ∃ x : Fin p → Fin (a-1) → ℂ, ∃ y : Fin p → Fin a → ℂ,
    ∃ t₀ : Fin m, ∃ ij₀ : Fin (a-1) × Fin a,
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) ∧
      ∀ H : Fin m → Fin (a-1) × Fin a → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
        (∑ t,H t)=0 → H t₀ ij₀=0 → H=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+5 := ⟨a-5,by omega⟩
  dsimp only
  rw [show 2*(k+5)-1=2*(k+4)+1 by omega]
  apply prepare_one_more (d:=k+3) (e:=k+4) (m:=2*(k+4)) (by omega) (by omega)
    (by nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)])
  obtain ⟨mark,x,y,direct,_,_⟩ := LastSliceTwo.exists_finite_batch_separated
    (a:=k+4) (b:=k+5) (m:=2*(k+4)) (by omega) (by omega) (by omega) (by omega)
  exact ⟨mark,x,y,direct⟩

end CriticalExtreme

namespace CriticalLastSlice.TwoPlanes

theorem tilted_row_iff {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h ell g : V →ₗ[K] K) (B : Module.Basis J K h.ker) (y : V) (hy : h y ≠ 0) (c : K) :
    (g y = 0 ∧ ∀ j, g (B j : V) = -c*ell (B j : V)) ↔
      g = (-c) • ell + (c*ell y / h y) • h := by
  constructor
  · rintro ⟨gy,gb⟩
    let L : h.ker →ₗ[K] K := (g + c • ell).comp h.ker.subtype
    have hz : L = 0 := B.ext fun j => by
      change g (B j : V) + c*ell (B j : V) = 0
      rw [gb]
      ring
    ext p
    let q := p - (h p / h y) • y
    have hq : q ∈ h.ker := by
      change h (p - (h p/h y) • y) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
    have eq : g q + c*ell q = 0 := LinearMap.congr_fun hz ⟨q,hq⟩
    simp only [q,map_sub,map_smul,smul_eq_mul,gy,mul_zero,sub_zero,div_eq_mul_inv] at eq
    change g p = -c*ell p + (c*ell y / h y)*h p
    rw [div_eq_mul_inv]
    linear_combination eq
  · rintro rfl
    constructor
    · change -c*ell y + (c*ell y / h y)*h y = 0
      rw [div_mul_cancel₀ _ hy]
      ring
    · intro j
      have hb := (B j).property
      change h (B j : V) = 0 at hb
      change -c*ell (B j : V) + (c*ell y / h y)*h (B j : V) = _
      rw [hb,mul_zero,add_zero]

theorem tilted_form_decompose {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (H : (U × K) →ₗ[K] (V →ₗ[K] K)) (x : U) (a : K) :
    H (x,a) = H (x,0) + a • H (0,1) := by
  have split : (x,a) = (x,0) + a • ((0,1) : U × K) := by ext <;> simp
  rw [split,map_add,map_smul]

theorem tilted_form_exists {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K) :
    ∃ H : (U × K) →ₗ[K] (V →ₗ[K] K), ∀ p, H p = F p.1 + p.2 • g := by
  refine ⟨F.comp (LinearMap.fst K U K) + (LinearMap.snd K U K).smulRight g,?_⟩
  intro p
  rfl

theorem tilted_normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h ell : V →ₗ[K] K) (B : Module.Basis J K h.ker)
    (j₀ : J) (dual : ∀ j, ell (B j : V) = if j=j₀ then 1 else 0)
    (hy : h (y t) ≠ 0) (u : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    let b := fun (p : U × K) (v : V) => F p.1 v + p.2*g v
    ((∀ i, b (X i) (Y i) = 0) ∧ (∀ p, b p (y t) = 0) ∧ (∀ v, b (x t,0) v = 0)) ↔
      (∀ i, F (x i) (y i) = 0) ∧ (∀ p, F p (y t) = 0) ∧ (∀ v, F (x t) v = 0) ∧
      g = (-(F u (B j₀ : V))) • ell + (F u (B j₀ : V)*ell (y t)/h (y t)) • h := by
  intro X Y b
  let c := F u (B j₀ : V)
  have split (j : J) :
      b (X (.inr j)) (Y (.inr j))=0 ↔ g (B j : V) = -c*ell (B j : V) := by
    by_cases atZero : j=j₀
    · subst j
      simp [X,Y,b,dual,c]
      constructor <;> intro eq <;> linear_combination eq
    · simp [X,Y,b,atZero,dual]
  constructor
  · rintro ⟨points,atY,atX⟩
    refine ⟨fun i => by simpa [X,Y,b] using points (.inl i),
      fun p => by simpa [b] using atY (p,0), fun v => by simpa [b] using atX v,?_⟩
    apply (tilted_row_iff h ell g B (y t) hy c).mp
    exact ⟨by simpa [b] using atY (0,1),fun j => (split j).mp (points (.inr j))⟩
  · rintro ⟨points,atY,atX,row⟩
    obtain ⟨gy,gb⟩ := (tilted_row_iff h ell g B (y t) hy c).mpr row
    refine ⟨?_,?_,?_⟩
    · rintro (i|j)
      · simpa only [X,Y,b,Sum.elim_inl,zero_mul,add_zero] using points i
      · exact (split j).mpr (gb j)
    · intro p
      simp [b,atY,gy]
    · intro v
      simp [b,atX]

theorem tilted_bottom_sum {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (u : U) (z : V)
    (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h)
    (old : ∑ t, w t • F t = 0) :
    (∑ t, w t • g t) = (∑ t, w t * (F t u z*ell (y t)/h (y t))) • h := by
  have cancel : ∑ t, w t * F t u z = 0 := by
    have he := LinearMap.congr_fun (LinearMap.congr_fun old u) z
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using he
  calc
    _ = ∑ t, ((-(w t*F t u z)) • ell + (w t*(F t u z*ell (y t)/h (y t))) • h) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [row t,smul_add,smul_smul,smul_smul,mul_neg]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_smul,← Finset.sum_smul,Finset.sum_neg_distrib,cancel,
        neg_zero,zero_smul,zero_add]

theorem tilted_relations_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    ((∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0) ↔
      ((∑ t, w t • F t) = 0 ∧ ∑ t, w t * (F t u z*ell (y t)/h (y t)) = 0) := by
  constructor
  · rintro ⟨old,bot⟩
    rw [tilted_bottom_sum h ell u z y F g w row old] at bot
    exact ⟨old,(smul_eq_zero.mp bot).resolve_right hh⟩
  · rintro ⟨old,value⟩
    exact ⟨old,(tilted_bottom_sum h ell u z y F g w row old).trans (by rw [value,zero_smul])⟩

theorem tilted_unweighted_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    ((∑ t, F t) = 0 ∧ (∑ t, g t) = 0) ↔
      ((∑ t, F t) = 0 ∧ ∑ t, F t u z*ell (y t)/h (y t) = 0) := by
  simpa only [one_smul,one_mul] using tilted_relations_iff h ell hh u z y F g (fun _ => 1) row

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem tilted_adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (z : V) (hz : h z = 0) (unit : ell z = 1) :
    ∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker) (j₀ : Fin (Module.finrank K V - 1)),
      (B j₀ : V) = z ∧ (∀ j, ell (B j : V) = if j=j₀ then 1 else 0) := by
  classical
  let z₀ : h.ker := ⟨z,hz⟩
  let l := ell.comp h.ker.subtype
  have lz : l z₀=1 := unit
  have nonzero : l≠0 := by
    intro eq
    rw [eq,LinearMap.zero_apply] at lz
    exact zero_ne_one lz
  let lift : K × l.ker →ₗ[K] h.ker := (LinearMap.fst K K l.ker).smulRight z₀ +
      l.ker.subtype.comp (LinearMap.snd K K l.ker)
  have act (p : K × l.ker) : lift p = p.1 • z₀ + (p.2 : h.ker) := rfl
  have left (p : K × l.ker) : l (lift p) = p.1 := by
    rw [act,map_add,map_smul,smul_eq_mul,lz,mul_one,LinearMap.mem_ker.mp p.2.property,add_zero]
  have inj : Function.Injective lift := by
    intro p q eq
    have h1 := (left p).symm.trans ((congrArg l eq).trans (left q))
    refine Prod.ext h1 (Subtype.ext ?_)
    rw [act,act,h1] at eq
    exact add_left_cancel eq
  have sur : Function.Surjective lift := by
    intro w
    have hk : w - l w • z₀ ∈ l.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,lz,mul_one,sub_self]
    exact ⟨(l w, ⟨_,hk⟩),(act _).trans (by simp)⟩
  let E := LinearEquiv.ofBijective lift ⟨inj,sur⟩
  let bp := Module.Basis.singleton Unit K
  let bq := Module.finBasis K l.ker
  let b₀ := (bp.prod bq).map E
  let j₁ : Unit ⊕ Fin (Module.finrank K l.ker) := .inl ()
  have zval : b₀ j₁ = z₀ := by
    rw [show b₀ j₁ = lift ((bp.prod bq) (.inl ())) from rfl,act]
    simp [bp]
  have dval (j : Unit ⊕ Fin (Module.finrank K l.ker)) :
      l (b₀ j) = if j=j₁ then 1 else 0 := by
    change l (lift ((bp.prod bq) j)) = _
    rw [left]
    rcases j with a|b <;> simp [bp,j₁]
  have dim1 := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  have dim2 := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let ids : (Unit ⊕ Fin (Module.finrank K l.ker)) ≃ Fin (Module.finrank K V - 1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)
  refine ⟨b₀.reindex ids,ids j₁,?_ ,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,zval]
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change l (b₀ i) = _
    simpa only [Equiv.apply_eq_iff_eq] using dval i

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem tilted_relation_rank_step {K U V T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [Fintype T] (h ell : V →ₗ[K] K) (hh : h≠0) (u : U) (z : V) (y : T → V)
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (old : ∀ v, ∑ t, F v t=0)
    (witness : ∃ v, ∑ t, F v t u z*ell (y t)/h (y t) ≠ 0) :
    let row (v : D) (t : T) :=
      (-(F v t u z)) • ell + (F v t u z*ell (y t)/h (y t)) • h
    ∃ R : Submodule K D, (∀ v, v∈R ↔ ∑ t, row v t=0) ∧
      Module.finrank K R + 1 = Module.finrank K D := by
  intro row
  let L : D →ₗ[K] K := {
    toFun := fun v => ∑ t, F v t u z*ell (y t)/h (y t)
    map_add' := by
      intro v w
      simp only [map_add,Pi.add_apply,LinearMap.add_apply,add_mul,add_div,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
        ← Finset.mul_sum,div_eq_mul_inv,mul_assoc] }
  have hL : L≠0 := by
    intro zero
    obtain ⟨v,hv⟩ := witness
    exact hv (LinearMap.congr_fun zero v)
  refine ⟨L.ker,?_,Module.Dual.finrank_ker_add_one_of_ne_zero hL⟩
  intro v
  have eq := tilted_unweighted_iff h ell hh u z y (F v) (row v) (fun _ => rfl)
  constructor
  · intro hv
    exact (eq.mpr ⟨old v,LinearMap.mem_ker.mp hv⟩).2
  · intro hv
    exact LinearMap.mem_ker.mpr (eq.mp ⟨old v,hv⟩).2

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem tilted_sum_forms {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (F : T → U →ₗ[K] (V →ₗ[K] K))
    (g : T → V →ₗ[K] K) (w : T → K) (split : ∀ t p, H t p = F t p.1 + p.2 • g t) :
    (∑ t, w t • H t) = 0 ↔ (∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0 := by
  have parts (p : U × K) : (∑ t, w t • H t) p = (∑ t, w t • F t) p.1 + p.2 • ∑ t, w t • g t := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,split,smul_add,Finset.sum_add_distrib,
      Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
  constructor
  · intro zero
    refine ⟨LinearMap.ext fun u => ?_,?_⟩
    · simpa only [zero,LinearMap.zero_apply,zero_smul,add_zero] using (parts (u,0)).symm
    · simpa only [zero,LinearMap.zero_apply,map_zero,one_smul,zero_add] using (parts (0,1)).symm
  · rintro ⟨old,last⟩
    exact LinearMap.ext fun p => by simp [parts,old,last]

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.Poles

open Polynomial

theorem reciprocal_polynomials {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (d : I → K[X]) (v : I → K) (p : I) (t₀ : K) (vp : v p ≠ 0)
    (regular : ∀ i, d i ≠ 0) (pole : (d p).eval t₀=0)
    (other : ∀ i, i ≠ p → (d i).eval t₀ ≠ 0) :
    ∃ t : K, (∀ i, (d i).eval t ≠ 0) ∧ (∑ i, v i/(d i).eval t) ≠ 0 := by
  classical
  let N : K[X] := ∑ i, C (v i) * ∏ j ∈ Finset.univ.erase i, d j
  have evalN (t : K) : N.eval t = ∑ i, v i * ∏ j ∈ Finset.univ.erase i, (d j).eval t := by
    simp only [N,eval_finsetSum,eval_mul,eval_C,eval_prod]
  have atPole : N.eval t₀ = v p * ∏ j ∈ Finset.univ.erase p, (d j).eval t₀ := by
    rw [evalN, Finset.sum_eq_single p]
    · intro i _ hi
      have mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ p⟩
      rw [Finset.prod_eq_zero mem pole,mul_zero]
    · simp
  have survives : N.eval t₀ ≠ 0 := by
    rw [atPole]
    exact mul_ne_zero vp (Finset.prod_ne_zero_iff.mpr fun j hj => other j (Finset.ne_of_mem_erase hj))
  have num : N ≠ 0 := fun zero => survives (by rw [zero,eval_zero])
  have joint : N*(∏ i,d i) ≠ 0 := mul_ne_zero num (Finset.prod_ne_zero_iff.mpr fun i _ => regular i)
  obtain ⟨t,ht⟩ : ∃ t : K, (N*(∏ i,d i)).eval t ≠ 0 := by
    by_contra! vanishes
    exact joint (Polynomial.funext fun u => by rw [vanishes u,eval_zero])
  rw [eval_mul,eval_prod] at ht
  have nz (i : I) : (d i).eval t ≠ 0 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2 i (Finset.mem_univ i)
  refine ⟨t,nz,?_⟩
  have clear : N.eval t = (∑ i, v i/(d i).eval t) * (∏ j, (d j).eval t) := by
    rw [evalN,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let E := ∏ j ∈ Finset.univ.erase i, (d j).eval t
    have product : E*(d i).eval t = ∏ j, (d j).eval t :=
      Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
    rw [← product]
    change v i*E = v i/(d i).eval t*(E*(d i).eval t)
    calc
      _ = (v i/(d i).eval t*(d i).eval t)*E := by rw [div_mul_cancel₀ _ (nz i)]
      _ = _ := by ring
  intro zero
  exact (mul_ne_zero_iff.mp ht).1 (by rw [clear,zero,zero_mul])

theorem reciprocal_on_line {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (a b v : I → K) (p : I) (vp : v p ≠ 0) (pole : a p=0)
    (other : ∀ i, i≠p → a i≠0) (slope : b p≠0) :
    ∃ t : K, (∀ i, a i+t*b i≠0) ∧ (∑ i, v i/(a i+t*b i))≠0 := by
  let d (i : I) : K[X] := C (a i)+X*C (b i)
  have ev (i : I) (t : K) : (d i).eval t = a i+t*b i := by
    simp only [d,eval_add,eval_mul,eval_X,eval_C]
  have regular (i : I) : d i ≠ 0 := by
    intro zero
    by_cases eq : i=p
    · subst i
      apply slope
      have atOne := ev p 1
      simpa only [zero,eval_zero,pole,one_mul,zero_add] using atOne.symm
    · apply other i eq
      have atZero := ev i 0
      simpa only [zero,eval_zero,zero_mul,add_zero] using atZero.symm
  obtain ⟨t,ht,nonzero⟩ := reciprocal_polynomials d v p 0 vp regular
    (by simpa only [ev,zero_mul,add_zero] using pole)
    (fun i hi => by simpa only [ev,zero_mul,add_zero] using other i hi)
  exact ⟨t,fun i => by simpa only [ev] using ht i, by simpa only [ev] using nonzero⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.Poles

open Module

private lemma quotient_form {K E J : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Finite J] (W : Submodule K E) (y : J → E) (off : ∀ j, y j ∉ W) :
    ∃ f : Dual K E, W ≤ f.ker ∧ ∀ j, f (y j) ≠ 0 := by
  have nz (j : J) : W.mkQ (y j) ≠ 0 := fun h => off j ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun j => W.mkQ (y j)) nz
  refine ⟨g.comp W.mkQ,?_,hg⟩
  intro w hw
  change g (W.mkQ w)=0
  rw [show W.mkQ w=0 from (Submodule.Quotient.mk_eq_zero W).mpr hw,map_zero]

theorem reciprocal_on_annihilator {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (W : Submodule K E) (y : I → E) (v : I → K) (p : I)
    (vp : v p ≠ 0) (off : ∀ i, y i ∉ W)
    (apart : ∀ i, i≠p → y i ∉ W ⊔ Submodule.span K {y p}) :
    ∃ f : Dual K E, W ≤ f.ker ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  classical
  let U := W ⊔ Submodule.span K {y p}
  obtain ⟨f₀,ker₀,off₀⟩ := quotient_form U (fun i : {i : I // i≠p} => y i.val)
    (fun i => apart i.val i.property)
  obtain ⟨f₁,ker₁,off₁⟩ := quotient_form W y off
  have pole : f₀ (y p)=0 := ker₀ ((show Submodule.span K {y p} ≤ U from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨t,regular,nonzero⟩ := reciprocal_on_line (fun i => f₀ (y i)) (fun i => f₁ (y i)) v p vp
    pole (fun i hi => off₀ ⟨i,hi⟩) (off₁ p)
  refine ⟨f₀+t • f₁,?_,regular,nonzero⟩
  intro w hw
  change f₀ w+t*f₁ w=0
  rw [show f₀ w=0 from ker₀ ((show W ≤ U from le_sup_left) hw),show f₁ w=0 from ker₁ hw,mul_zero,add_zero]

theorem reciprocal_at_z {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (z : E) (y : I → E) (v : I → K) (p : I) (vp : v p ≠ 0)
    (off : ∀ i, y i ∉ Submodule.span K {z})
    (apart : ∀ i, i≠p → y i ∉ Submodule.span K {z,y p}) :
    ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  have sep (i : I) (hi : i≠p) : y i ∉ Submodule.span K {z} ⊔ Submodule.span K {y p} := by
    rw [← Submodule.span_insert]
    exact apart i hi
  obtain ⟨f,hf,regular,nonzero⟩ := reciprocal_on_annihilator (Submodule.span K {z}) y v p vp off sep
  exact ⟨f,hf (Submodule.subset_span (Set.mem_singleton _)),regular,nonzero⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.Poles

open Module

theorem exists_outside_pairs {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Finite I] (dim : 3 ≤ finrank K E)
    (y : I → E) (bad : Submodule K E) (proper : bad≠⊤) :
    ∃ z : E, z ∉ bad ∧ ∀ i j, z ∉ Submodule.span K {y i,y j} := by
  classical
  let avoid : Unit ⊕ (I × I) → Submodule K E := Sum.elim (fun _ => bad)
    (fun t => Submodule.span K {y t.1,y t.2})
  have small (t : Unit ⊕ (I × I)) : avoid t ≠ ⊤ := by
    rcases t with u | ⟨i,j⟩
    · exact proper
    · apply (span_lt_top_of_card_lt_finrank (s:={y i,y j}) ?_).ne
      have two : ({y i,y j} : Set E).toFinset.card ≤ 2 := by
        rw [Set.toFinset_insert,Set.toFinset_singleton]
        exact Finset.card_le_two
      omega
  obtain ⟨z,away⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid small
  exact ⟨z,away (.inl ()),fun i j => away (.inr (i,j))⟩

theorem projected_lines {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    (z : E) (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j})
    (planes : ∀ i j, z ∉ Submodule.span K {y i,y j}) :
    (∀ i, y i ∉ Submodule.span K {z}) ∧ (∀ i p, i≠p → y i ∉ Submodule.span K {z,y p}) := by
  have off (i : I) : y i ∉ Submodule.span K {z} := by
    intro mem
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp mem
    by_cases zero : a=0
    · exact nonzero i (by simpa only [zero,zero_smul] using eq.symm)
    · apply planes i i
      apply (Submodule.smul_mem_iff _ zero).mp
      rw [eq]
      exact Submodule.subset_span (Set.mem_insert _ _)
  have apart (i p : I) (hi : i≠p) : y i ∉ Submodule.span K {z,y p} := by
    intro mem
    obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp mem
    by_cases zero : a=0
    · apply distinct i p hi
      exact Submodule.mem_span_singleton.mpr ⟨b,by simpa only [zero,zero_smul,zero_add] using eq⟩
    · let W := Submodule.span K {y i,y p}
      have first : y i ∈ W := Submodule.subset_span (Set.mem_insert _ _)
      have last : y p ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have az : a • z = y i-b • y p := eq_sub_of_add_eq eq
      have inside : a • z ∈ W := az ▸ W.sub_mem first (W.smul_mem b last)
      exact planes i p ((W.smul_mem_iff zero).mp inside)
  exact ⟨off,apart⟩

theorem reciprocal_of_avoids_pairs {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (z : E) (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j})
    (planes : ∀ i j, z ∉ Submodule.span K {y i,y j}) (v : I → K) (hv : v≠0) :
    ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  obtain ⟨off,apart⟩ := projected_lines z y nonzero distinct planes
  obtain ⟨p,vp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! all
    exact hv (funext all)
  exact reciprocal_at_z z y v p vp off (fun i hi => apart i p hi)

end CriticalLastSlice.Poles

namespace CriticalLastSlice.TwoPlanes

theorem exists_tilt_detecting {K U V T : Type*} [Field K] [Infinite K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (y : T → V) (nz : ∀ t, y t≠0)
    (apart : ∀ t s, t≠s → y t ∉ Submodule.span K {y s})
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (nonzero : F≠0) :
    ∃ (u : U) (z : V) (h ell : V →ₗ[K] K), h≠0 ∧ h z=0 ∧ ell z=1 ∧
      (∀ t, h (y t)≠0) ∧ (∑ t, F t u z * ell (y t)/h (y t))≠0 := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, F p ≠ 0 := by
    by_contra! none
    exact nonzero (funext none)
  obtain ⟨u,hu⟩ : ∃ u, F p u ≠ 0 := by
    by_contra! none
    exact hp (LinearMap.ext fun u => none u)
  have proper : (F p u).ker≠⊤ := fun eq => hu (LinearMap.ker_eq_top.mp eq)
  obtain ⟨z,hz,planes⟩ := CriticalLastSlice.Poles.exists_outside_pairs dim y (F p u).ker proper
  have value : F p u z≠0 := fun eq => hz (LinearMap.mem_ker.mpr eq)
  have zne : z≠0 := fun eq => value (by rw [eq,map_zero])
  let two : Fin 2 → V := ![z,y p]
  have exclude (i : Fin 2) : two i ≠ 0 := by
    fin_cases i
    · exact zne
    · exact nz p
  obtain ⟨w,hw⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) two exclude
  have wz : w z≠0 := hw 0
  have wp : w (y p)≠0 := hw 1
  let ell := (w z)⁻¹ • w
  have unit : ell z=1 := inv_mul_cancel₀ wz
  have ellp : ell (y p)≠0 := mul_ne_zero (inv_ne_zero wz) wp
  let coeff (t : T) := F t u z * ell (y t)
  have not_all : coeff≠0 := fun eq => mul_ne_zero value ellp (congrFun eq p)
  obtain ⟨h,ker,transverse,detected⟩ :=
    CriticalLastSlice.Poles.reciprocal_of_avoids_pairs z y nz apart planes coeff not_all
  have hn : h≠0 := fun eq => transverse p (by rw [eq,LinearMap.zero_apply])
  exact ⟨u,z,h,ell,hn,ker,unit,transverse,detected⟩

theorem exists_tilt_decreasing {K U V T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (y : T → V) (nz : ∀ t, y t≠0)
    (apart : ∀ t s, t≠s → y t ∉ Submodule.span K {y s})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (old : ∀ v, ∑ t, F v t=0)
    (active : ∃ v, F v≠0) :
    ∃ (u : U) (z : V) (h ell : V →ₗ[K] K), h≠0 ∧ h z=0 ∧ ell z=1 ∧
      (∀ t, h (y t)≠0) ∧
      (∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker)
         (j₀ : Fin (Module.finrank K V - 1)),
         (B j₀ : V)=z ∧ ∀ j, ell (B j : V)=if j=j₀ then 1 else 0) ∧
      ∃ R : Submodule K D, (∀ v, v ∈ R ↔
        (∑ t, ((-(F v t u z)) • ell + (F v t u z*ell (y t)/h (y t)) • h))=0) ∧
        Module.finrank K R + 1 = Module.finrank K D := by
  obtain ⟨v,hv⟩ := active
  obtain ⟨u,z,h,ell,hh,hz,unit,transverse,witness⟩ := exists_tilt_detecting dim y nz apart (F v) hv
  obtain ⟨B,j₀,first,other⟩ := tilted_adapted_basis h ell hh z hz unit
  obtain ⟨R,survives,count⟩ := tilted_relation_rank_step h ell hh u z y F old ⟨v,witness⟩
  exact ⟨u,z,h,ell,hh,hz,unit,transverse,⟨B,j₀,first,other⟩,R,survives,count⟩

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem tilted_linear_lift {K U V T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (h ell : V →ₗ[K] K) (u : U) (z : V) (y : T → V) :
    let row (d : D) (t : T) := (-(F d t u z)) • ell + (F d t u z*ell (y t)/h (y t)) • h
    ∃ H : D →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K)), Function.Injective H ∧
      ∀ d t p, H d t p = F d t p.1 + p.2 • row d t := by
  intro row
  choose L act using fun (d : D) (t : T) => tilted_form_exists (F d t) (row d t)
  let H : D →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K)) := {
    toFun := L
    map_add' := by
      intro a b
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change L (a+b) t p v = L a t p v + L b t p v
      rw [act,act,act]
      simp only [row,map_add,Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        div_eq_mul_inv]
      ring
    map_smul' := by
      intro c a
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change L (c • a) t p v = c * L a t p v
      rw [act,act]
      simp only [row,map_smul,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        div_eq_mul_inv]
      ring }
  refine ⟨H,?_,act⟩
  intro a b eq
  apply inj
  funext t
  apply LinearMap.ext
  intro x
  have result := congrArg (fun W : T → (U × K) →ₗ[K] (V →ₗ[K] K) => W t (x,0)) eq
  change L a t (x,0) = L b t (x,0) at result
  simpa only [act,zero_smul,add_zero] using result

theorem tilted_actual_normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h ell : V →ₗ[K] K) (B : Module.Basis J K h.ker)
    (j₀ : J) (dual : ∀ j, ell (B j : V) = if j=j₀ then 1 else 0)
    (hy : h (y t) ≠ 0) (u : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
    (L : (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ p, L p=F p.1+p.2 • g) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    ((∀ i, L (X i) (Y i) = 0) ∧ (∀ p, L p (y t) = 0) ∧ (∀ v, L (x t,0) v = 0)) ↔
      (∀ i, F (x i) (y i) = 0) ∧ (∀ p, F p (y t) = 0) ∧ (∀ v, F (x t) v = 0) ∧
      g = (-(F u (B j₀ : V))) • ell + (F u (B j₀ : V)*ell (y t)/h (y t)) • h := by
  simpa only [split,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using
    tilted_normal_iff x y t h ell B j₀ dual hy u F g

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem tilted_iterable_step {K U V I T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I)
    (nz : ∀ t, y (mark t)≠0) (apart : ∀ t s, t≠s → y (mark t) ∉ Submodule.span K {y (mark s)})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (complete : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      ((∀ t i, f t (x i) (y i)=0) ∧ (∀ t p, f t p (y (mark t))=0) ∧
       (∀ t v, f t (x (mark t)) v=0) ∧ (∑ t, f t)=0) ↔ ∃ d, F d=f)
    (active : ∃ d, F d≠0) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V)
      (R : Submodule K D) (H : R →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K))),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      Module.finrank K R + 1 = Module.finrank K D ∧ Function.Injective H ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        ((∀ t i, G t (X i) (Y i)=0) ∧ (∀ t p, G t p (Y (.inl (mark t)))=0) ∧
         (∀ t v, G t (X (.inl (mark t))) v=0) ∧ (∑ t, G t)=0) ↔ ∃ d, H d=G := by
  classical
  have old d := (complete (F d)).mpr ⟨d,rfl⟩
  obtain ⟨u,z,h,ell,_,_,_,hy,⟨B,j₀,hz,dual⟩,R,survives,count⟩ :=
    exists_tilt_decreasing dim (fun t => y (mark t)) nz apart F (fun d => (old d).2.2.2) active
  let X : I ⊕ Fin (Module.finrank K V-1) → U × K :=
    Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
  let Y : I ⊕ Fin (Module.finrank K V-1) → V := Sum.elim y (fun j => (B j : V))
  let row (d : D) (t : T) := (-(F d t u z)) • ell + (F d t u z*ell (y (mark t))/h (y (mark t))) • h
  obtain ⟨H,hH,lift⟩ := tilted_linear_lift F inj h ell u z (fun t => y (mark t))
  have lift' (d : D) (t : T) (p : U × K) : H d t p = F d t p.1 + p.2 • row d t := lift d t p
  have norms (t : T) (f : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
      (G : (U × K) →ₗ[K] (V →ₗ[K] K)) (sp : ∀ p, G p=f p.1+p.2 • g) :
      ((∀ i, G (X i) (Y i)=0) ∧ (∀ p, G p (y (mark t))=0) ∧ (∀ v, G (x (mark t),0) v=0)) ↔
        (∀ i, f (x i) (y i)=0) ∧ (∀ p, f p (y (mark t))=0) ∧ (∀ v, f (x (mark t)) v=0) ∧
        g=(-(f u z)) • ell + (f u z*ell (y (mark t))/h (y (mark t))) • h := by
    simpa only [X,Y,hz] using tilted_actual_normal_iff x y (mark t) h ell B j₀ dual (hy t) u f g G sp
  refine ⟨X,Y,R,H.comp R.subtype,fun _ => rfl,fun _ => rfl,count,hH.comp Subtype.val_injective,?_⟩
  intro G
  constructor
  · rintro ⟨points,left,right,total⟩
    let f (t : T) := (G t).comp (LinearMap.inl K U K)
    let g (t : T) := G t (0,1)
    have sp (t : T) (p : U × K) : G t p = f t p.1+p.2 • g t :=
      tilted_form_decompose (G t) p.1 p.2
    have facts (t : T) := (norms t (f t) (g t) (G t) (sp t)).mp ⟨points t,left t,right t⟩
    have splitSum : (∑ t, f t)=0 ∧ (∑ t, g t)=0 := by
      simpa only [one_smul] using (tilted_sum_forms G f g (fun _ => 1) sp).mp (by simpa only [one_smul] using total)
    obtain ⟨d,hd⟩ := (complete f).mp
      ⟨fun t => (facts t).1,fun t => (facts t).2.1,fun t => (facts t).2.2.1,splitSum.1⟩
    have hg (t : T) : g t=row d t := by
      dsimp only [row]
      rw [hd]
      exact (facts t).2.2.2
    have hr : d ∈ R := (survives d).mpr (by simpa only [← show (fun t => row d t) = g from funext (fun t => (hg t).symm)] using splitSum.2)
    refine ⟨⟨d,hr⟩,?_⟩
    funext t
    apply LinearMap.ext
    intro p
    change H d t p=G t p
    rw [lift',sp,hd,hg]
  · rintro ⟨d,rfl⟩
    have good := old d.val
    have fs (t : T) := (norms t (F d.val t) (row d.val t) (H d.val t) (lift' d.val t)).mpr
      ⟨good.1 t,good.2.1 t,good.2.2.1 t,rfl⟩
    refine ⟨fun t => (fs t).1,fun t => (fs t).2.1,fun t => (fs t).2.2,?_⟩
    change (∑ t, H d.val t)=0
    have both : (∑ t, F d.val t)=0 ∧ (∑ t, row d.val t)=0 := ⟨good.2.2.2,(survives d.val).mp d.property⟩
    simpa only [one_smul] using (tilted_sum_forms (H d.val) (F d.val) (row d.val) (fun _ => 1) (lift' d.val)).mpr
      (by simpa only [one_smul] using both)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

theorem tilted_padding_zero {K U V I T : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I) (nz : ∀ t, y (mark t)≠0)
    (direct : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      (∀ t i, f t (x i) (y i)=0) → (∀ t p, f t p (y (mark t))=0) →
      (∀ t v, f t (x (mark t)) v=0) → (∑ t, f t)=0 → f=0) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        (∀ t i, G t (X i) (Y i)=0) → (∀ t p, G t p (Y (.inl (mark t)))=0) →
        (∀ t v, G t (X (.inl (mark t))) v=0) → (∑ t, G t)=0 → G=0 := by
  classical
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  obtain ⟨p,hp⟩ := exists_ne (0 : V)
  let pts : Option T → V := fun j => j.elim p (fun t => y (mark t))
  have unique (j : Option T) : pts j ≠ 0 := by cases j with | none => exact hp | some t => exact nz t
  obtain ⟨h,all⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) pts unique
  have hh : h ≠ 0 := fun zero => all .none (by rw [zero,LinearMap.zero_apply])
  have regular (t : T) : h (y (mark t))≠0 := all (.some t)
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let B := (Module.finBasis K h.ker).reindex (finCongr (show Module.finrank K h.ker = Module.finrank K V-1 by omega))
  let X : I ⊕ Fin (Module.finrank K V-1) → U × K := Sum.elim (fun i => (x i,0)) (fun _ => (0,1))
  let Y : I ⊕ Fin (Module.finrank K V-1) → V := Sum.elim y (fun j => (B j : V))
  refine ⟨X,Y,fun _ => rfl,fun _ => rfl,?_⟩
  intro G products left right total
  let f (t : T) := (G t).comp (LinearMap.inl K U K)
  let g (t : T) := G t (0,1)
  have sp (t : T) (p : U × K) : G t p = f t p.1 + p.2 • g t := tilted_form_decompose (G t) p.1 p.2
  have both : (∑ t, f t)=0 ∧ (∑ t, g t)=0 := by
    simpa only [one_smul] using (tilted_sum_forms G f g (fun _ => 1) sp).mp (by simpa only [one_smul] using total)
  have hf := direct f (fun t i => products t (.inl i)) (fun t p => left t (p,0))
    (fun t v => right t v) both.1
  have hg (t : T) : g t=0 := by
    have eq := (tilted_row_iff h h (g t) B (y (mark t)) (regular t) 0).mp
      ⟨left t (0,1),fun j => by simpa only [neg_zero,zero_mul,g,X,Y,Sum.elim_inr] using products t (.inr j)⟩
    simpa only [neg_zero,zero_smul,zero_mul,zero_div,add_zero] using eq
  funext t
  apply LinearMap.ext
  intro p
  rw [sp,hg,hf]
  simp

theorem tilted_iterable_step_any {K U V I T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I)
    (nz : ∀ t, y (mark t)≠0) (apart : ∀ t s, t≠s → y (mark t) ∉ Submodule.span K {y (mark s)})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (complete : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      ((∀ t i, f t (x i) (y i)=0) ∧ (∀ t p, f t p (y (mark t))=0) ∧
       (∀ t v, f t (x (mark t)) v=0) ∧ (∑ t, f t)=0) ↔ ∃ d, F d=f) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V)
      (R : Submodule K D) (H : R →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K))),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      Module.finrank K R = Module.finrank K D - 1 ∧ Function.Injective H ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        ((∀ t i, G t (X i) (Y i)=0) ∧ (∀ t p, G t p (Y (.inl (mark t)))=0) ∧
         (∀ t v, G t (X (.inl (mark t))) v=0) ∧ (∑ t, G t)=0) ↔ ∃ d, H d=G := by
  classical
  by_cases active : ∃ d, F d≠0
  · obtain ⟨X,Y,R,H,hx,hy,rank,inj',complete'⟩ := tilted_iterable_step dim x y mark nz apart F inj complete active
    exact ⟨X,Y,R,H,hx,hy,by omega,inj',complete'⟩
  push Not at active
  have : Subsingleton D := ⟨fun i j => inj ((active i).trans (active j).symm)⟩
  have oldzero (f : T → U →ₗ[K] (V →ₗ[K] K)) (points : ∀ t i, f t (x i) (y i)=0)
      (left : ∀ t p, f t p (y (mark t))=0) (right : ∀ t v, f t (x (mark t)) v=0)
      (sum : (∑ t, f t)=0) : f=0 := by
    obtain ⟨d,hd⟩ := (complete f).mp ⟨points,left,right,sum⟩
    exact hd.symm.trans (active d)
  obtain ⟨X,Y,hx,hy,none⟩ := tilted_padding_zero dim x y mark nz oldzero
  refine ⟨X,Y,⊥,0,hx,hy,?_,fun a b _ => Subsingleton.elim a b,?_⟩
  · simp only [Module.finrank_zero_of_subsingleton,Nat.zero_sub]
  · intro G
    constructor
    · rintro ⟨pts,lr,rr,ss⟩
      exact ⟨0,(none G pts lr rr ss).symm⟩
    · rintro ⟨d,rfl⟩
      simp

end CriticalLastSlice.TwoPlanes

namespace CriticalExtreme

theorem coordinate_form {A B : Type*} [Fintype A] [Fintype B] :
    ∃ E : (A×B→ℂ) ≃ₗ[ℂ] ((A→ℂ) →ₗ[ℂ] ((B→ℂ) →ₗ[ℂ] ℂ)),
      ∀ H x y,E H x y=∑ ij,(x ij.1*y ij.2)*H ij := by
  classical
  let curry : (A×B→ℂ) ≃ₗ[ℂ] Matrix A B ℂ :=
    { toFun := fun H => Matrix.of fun i j => H (i,j)
      invFun := fun M p => M p.1 p.2
      left_inv := fun H => funext (fun ⟨_,_⟩ => rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E := curry.trans (Matrix.toLinearMap₂' ℂ (S₁:=ℂ) (S₂:=ℂ))
  refine ⟨E,?_⟩
  intro H x y
  change Matrix.toLinearMap₂' ℂ (curry H) x y=_
  rw [Matrix.toLinearMap₂'_apply,Fintype.sum_prod_type]
  simp only [smul_eq_mul,mul_assoc]
  rfl

theorem coordinate_relations {A B T I : Type*} [Fintype A] [Fintype B] [Fintype T]
    (E : (A×B→ℂ) ≃ₗ[ℂ] ((A→ℂ) →ₗ[ℂ] ((B→ℂ) →ₗ[ℂ] ℂ)))
    (eval : ∀ H x y,E H x y=∑ ij,(x ij.1*y ij.2)*H ij)
    (x : I→A→ℂ) (y : I→B→ℂ) (first : T→I) (H : T→A×B→ℂ) :
    ((∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) ∧
     (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) ∧
     (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) ∧ (∑ t,H t)=0) ↔
    ((∀ t s,E (H t) (x s) (y s)=0) ∧
     (∀ t p,E (H t) p (y (first t))=0) ∧
     (∀ t v,E (H t) (x (first t)) v=0) ∧ (∑ t,E (H t))=0) := by
  classical
  have rowEval (t : T) (p : A→ℂ) :
      E (H t) p (y (first t))=∑ i,p i*(∑ j,y (first t) j*H t (i,j)) := by
    rw [eval,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,mul_assoc]
  have colEval (t : T) (v : B→ℂ) :
      E (H t) (x (first t)) v=∑ j,v j*(∑ i,x (first t) i*H t (i,j)) := by
    rw [eval,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc,mul_left_comm]
  constructor
  · rintro ⟨prod,row,col,tot⟩
    exact ⟨fun t s => (eval _ _ _).trans (prod t s),
      (fun t p => by rw [rowEval];simp [row]),(fun t v => by rw [colEval];simp [col]),
      (by rw [← map_sum,tot,map_zero])⟩
  · rintro ⟨prod,row,col,tot⟩
    refine ⟨fun t s => (eval _ _ _).symm.trans (prod t s),?_,?_,?_⟩
    · intro t i
      have z := row t (Pi.single i 1)
      rw [rowEval] at z
      simpa [Pi.single_apply,ite_mul] using z
    · intro t j
      have z := col t (Pi.single j 1)
      rw [colEval] at z
      simpa [Pi.single_apply,ite_mul] using z
    · apply E.injective
      simpa only [map_sum,map_zero] using tot

end CriticalExtreme

namespace CriticalExtreme

private theorem tilt_small_space {U V I T D : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] [Fintype T] (dim : 3≤Module.finrank ℂ V)
    (x : I→U) (y : I→V) (first : T→I) (nz : ∀ t,y (first t)≠0)
    (apart : ∀ t s,t≠s → y (first t)∉Submodule.span ℂ {y (first s)})
    (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))) (inj : Function.Injective F)
    (rank : Module.finrank ℂ D≤1)
    (complete : ∀ f : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
      ((∀ t i,f t (x i) (y i)=0) ∧ (∀ t p,f t p (y (first t))=0) ∧
       (∀ t v,f t (x (first t)) v=0) ∧ (∑ t,f t)=0) ↔ ∃ d,F d=f) :
    ∃ X : I ⊕ Fin (Module.finrank ℂ V-1) → U × ℂ,
    ∃ Y : I ⊕ Fin (Module.finrank ℂ V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ G : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
        (∀ t i,G t (X i) (Y i)=0) → (∀ t p,G t p (Y (.inl (first t)))=0) →
        (∀ t v,G t (X (.inl (first t))) v=0) → (∑ t,G t)=0 → G=0 := by
  obtain ⟨X,Y,R,H,hx,hy,count,_,exactR⟩ := CriticalLastSlice.TwoPlanes.tilted_iterable_step_any
    dim x y first nz apart F inj complete
  have r0 : Module.finrank ℂ R=0 := by omega
  have trivialR : Subsingleton R := (Module.finrank_zero_iff (R:=ℂ) (M:=↥R)).mp r0
  refine ⟨X,Y,hx,hy,?_⟩
  intro G p l r s
  obtain ⟨d,e⟩ := (exactR G).mp ⟨p,l,r,s⟩
  rw [← e,show d=0 from @Subsingleton.elim R trivialR d 0,map_zero]

theorem tilt_of_pinned_relation {U V I T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [Fintype T]
    (dim : 3 ≤ Module.finrank ℂ V) (x : I→U) (y : I→V) (first : T→I)
    (nz : ∀ t,y (first t)≠0)
    (apart : ∀ t s,t≠s → y (first t)∉Submodule.span ℂ {y (first s)})
    (pin : (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) →ₗ[ℂ] ℂ)
    (detect : ∀ F : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
      (∀ t i,F t (x i) (y i)=0) → (∀ t p,F t p (y (first t))=0) →
      (∀ t v,F t (x (first t)) v=0) → (∑ t,F t)=0 → pin F=0 → F=0) :
    ∃ X : I ⊕ Fin (Module.finrank ℂ V-1) → U × ℂ,
    ∃ Y : I ⊕ Fin (Module.finrank ℂ V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ G : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
        (∀ t i,G t (X i) (Y i)=0) → (∀ t p,G t p (Y (.inl (first t)))=0) →
        (∀ t v,G t (X (.inl (first t))) v=0) → (∑ t,G t)=0 → G=0 := by
  classical
  let D : Submodule ℂ (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) :=
    { carrier := {F | (∀ t i,F t (x i) (y i)=0) ∧ (∀ t p,F t p (y (first t))=0) ∧
          (∀ t v,F t (x (first t)) v=0) ∧ (∑ t,F t)=0}
      zero_mem' := by simp
      add_mem' := by
        rintro f g ⟨fp,fl,fr,fs⟩ ⟨gp,gl,gr,gs⟩
        exact ⟨(fun t i => by change f t (x i) (y i)+g t (x i) (y i)=0; rw [fp,gp,add_zero]),
          (fun t p => by change f t p (y (first t))+g t p (y (first t))=0;rw [fl,gl,add_zero]),
          (fun t v => by change f t (x (first t)) v+g t (x (first t)) v=0;rw [fr,gr,add_zero]),
          (by change (∑ t,(f t+g t))=0; rw [Finset.sum_add_distrib,fs,gs,add_zero])⟩
      smul_mem' := by
        rintro c f ⟨fp,fl,fr,fs⟩
        exact ⟨(fun t i => by change c*(f t (x i) (y i))=0;rw [fp,mul_zero]),
          (fun t p => by change c*(f t p (y (first t)))=0;rw [fl,mul_zero]),
          (fun t v => by change c*(f t (x (first t)) v)=0;rw [fr,mul_zero]),
          (by change (∑ t,c • f t)=0; rw [← Finset.smul_sum,fs,smul_zero])⟩ }
  have inj : Function.Injective (pin.comp D.subtype) := by
    intro f g eq
    change pin f.val=pin g.val at eq
    have z : pin (f-g).val=0 := by change pin (f.val-g.val)=0;rw [map_sub,eq,sub_self]
    obtain ⟨p,l,r,s⟩ := (f-g).property
    have dz : f-g=0 := Subtype.ext (detect (f-g).val p l r s z)
    exact sub_eq_zero.mp dz
  have small : Module.finrank ℂ D ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective inj
  have complete (f : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) : ((∀ t i,f t (x i) (y i)=0) ∧ (∀ t p,f t p (y (first t))=0) ∧
      (∀ t v,f t (x (first t)) v=0) ∧ (∑ t,f t)=0) ↔ ∃ d : D,D.subtype d=f :=
    ⟨fun hf => ⟨⟨f,hf⟩,rfl⟩,fun ⟨d,e⟩ => e ▸ d.property⟩
  have into : Function.Injective D.subtype := fun _ _ e => Subtype.ext e
  exact tilt_small_space (D:=↥D) dim x y first nz apart D.subtype into small complete

end CriticalExtreme

namespace CriticalExtreme

theorem square_of_pinned (a : ℕ) (ha : 5≤a) :
    let p := (a-2)*(a-1)
    let m := 2*a-1
    ∀ first : Fin m ↪ Fin p, ∀ x : Fin p→Fin (a-1)→ℂ, ∀ y : Fin p→Fin a→ℂ,
    ∀ t₀ : Fin m, ∀ ij₀ : Fin (a-1) × Fin a,
      (∀ t,x (first t)≠0) → (∀ t s,t≠s → ∀ c : ℂ,x (first t)≠c • x (first s)) →
      (∀ t,y (first t)≠0) → (∀ t s,t≠s → ∀ c : ℂ,y (first t)≠c • y (first s)) →
      (∀ H : Fin m→Fin (a-1) × Fin a→ℂ,
        (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
        (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H t₀ ij₀=0 → H=0) →
      ∃ newMark : Fin m ↪ Fin ((a-1)*(a-1)), ∃ X : Fin ((a-1)*(a-1))→Fin a→ℂ,
      ∃ Y : Fin ((a-1)*(a-1))→Fin a→ℂ,
        (∀ H : Fin m→Fin a × Fin a→ℂ,
          (∀ t s,(∑ ij,(X s ij.1*Y s ij.2)*H t ij)=0) →
          (∀ t i,(∑ j,Y (newMark t) j*H t (i,j))=0) →
          (∀ t j,(∑ i,X (newMark t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
        (∀ t,X (newMark t)≠0) ∧ (∀ t s,t≠s → ∀ c : ℂ,X (newMark t)≠c • X (newMark s)) := by
  classical
  intro p m first x y t₀ ij₀ xnz xsep ynz ysep pinned
  let U := Fin (a-1)→ℂ
  let V := Fin a→ℂ
  obtain ⟨E,ev⟩ := coordinate_form (A:=Fin (a-1)) (B:=Fin a)
  let pin : (Fin m → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) →ₗ[ℂ] ℂ :=
    (LinearMap.proj ij₀).comp (E.symm.toLinearMap.comp (LinearMap.proj t₀))
  have detects (f : Fin m → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) (pts : ∀ t i,f t (x i) (y i)=0)
      (lr : ∀ t p,f t p (y (first t))=0) (rr : ∀ t v,f t (x (first t)) v=0)
      (total : (∑ t,f t)=0) (zero : pin f=0) : f=0 := by
    let H (t : Fin m) := E.symm (f t)
    obtain ⟨outer,row,col,sum⟩ := (coordinate_relations E ev x y first H).mpr (by
      simpa only [H,E.apply_symm_apply] using And.intro pts (And.intro lr (And.intro rr total)))
    have all := pinned H outer row col sum zero
    funext t
    change f t=0
    have hv := congrFun all t
    change E.symm (f t)=0 at hv
    exact E.symm.injective (hv.trans (map_zero _).symm)
  have rankV : Module.finrank ℂ V=a := by simp only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have apart (t s : Fin m) (ne : t≠s) : y (first t)∉Submodule.span ℂ {y (first s)} := by
    intro member
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp member
    exact ysep t s ne c e.symm
  obtain ⟨X,Y,hx,_,direct⟩ := tilt_of_pinned_relation
    (by rw [rankV];omega) x y first ynz apart pin detects
  let S := Fin p ⊕ Fin (Module.finrank ℂ V-1)
  have size : p+(Module.finrank ℂ V-1)=(a-1)*(a-1) := by
    rw [rankV]
    dsimp only [p]
    have id := congrArg (fun t : ℕ => t*(a-1)) (show a-2+1=a-1 by omega)
    nlinarith only [id]
  let ep : S ≃ Fin ((a-1)*(a-1)) := finSumFinEquiv.trans (finCongr size)
  have dim : Module.finrank ℂ (U × ℂ)=a := by
    simp only [U,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_self]
    omega
  let coord := ((Module.finBasis ℂ (U × ℂ)).reindex (finCongr dim)).equivFun
  let tag : Fin m ↪ Fin ((a-1)*(a-1)) := (first.trans Function.Embedding.inl).trans ep.toEmbedding
  let XX (s : Fin ((a-1)*(a-1))) := coord (X (ep.symm s))
  let YY (s : Fin ((a-1)*(a-1))) := Y (ep.symm s)
  have back (t : Fin m) : ep.symm (tag t)=Sum.inl (first t) := ep.symm_apply_apply _
  refine ⟨tag,XX,YY,?_,?_,?_⟩
  · intro H outer row col sum
    obtain ⟨N,evN⟩ := coordinate_form (A:=Fin a) (B:=Fin a)
    let f (t : Fin m) := N (H t)
    obtain ⟨fpt,fl,fr,ft⟩ := (coordinate_relations N evN XX YY tag H).mp ⟨outer,row,col,sum⟩
    let G (t : Fin m) := (f t).comp coord.toLinearMap
    have zero : G=0 := direct G (by
      intro t i
      simpa only [G,f,XX,YY,LinearMap.comp_apply,LinearEquiv.coe_coe,ep.symm_apply_apply] using fpt t (ep i))
      (by
        intro t q
        simpa only [G,f,YY,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using fl t (coord q))
      (by
        intro t v
        simpa only [G,f,XX,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using fr t v)
      (by
        apply LinearMap.ext
        intro q
        have z := congrArg (fun L : (Fin a→ℂ) →ₗ[ℂ] ((Fin a→ℂ) →ₗ[ℂ] ℂ) => L (coord q)) ft
        simpa only [G,f,LinearMap.sum_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.zero_apply] using z)
    funext t
    change H t=0
    apply N.injective
    rw [map_zero]
    apply LinearMap.ext
    intro p
    have v := congrArg (fun fs : Fin m → (U × ℂ) →ₗ[ℂ] ((Fin a→ℂ) →ₗ[ℂ] ℂ) =>
      fs t (coord.symm p)) zero
    simpa only [G,f,LinearMap.comp_apply,LinearEquiv.coe_coe,coord.apply_symm_apply,
      Pi.zero_apply,LinearMap.zero_apply] using v
  · intro t h
    have pre : X (.inl (first t))=0 := coord.injective ((by simpa only [XX,back] using h : coord (X (.inl (first t)))=0).trans (map_zero _).symm)
    have hfst := congrArg Prod.fst pre
    exact xnz t (by simpa only [hx,Prod.fst_zero] using hfst)
  · intro t s ne c eq
    have pre : coord (X (.inl (first t)))=coord (c • X (.inl (first s))) := by
      simpa only [XX,back,map_smul] using eq
    have hpre := coord.injective pre
    rw [hx,hx] at hpre
    exact xsep t s ne c (congrArg Prod.fst hpre)

end CriticalExtreme

namespace CriticalExtreme

theorem separated_square (a : ℕ) (ha : 4≤a) :
    let m := 2*a-1
    let r := (a-1)*(a-1)
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin a→ℂ,
      (∀ H : Fin m→Fin a × Fin a→ℂ,
        (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
        (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
      (∀ t,x (first t)≠0) ∧ (∀ t s,t≠s → ∀ c : ℂ,x (first t)≠c • x (first s)) := by
  by_cases four : a=4
  · subst a
    exact four_square_marked
  have large : 5≤a := by omega
  obtain ⟨first,x,y,t₀,ij₀,xnz,xsep,ynz,ysep,pinned⟩ := pinned_core a large
  exact square_of_pinned a large first x y t₀ ij₀ xnz xsep ynz ysep pinned

theorem extreme_marked_batch (a : ℕ) (ha : 4≤a) :
    let b := 3*a-2
    let m := 2*a-1
    let r := (a-1)*(b-1)-1
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ,
    ∀ H : Fin m→Fin a × Fin b→ℂ,
      (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
      (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨mark,x,y,old,nz,apart⟩ := separated_square a ha
  have noSpan (i j : Fin (2*a-1)) (ne : i≠j) : x (mark i)∉Submodule.span ℂ {x (mark j)} := by
    intro h
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
    exact apart i j ne c e.symm
  have done := CriticalLastSlice.TwoPlanes.Cross.split_marked (a:=a) (b:=a) (w:=2*a-2) (m:=2*a-1)
    (by omega) (by omega) (by omega) (by omega) mark x y old nz noSpan
  rwa [show a+(2*a-2)=3*a-2 by omega] at done

end CriticalExtreme

namespace CriticalDoubleTilt

def Normal {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (H : Fin a × Fin b → ℂ) : Prop :=
  (∀ t, ∑ ij : Fin a × Fin b,(x t ij.1*y t ij.2)*H ij=0) ∧
    (∀ i, ∑ j,y s j*H (i,j)=0) ∧ (∀ j, ∑ i,x s i*H (i,j)=0)

def Direct {a b r k : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (e : Fin k → Fin r) : Prop :=
  ∀ F : Fin k → Fin a × Fin b → ℂ, (∀ i, Normal x y (e i) (F i)) → (∑ i,F i)=0 → F=0

end CriticalDoubleTilt

namespace CriticalLargeAxis

open MvPolynomial

private lemma rank_polynomial {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p : V → ℂ) (hi : Function.Injective (M.map (eval p)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q≠0 ∧ ∀ u : V → ℂ, eval u Q≠0 → Function.Injective (M.map (eval u)).mulVec := by
  classical
  let A := M.map (eval p)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hL
  let P := B.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ)
  have spec (u : V → ℂ) : eval u (P*M).det = (B*M.map (eval u)).det := by
    have hP : P.map (eval u)=B := by ext; simp [P,Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hP]
  have one : eval p (P*M).det=1 := (spec p).trans ((congrArg Matrix.det left).trans Matrix.det_one)
  refine ⟨(P*M).det,fun h => zero_ne_one (by simpa only [h,map_zero] using one),?_⟩
  intro u hu
  have nz : (B*M.map (eval u)).det≠0 := (spec u) ▸ hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x y he
  apply hinj
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

private lemma old_polynomial {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    (e : Q ↪ P) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : Q → A×B → ℂ,
        (∀ t s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H t ij)=0) →
        (∀ t i, (∑ j, p (e t,.inr j)*H t (i,j))=0) →
        (∀ t j, (∑ i, p (e t,.inl i)*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := (Q × (P ⊕ (A ⊕ B))) ⊕ (A × B)
  let Col := Q × (A × B)
  let M : Matrix Row Col (MvPolynomial V ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)
  let D (x : P → A → ℂ) (y : P → B → ℂ) : Prop := ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔
      D (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j)) := by
    apply LastSliceBatch.stack_injective_iff e (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j))
    intro row col
    change eval p (M row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [M,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [M,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [M,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [M,he]
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

private lemma projective_polynomial {P I V : Type*} [Fintype P] (coord : P → I → V)
    (i₀ i₁ : I) (p₀ : V → ℂ) (one : ∀ t, p₀ (coord t i₀)=1)
    (different : Function.Injective (fun t => p₀ (coord t i₁))) :
    ∃ C : MvPolynomial V ℂ, C≠0 ∧ ∀ p : V → ℂ, eval p C≠0 →
      (∀ t, (fun i => p (coord t i))≠0) ∧
      ∀ t s, t≠s → ∀ c : ℂ, (fun i => p (coord t i))≠c • (fun i => p (coord s i)) := by
  classical
  let U := {ts : P×P // ts.1≠ts.2}
  let delta (z : U) : MvPolynomial V ℂ :=
    X (coord z.val.1 i₀)*X (coord z.val.2 i₁)-X (coord z.val.1 i₁)*X (coord z.val.2 i₀)
  let C : MvPolynomial V ℂ := (∏ t : P, X (coord t i₀))*(∏ z : U, delta z)
  have goodDelta (z : U) : eval p₀ (delta z) ≠ 0 := by
    simp only [delta,map_sub,map_mul,eval_X,one,one_mul,mul_one]
    exact sub_ne_zero.mpr (different.ne (Ne.symm z.property))
  have nonzero : eval p₀ C≠0 := by
    simp only [C,map_mul,map_prod,eval_X,one,Finset.prod_const_one,one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => goodDelta z
  refine ⟨C,fun h => nonzero (by rw [h,map_zero]),?_⟩
  intro p hp
  simp only [C,map_mul,map_prod,eval_X] at hp
  obtain ⟨lead,pairs⟩ := mul_ne_zero_iff.mp hp
  refine ⟨fun t ht => Finset.prod_ne_zero_iff.mp lead t (Finset.mem_univ _) (congrFun ht i₀),?_⟩
  intro t s hts c eq
  apply Finset.prod_ne_zero_iff.mp pairs (⟨(t,s),hts⟩ : U) (Finset.mem_univ _)
  have h₀ : p (coord t i₀)=c*p (coord s i₀) := congrFun eq i₀
  have h₁ : p (coord t i₁)=c*p (coord s i₁) := congrFun eq i₁
  simp only [delta,map_sub,map_mul,eval_X,h₀,h₁]
  ring

lemma separated_realization {a b r m : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (first : Fin m ↪ Fin r)
    (one : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      CriticalDoubleTilt.Direct x y first) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      CriticalDoubleTilt.Direct x y first ∧
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) := by
  classical
  obtain ⟨P,Pnz,works⟩ := old_polynomial first (by
    obtain ⟨x,y,direct⟩ := one
    exact ⟨x,y,fun F pr le ri => direct F (fun t => ⟨pr t,le t,ri t⟩)⟩)
  let V := Fin r × (Fin a ⊕ Fin b)
  let xi (s : Fin r) (i : Fin a) : V := (s,.inl i)
  let yi (s : Fin r) (j : Fin b) : V := (s,.inr j)
  let i₀ : Fin a := ⟨0,by omega⟩
  let i₁ : Fin a := ⟨1,by omega⟩
  let j₀ : Fin b := ⟨0,by omega⟩
  let j₁ : Fin b := ⟨1,by omega⟩
  let test (q : V) : ℂ := q.2.elim (fun i => if i.val=0 then 1 else (q.1.val : ℂ))
    (fun j => if j.val=0 then 1 else (q.1.val : ℂ))
  have inj : Function.Injective (fun (s : Fin r) => (s.val : ℂ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨S,Snz,xGood⟩ := projective_polynomial xi i₀ i₁ test (fun _ => rfl) (by
    simpa [test,xi,i₁] using inj)
  obtain ⟨T,Tnz,yGood⟩ := projective_polynomial yi j₀ j₁ test (fun _ => rfl) (by
    simpa [test,yi,j₁] using inj)
  obtain ⟨p,hp⟩ : ∃ p : V → ℂ, eval p (P*S*T)≠0 := by
    by_contra! vanish
    exact (mul_ne_zero (mul_ne_zero Pnz Snz) Tnz) (MvPolynomial.funext fun p => by rw [vanish p,map_zero])
  simp only [map_mul,mul_ne_zero_iff] at hp
  obtain ⟨⟨pP,pS⟩,pT⟩ := hp
  obtain ⟨xn,xd⟩ := xGood p pS
  obtain ⟨yn,yd⟩ := yGood p pT
  refine ⟨fun s i => p (xi s i),fun s j => p (yi s j),?_,fun t => xn (first t),
    fun t s h => xd _ _ (fun z => h (first.injective z)),fun t => yn (first t),
    fun t s h => yd _ _ (fun z => h (first.injective z))⟩
  intro F normals sum
  exact works p pP F (fun t => (normals t).1) (fun t => (normals t).2.1)
    (fun t => (normals t).2.2) sum

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt

lemma split_ordinary {a b w m r : ℕ} (ha : 3 ≤ a) (hw : 0<w) (hm : m ≤ w+1)
    (first : Fin m ↪ Fin r) (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (old : Direct x y first) (nz : ∀ t, x (first t)≠0)
    (sep : ∀ s t : Fin m, s≠t → x (first s) ∉ Submodule.span ℂ {x (first t)}) :
    let n := r+((a-1)*w-1)
    ∃ label : Fin m ↪ Fin n, ∃ X : Fin n → Fin a → ℂ, ∃ Y : Fin n → Fin (b+w) → ℂ,
      Direct X Y label := by
  classical
  intro n
  let c := (a-1)*w-1
  let S := Fin r ⊕ Fin c
  let J := Fin b ⊕ Fin w
  let e : J ≃ Fin (b+w) := finSumFinEquiv
  let f : S ≃ Fin n := finSumFinEquiv
  let label : Fin m ↪ Fin n := {
    toFun := fun t => f (.inl (first t))
    inj' := fun _ _ he => first.injective (Sum.inl.inj (f.injective he)) }
  have first_back (t : Fin m) : f.symm (label t)=Sum.inl (first t) := f.symm_apply_apply _
  obtain ⟨xc,yc,cross⟩ := CriticalLastSlice.TwoPlanes.Cross.exists_cross_width ha hw hm (fun t => x (first t)) nz sep
  let XX : S → Fin a → ℂ := Sum.elim x xc
  let YY : S → J → ℂ := Sum.elim (fun s => Sum.elim (y s) (fun _ => 0))
                                     (fun s => Sum.elim (fun _ => 0) (yc s))
  refine ⟨label,fun s => XX (f.symm s),fun s j => YY (f.symm s) (e.symm j),?_⟩
  intro H normal sum
  have prod (t : Fin m) := (normal t).1
  have rows (t : Fin m) := (normal t).2.1
  have cols (t : Fin m) := (normal t).2.2
  let left (t : Fin m) (ij : Fin a × Fin b) := H t (ij.1,e (.inl ij.2))
  let right (t : Fin m) (ij : Fin a × Fin w) := H t (ij.1,e (.inr ij.2))
  have both (t : Fin m) (s : S) :
      ∑ i,∑ j : J,(XX s i*YY s j)*H t (i,e j)=0 := by
    have h := prod t (f s)
    rw [Fintype.sum_prod_type] at h
    simp only [Equiv.symm_apply_apply] at h
    calc
      _ = ∑ i,∑ j : Fin (b+w),(XX s i*YY s (e.symm j))*H t (i,j) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun j => (XX s i*YY s (e.symm j))*H t (i,j))
      _ = 0 := h
  have left_prod (t : Fin m) (s : Fin r) :
      ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*left t ij=0 := by
    simpa only [left,J,Fintype.sum_prod_type,Fintype.sum_sum_type,XX,YY,Sum.elim_inl,Sum.elim_inr,
      mul_zero,zero_mul,Finset.sum_const_zero,add_zero] using both t (.inl s)
  have right_prod (t : Fin m) (s : Fin c) :
      ∑ ij : Fin a × Fin w,(xc s ij.1*yc s ij.2)*right t ij=0 := by
    simpa only [right,J,Fintype.sum_prod_type,Fintype.sum_sum_type,XX,YY,Sum.elim_inl,Sum.elim_inr,
      mul_zero,zero_mul,Finset.sum_const_zero,zero_add] using both t (.inr s)
  have row (t : Fin m) (i : Fin a) : ∑ j, y (first t) j*left t (i,j)=0 := by
    have h := rows t i
    rw [← e.sum_comp] at h
    simpa only [left,J,first_back,Equiv.symm_apply_apply,Fintype.sum_sum_type,
      YY,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero] using h
  have lcol (t : Fin m) (j : Fin b) : ∑ i, x (first t) i*left t (i,j)=0 := by
    simpa only [left,XX,first_back,Equiv.symm_apply_apply,Sum.elim_inl]
      using cols t (e (.inl j))
  have rcol (t : Fin m) (j : Fin w) : ∑ i, x (first t) i*right t (i,j)=0 := by
    simpa only [right,XX,first_back,Equiv.symm_apply_apply,Sum.elim_inl]
      using cols t (e (.inr j))
  have left_sum : ∑ t,left t=0 := by
    funext ij
    simpa only [Finset.sum_apply,left,Pi.zero_apply] using congrFun sum (ij.1,e (.inl ij.2))
  have right_sum : ∑ t,right t=0 := by
    funext ij
    simpa only [Finset.sum_apply,right,Pi.zero_apply] using congrFun sum (ij.1,e (.inr ij.2))
  have lz := old left (fun t => ⟨left_prod t,row t,lcol t⟩) left_sum
  have rz := cross right right_prod rcol right_sum
  funext t ij
  obtain ⟨i,j⟩ := ij
  obtain ⟨u|v,rfl⟩ := e.surjective j
  · exact congrFun (congrFun lz t) (i,u)
  · exact congrFun (congrFun rz t) (i,v)

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt

private lemma clip_direct {a b r k m : ℕ} (hm : m ≤ k) (first : Fin k ↪ Fin r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (direct : Direct x y first) :
    Direct x y ((Fin.castLEEmb hm).trans first) := by
  classical
  let f := Fin.castLEEmb hm
  let C := (Set.range f)ᶜ
  let e : Fin m ⊕ C ≃ Fin k := (Equiv.sumCongr f.toEquivRange (Equiv.refl C)).trans (Equiv.Set.sumCompl _)
  have el (t : Fin m) : e (.inl t)=f t := rfl
  intro H normals total
  let F (s : Fin k) : Fin a × Fin b → ℂ := (e.symm s).elim H (fun _ => 0)
  have fl (t : Fin m) : F (e (.inl t))=H t := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inl]
  have fr (t : C) : F (e (.inr t))=0 := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inr]
  have normal (t : Fin k) : Normal x y (first t) (F t) := by
    obtain ⟨t|t,rfl⟩ := e.surjective t
    · rw [fl,el]
      exact normals t
    · rw [fr]
      simp [CriticalDoubleTilt.Normal]
  have sum : (∑ t,F t)=0 := by
    rw [←e.sum_comp F,Fintype.sum_sum_type]
    simpa only [fl,fr,Finset.sum_const_zero,add_zero] using total
  have zero := direct F normal sum
  funext t ij
  exact congrFun ((fl t).symm.trans (congrFun zero (e (.inl t)))) ij

private lemma reverse_direct {a b r m : ℕ} (first : Fin m ↪ Fin r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (direct : Direct x y first) :
    Direct y x first := by
  intro H normals total
  let F (t : Fin m) (ij : Fin a × Fin b) := H t ij.swap
  have normal (t : Fin m) : Normal x y (first t) (F t) := by
    refine ⟨?_,fun i => (normals t).2.2 i,fun j => (normals t).2.1 j⟩
    intro s
    have eq := (normals t).1 s
    rw [← (Equiv.prodComm (Fin a) (Fin b)).sum_comp] at eq
    simpa only [F,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,mul_comm] using eq
  have sum : (∑ t,F t)=0 := by
    funext ij
    simpa only [Finset.sum_apply,F,Pi.zero_apply] using congrFun total ij.swap
  have zero := direct F normal sum
  funext t ij
  exact congrFun (congrFun zero t) ij.swap

end CriticalLargeAxis

namespace CriticalLargeAxis

theorem ordinary_step_sizes {h a b : ℕ} (hh : 2 ≤ h)
    (ha : (h+1)*h+2 ≤ a) (hab : a ≤ b) :
    let w := (a+b-2)/(h+1)
    let c := b-w
    let core := (a-1)*(c-1)+1-h
    let full := (a-1)*(b-1)+1-(h+1)
    0<w ∧ c+w=b ∧ h*(h-1)+2≤a ∧ h*(h-1)+2≤c ∧
      w+1 ≤ 1+(a+c-2)/h ∧ core+((a-1)*w-1)=full := by
  intro w c core full
  have base : (h+1)*h+2=h*(h-1)+2+2*h := by
    have split := congrArg (fun t : ℕ => h*t) (Nat.sub_add_cancel (show 1 ≤ h by omega))
    nlinarith only [split]
  have step := Nat.mul_le_mul_left (h+1) (show 1 ≤ h by omega)
  simp only [Nat.mul_one] at step
  have numerator := Nat.sub_add_cancel (show 2 ≤ a+b by omega)
  have positive : 1 ≤ w := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by simpa only [Nat.one_mul] using (show h+1 ≤ a+b-2 by omega))
  obtain ⟨p,bp⟩ := Nat.exists_eq_add_of_le (ha.trans hab)
  have cap : w < 2*h+p+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have linear := Nat.mul_le_mul_left p (show 1 ≤ h by omega)
    simp only [Nat.mul_one] at linear
    nlinarith only [hab,bp,numerator,hh,linear]
  have head : h*(h-1)+2 ≤ a := by omega
  have room : h*(h-1)+2 ≤ c := by dsimp only [c]; omega
  have join : c+w=b := by dsimp only [c]; omega
  have budget := Nat.div_mul_le_self (a+b-2) (h+1)
  change w*(h+1) ≤ a+b-2 at budget
  have exactCore := Nat.sub_add_cancel (show 2 ≤ a+c by omega)
  have pay : w*h ≤ a+c-2 := by nlinarith only [budget,join,numerator,exactCore]
  have localRoom : w ≤ (a+c-2)/h := (Nat.le_div_iff_mul_le (by omega)).mpr pay
  have large (t : ℕ) (side : 2 ≤ t) : h ≤ (a-1)*(t-1) := by
    have amount := Nat.mul_le_mul_left (a-1) (show 1 ≤ t-1 by omega)
    simp only [Nat.mul_one] at amount
    omega
  have paired : 1 ≤ (a-1)*w := by
    exact Nat.mul_pos (by omega) positive
  have coreCount := Nat.sub_add_cancel (show h ≤ (a-1)*(c-1)+1 by have := large c (by omega); omega)
  have fullCount := Nat.sub_add_cancel (show h+1 ≤ (a-1)*(b-1)+1 by have := large b (by omega); omega)
  have extraCount := Nat.sub_add_cancel paired
  have distribute : (a-1)*(b-1)=(a-1)*(c-1)+(a-1)*w := by
    rw [show b-1=c-1+w by omega, Nat.mul_add]
  refine ⟨positive,join,head,room,by omega,?_⟩
  dsimp only [core,full]
  omega

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt

private lemma two_base {a b : ℕ} (ha : 4 ≤ a) (order : a ≤ b) :
    let r := (a-1)*(b-1)+1-2
    let k := 1+(a+b-2)/2
    ∃ first : Fin k ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      Direct x y first := by
  dsimp only
  rw [show (a-1)*(b-1)+1-2=(a-1)*(b-1)-1 by omega,show 1+(a+b-2)/2=(a+b)/2 by omega]
  by_cases extreme : b+2=3*a
  · obtain rfl : b=3*a-2 := by omega
    rw [show (a+(3*a-2))/2=2*a-1 by omega]
    obtain ⟨first,x,y,old⟩ := CriticalExtreme.extreme_marked_batch a ha
    exact ⟨first,x,y,fun H normals => old H (fun t => (normals t).1)
      (fun t => (normals t).2.1) (fun t => (normals t).2.2)⟩
  · obtain ⟨first,x,y,old⟩ := CriticalSquareFlows.ordinary_markings ha order (fun h => (extreme h).elim)
    exact ⟨first,x,y,fun H normals => old H (fun t => (normals t).1)
      (fun t => (normals t).2.1) (fun t => (normals t).2.2)⟩

private lemma all_ordinary (h : ℕ) (hh : 2 ≤ h) :
    ∀ a b : ℕ, h*(h-1)+2 ≤ a → h*(h-1)+2 ≤ b →
      let r := (a-1)*(b-1)+1-h
      let m := 1+(a+b-2)/h
      ∃ first : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
        Direct x y first := by
  let Marked (a b r m : ℕ) := ∃ first : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ,
    ∃ y : Fin r → Fin b → ℂ, Direct x y first
  let Good (h a b : ℕ) := Marked a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h)
  change ∀ a b, h*(h-1)+2 ≤ a → h*(h-1)+2 ≤ b → Good h a b
  have transpose (l a b : ℕ) (one : Good l a b) : Good l b a := by
    change Marked b a ((b-1)*(a-1)+1-l) (1+(b+a-2)/l)
    rw [Nat.mul_comm (b-1) (a-1),Nat.add_comm b a]
    obtain ⟨first,x,y,direct⟩ := one
    exact ⟨first,y,x,reverse_direct first x y direct⟩
  induction h,hh using Nat.le_induction with
  | base =>
    intro a b ha hb
    rcases le_total a b with le|le
    · exact two_base ha le
    · exact transpose 2 b a (two_base hb le)
  | succ h hh ih =>
    have ordered (a b : ℕ) (ha : (h+1)*h+2 ≤ a) (hab : a ≤ b) : Good (h+1) a b := by
      let w := (a+b-2)/(h+1)
      let c := b-w
      let core := (a-1)*(c-1)+1-h
      let full := (a-1)*(b-1)+1-(h+1)
      obtain ⟨positive,axis,oldA,oldC,capacity,pointCount⟩ := ordinary_step_sizes hh ha hab
      obtain ⟨old,x,y,direct⟩ := ih a c oldA oldC
      let pick : Fin (w+1) ↪ Fin core := (Fin.castLEEmb capacity).trans old
      have restricts : Direct x y pick := clip_direct capacity old x y direct
      have side : 3 ≤ a := by
        have ht : 0<(h+1)*h := Nat.mul_pos (by omega) (by omega)
        omega
      have cside : 2 ≤ c := by omega
      obtain ⟨X,Y,d,nz,apart,_,_⟩ := separated_realization (by omega : 2≤a) cside pick ⟨x,y,restricts⟩
      have outside (i j : Fin (w+1)) (ne : i≠j) : X (pick i) ∉ Submodule.span ℂ {X (pick j)} := by
        intro mem
        obtain ⟨z,eq⟩ := Submodule.mem_span_singleton.mp mem
        exact apart i j ne z eq.symm
      have got := split_ordinary (a:=a) (b:=c) (w:=w) (r:=core) side positive le_rfl pick X Y d nz outside
      change Marked a (c+w) (core+((a-1)*w-1)) (w+1) at got
      rw [show c+w=b from axis,show core+((a-1)*w-1)=full from pointCount] at got
      change Marked a b full (1+w)
      rwa [Nat.add_comm 1 w]
    intro a b ha hb
    change (h+1)*h+2 ≤ a at ha
    change (h+1)*h+2 ≤ b at hb
    rcases le_total a b with le|le
    · exact ordered a b ha le
    · exact transpose (h+1) b a (ordered b a hb le)

theorem ordinary_marking (h a b : ℕ) (hh : 2 ≤ h)
    (ha : h*(h-1)+2 ≤ a) (hb : h*(h-1)+2 ≤ b) :
    let r := (a-1)*(b-1)+1-h
    let m := 1+(a+b-2)/h
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ H : Fin m → Fin a × Fin b → ℂ,
        (∀ t s, (∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) := by
  intro r m
  obtain ⟨first,old⟩ := all_ordinary h hh a b ha hb
  obtain ⟨x,y,ind,nx,dx,ny,dy⟩ := separated_realization (by omega : 2≤a) (by omega : 2≤b) first old
  refine ⟨first,x,y,?_,nx,dx,ny,dy⟩
  exact fun H pr le ri => ind H (fun t => ⟨pr t,le t,ri t⟩)

theorem ordinary_raw (h a b : ℕ) (hh : 2 ≤ h)
    (ha : h*(h-1)+2 ≤ a) (hb : h*(h-1)+2 ≤ b) :
    let r := (a-1)*(b-1)+1-h
    let m := 1+(a+b-2)/h
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ H : Fin m → Fin a × Fin b → ℂ,
        (∀ t s, (∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨first,x,y,direct,_,_,_,_⟩ := ordinary_marking h a b hh ha hb
  exact ⟨first,x,y,direct⟩

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt

lemma restrict_marked_normals {a b r k m : ℕ} (hm : m ≤ k) (first : Fin k ↪ Fin r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (direct : Direct x y first) :
    Direct x y ((Fin.castLEEmb hm).trans first) := by
  classical
  let f := Fin.castLEEmb hm
  let C := (Set.range f)ᶜ
  let e : Fin m ⊕ C ≃ Fin k := (Equiv.sumCongr f.toEquivRange (Equiv.refl C)).trans (Equiv.Set.sumCompl _)
  have el (t : Fin m) : e (.inl t)=f t := rfl
  intro H normals total
  let F (s : Fin k) : Fin a × Fin b → ℂ := (e.symm s).elim H (fun _ => 0)
  have fl (t : Fin m) : F (e (.inl t))=H t := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inl]
  have fr (t : C) : F (e (.inr t))=0 := by simp only [F,Equiv.symm_apply_apply,Sum.elim_inr]
  have normal (t : Fin k) : Normal x y (first t) (F t) := by
    obtain ⟨t|t,rfl⟩ := e.surjective t
    · rw [fl,el]
      exact normals t
    · rw [fr]
      simp [CriticalDoubleTilt.Normal]
  have sum : (∑ t,F t)=0 := by
    rw [←e.sum_comp F,Fintype.sum_sum_type]
    simpa only [fl,fr,Finset.sum_const_zero,add_zero] using total
  have zero := direct F normal sum
  funext t ij
  exact congrFun ((fl t).symm.trans (congrFun zero (e (.inl t)))) ij

lemma transpose_marked_normals {a b r m : ℕ} (first : Fin m ↪ Fin r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (direct : Direct x y first) :
    Direct y x first := by
  intro H normals total
  let F (t : Fin m) (ij : Fin a × Fin b) := H t ij.swap
  have normal (t : Fin m) : Normal x y (first t) (F t) := by
    refine ⟨?_,fun i => (normals t).2.2 i,fun j => (normals t).2.1 j⟩
    intro s
    have eq := (normals t).1 s
    rw [← (Equiv.prodComm (Fin a) (Fin b)).sum_comp] at eq
    simpa only [F,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,mul_comm] using eq
  have sum : (∑ t,F t)=0 := by
    funext ij
    simpa only [Finset.sum_apply,F,Pi.zero_apply] using congrFun total ij.swap
  have zero := direct F normal sum
  funext t ij
  exact congrFun (congrFun zero t) ij.swap

end CriticalLargeAxis

namespace LastSliceBatch

theorem permutation_of_markings {G S : Type*} [Fintype G] [Fintype S]
    (first second : G ↪ S) : ∃ e : S ≃ S, ∀ g, e (first g)=second g := by
  classical
  let F := Set.range first
  let T := Set.range second
  let inner : F ≃ T := first.toEquivRange.symm.trans second.toEquivRange
  let outer : (Fᶜ : Set S) ≃ (Tᶜ : Set S) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,Fintype.card_congr inner])
  let e := (Equiv.Set.sumCompl F).symm.trans ((Equiv.sumCongr inner outer).trans (Equiv.Set.sumCompl T))
  refine ⟨e,fun g => ?_⟩
  have mem : first g ∈ F := ⟨g,rfl⟩
  dsimp only [e,Equiv.trans_apply]
  rw [Equiv.Set.sumCompl_symm_apply_of_mem mem]
  change ((second.toEquivRange (first.toEquivRange.symm (first.toEquivRange g)) : T) : S) = second g
  rw [Equiv.symm_apply_apply]
  rfl

end LastSliceBatch

namespace LastSliceBatch

open MvPolynomial

private lemma injectivity_polynomial {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p : V → ℂ) (hi : Function.Injective (M.map (eval p)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q≠0 ∧ ∀ u : V → ℂ, eval u Q≠0 → Function.Injective (M.map (eval u)).mulVec := by
  classical
  let A := M.map (eval p)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hL
  let P := B.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ)
  have spec (u : V → ℂ) : eval u (P*M).det = (B*M.map (eval u)).det := by
    have hP : P.map (eval u)=B := by ext; simp [P,Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hP]
  have one : eval p (P*M).det=1 := (spec p).trans ((congrArg Matrix.det left).trans Matrix.det_one)
  refine ⟨(P*M).det,fun h => zero_ne_one (by simpa only [h,map_zero] using one),?_⟩
  intro u hu
  have nz : (B*M.map (eval u)).det≠0 := (spec u) ▸ hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x y he
  apply hinj
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

lemma common_injective {G V : Type*} [Fintype G] {U W : G → Type*}
    [∀ g,Fintype (U g)] [∀ g,Fintype (W g)]
    (M : ∀ g,Matrix (U g) (W g) (MvPolynomial V ℂ))
    (h : ∀ g, ∃ u : V → ℂ, Function.Injective ((M g).map (eval u)).mulVec) :
    ∃ u : V → ℂ, ∀ g,Function.Injective ((M g).map (eval u)).mulVec := by
  classical
  choose u hu using h
  choose Q hn hgood using fun g => injectivity_polynomial (M g) (u g) (hu g)
  have hprod : (∏ g,Q g)≠0 := Finset.prod_ne_zero_iff.mpr fun g _ => hn g
  obtain ⟨z,hz⟩ : ∃ z : V → ℂ,eval z (∏ g,Q g)≠0 := by
    by_contra! he
    exact hprod (MvPolynomial.funext fun z => by rw [he z,map_zero])
  have hval : (∏ g, eval z (Q g))≠0 := by simpa only [map_prod] using hz
  exact ⟨z,fun g => hgood g z (Finset.prod_ne_zero_iff.mp hval g (Finset.mem_univ g))⟩

end LastSliceBatch

namespace CriticalNormalPackets

export CriticalDoubleTilt (Normal Direct)

abbrev Tags (u m v : ℕ) := (Fin u × Fin m) ⊕ Fin v

def Detect {a b r h : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (s : Fin r) (uv : Fin h → Fin a × Fin b) : Prop :=
  ∀ H, Normal x y s H → (∀ j,H (uv j)=0) → H=0

private theorem normal_zero {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) :
    Normal x y s 0 := by simp [Normal]

private theorem normal_add {a b r : ℕ} {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ} {s : Fin r}
    {F G : Fin a × Fin b → ℂ} (f : Normal x y s F) (g : Normal x y s G) : Normal x y s (F+G) := by
  refine ⟨fun t => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.1,g.1,zero_add]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.2.1,g.2.1,zero_add]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,f.2.2,g.2.2,zero_add]

private theorem normal_smul {a b r : ℕ} {x : Fin r → Fin a → ℂ} {y : Fin r → Fin b → ℂ} {s : Fin r}
    {F : Fin a × Fin b → ℂ} (z : ℂ) (f : Normal x y s F) : Normal x y s (z • F) := by
  refine ⟨fun t => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.2.1,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← Finset.mul_sum,f.2.2,mul_zero]

def relationSpace {a b r u m v : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (mark : Tags u m v → Fin r) : Submodule ℂ (Tags u m v → Fin a × Fin b → ℂ) where
  carrier := {F | (∀ t,Normal x y (mark t) (F t)) ∧
    ∀ i : Fin u, (∑ j : Fin m,F (.inl (i,j)))+(∑ s : Fin v,F (.inr s))=0}
  zero_mem' := ⟨fun t => normal_zero x y _,by simp⟩
  add_mem' := by
    intro F G f g
    refine ⟨fun t => normal_add (f.1 t) (g.1 t),fun i => ?_⟩
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    rw [add_add_add_comm,f.2 i,g.2 i,zero_add]
  smul_mem' := by
    intro z F f
    refine ⟨fun t => normal_smul z (f.1 t),fun i => ?_⟩
    simp only [Pi.smul_apply,← Finset.smul_sum,← smul_add,f.2 i,smul_zero]

theorem relation_bounds {a b r u m v h : ℕ} {D : Type*} [AddCommGroup D] [Module ℂ D]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mark : Tags u m v → Fin r)
    (uv : Fin v → Fin h → Fin a × Fin b)
    (exc : ∀ i : Fin u,Direct x y (fun j : Fin m => mark (.inl (i,j))))
    (shared : Direct x y (fun s : Fin v => mark (.inr s)))
    (detect : ∀ s : Fin v,Detect x y (mark (.inr s)) (uv s))
    (F : D →ₗ[ℂ] (Tags u m v → Fin a × Fin b → ℂ)) (inj : Function.Injective F)
    (normal : ∀ d t,Normal x y (mark t) (F d t))
    (sum : ∀ d (i : Fin u), (∑ j : Fin m,F d (.inl (i,j)))+(∑ s : Fin v,F d (.inr s))=0) :
    Module.finrank ℂ D ≤ h*v ∧ (∀ (i : Fin u) d,(∀ j : Fin m,F d (.inl (i,j))=0) → d=0) := by
  classical
  have vanish (d : D) (zero : ∀ s : Fin v,F d (.inr s)=0) : d=0 := by
    have rows (i : Fin u) := exc i (fun j => F d (.inl (i,j))) (fun j => normal _ _)
      (by simpa only [zero,Finset.sum_const_zero,add_zero] using sum d i)
    apply inj
    rw [map_zero]
    funext t
    rcases t with ⟨i,j⟩|s
    · exact congrFun (rows i) j
    · exact zero s
  let readout : D →ₗ[ℂ] (Fin h × Fin v → ℂ) := LinearMap.pi fun q =>
    (LinearMap.proj (uv q.2 q.1)).comp ((LinearMap.proj (.inr q.2)).comp F)
  have hi : Function.Injective readout := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro d eq
    exact vanish d fun s => detect s _ (normal _ _) (fun j => congrFun eq (j,s))
  refine ⟨by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi,?_⟩
  intro i d zero
  have trace : (∑ s : Fin v,F d (.inr s))=0 := by
    simpa only [zero,Finset.sum_const_zero,zero_add] using sum d i
  have all := shared (fun s => F d (.inr s)) (fun s => normal _ _) trace
  exact vanish d fun s => congrFun all s

end CriticalNormalPackets

namespace CriticalNormalPackets

theorem grid_shared_specimen {a b r h : ℕ} (s : Fin r) (level : r=a*b+1-h) :
    ∃ uv : Fin h → Fin (a+1) × Fin (b+1),
    ∃ x : Fin r → Fin (a+1) → ℂ, ∃ y : Fin r → Fin (b+1) → ℂ, Detect x y s uv := by
  classical
  let P := {t : Fin r // t≠s}
  have cP : Fintype.card P=r-1 := by
    change Fintype.card {t : Fin r // ¬ t=s}=r-1
    rw [Fintype.card_subtype_compl]
    simp
  have c : Fintype.card (P ⊕ Fin h)=Fintype.card (Fin a × Fin b) := by
    rw [Fintype.card_sum,Fintype.card_prod,cP,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have := s.isLt
    omega
  let E : (P ⊕ Fin h) ≃ (Fin a × Fin b) := Fintype.equivOfCardEq c
  let cell (u : P ⊕ Fin h) := ((E u).1.succ,(E u).2.succ)
  let ij (t : Fin r) : Fin (a+1) × Fin (b+1) := if h : t=s then (0,0) else cell (.inl ⟨t,h⟩)
  let x (t : Fin r) : Fin (a+1) → ℂ := Pi.single (ij t).1 1
  let y (t : Fin r) : Fin (b+1) → ℂ := Pi.single (ij t).2 1
  refine ⟨fun q => cell (.inr q),x,y,?_⟩
  intro H normal missing
  have sampled (t : Fin r) : H (ij t)=0 := by
    simpa [x,y,Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite] using normal.1 t
  have top (j : Fin (b+1)) : H (0,j)=0 := by
    simpa [x,ij,Pi.single_apply,ite_mul] using normal.2.2 j
  have side (i : Fin (a+1)) : H (i,0)=0 := by
    simpa [y,ij,Pi.single_apply,ite_mul] using normal.2.1 i
  funext z
  obtain ⟨i,j⟩ := z
  change H (i,j)=0
  refine Fin.cases (top j) (fun i => ?_) i
  refine Fin.cases (side i.succ) (fun j => ?_) j
  obtain ⟨u,hu⟩ := E.surjective (i,j)
  cases u with
  | inl t =>
    have ht : ij t.val=cell (.inl t) := dif_neg t.property
    simpa only [ht,cell,hu] using sampled t.val
  | inr q => simpa only [cell,hu] using missing q

end CriticalNormalPackets

namespace CriticalNormalPackets

open MvPolynomial

private abbrev Vars (a b r : ℕ) := Fin r × (Fin a ⊕ Fin b)

private abbrev XY {a b r : ℕ} (p : Vars a b r → ℂ) (s : Fin r) (i : Fin a) : ℂ := p (s,.inl i)

private abbrev YY {a b r : ℕ} (p : Vars a b r → ℂ) (s : Fin r) (j : Fin b) : ℂ := p (s,.inr j)

private abbrev DR (a b r k : ℕ) := (Fin k × (Fin r ⊕ (Fin a ⊕ Fin b))) ⊕ (Fin a × Fin b)

private abbrev DC (a b k : ℕ) := Fin k × (Fin a × Fin b)

private abbrev SR (a b r h : ℕ) := Fin r ⊕ (Fin a ⊕ (Fin b ⊕ Fin h))

private noncomputable def dm {a b r k : ℕ} (e : Fin k ↪ Fin r) :
    Matrix (DR a b r k) (DC a b k) (MvPolynomial (Vars a b r) ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)

private theorem dm_action {a b r k : ℕ} (e : Fin k ↪ Fin r) (p : Vars a b r → ℂ) :
    Function.Injective (((dm e).map (eval p)).mulVec) ↔ Direct (XY p) (YY p) e := by
  classical
  have h := LastSliceBatch.stack_injective_iff e (XY p) (YY p) ((dm e).map (eval p)) (by
    intro row col
    change eval p (dm e row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [dm,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [dm,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [dm,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [dm,he])
  rw [h]
  constructor
  · intro good F normals
    exact good F (fun t => (normals t).1) (fun t => (normals t).2.1) (fun t => (normals t).2.2)
  · intro good F pr rows cols
    exact good F fun t => ⟨pr t,rows t,cols t⟩

private noncomputable def sm {a b r h : ℕ} (s : Fin r) (uv : Fin h → Fin a × Fin b) :
    Matrix (SR a b r h) (Fin a × Fin b) (MvPolynomial (Vars a b r) ℂ) := fun row ij =>
    row.elim (fun t => X (t,.inl ij.1)*X (t,.inr ij.2))
      (Sum.elim (fun i => if ij.1=i then X (s,.inr ij.2) else 0)
        (Sum.elim (fun j => if ij.2=j then X (s,.inl ij.1) else 0)
          (fun c => if ij=uv c then 1 else 0)))

private theorem sm_action {a b r h : ℕ} (s : Fin r) (uv : Fin h → Fin a × Fin b) (p : Vars a b r → ℂ) :
    Function.Injective (((sm s uv).map (eval p)).mulVec) ↔ Detect (XY p) (YY p) s uv := by
  classical
  let M := (sm s uv).map (eval p)
  have pr (H : Fin a × Fin b → ℂ) (t : Fin r) :
      M.mulVec H (.inl t)=∑ ij : Fin a × Fin b,(XY p t ij.1*YY p t ij.2)*H ij := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply]
  have rows (H : Fin a × Fin b → ℂ) (i : Fin a) :
      M.mulVec H (.inr (.inl i))=∑ j,YY p s j*H (i,j) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_prod_type,apply_ite,ite_mul,
      Finset.sum_ite_eq']
  have cols (H : Fin a × Fin b → ℂ) (j : Fin b) :
      M.mulVec H (.inr (.inr (.inl j)))=∑ i,XY p s i*H (i,j) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_prod_type,apply_ite,ite_mul,
      Finset.sum_ite_eq']
  have pin (H : Fin a × Fin b → ℂ) (c : Fin h) :
      M.mulVec H (.inr (.inr (.inr c)))=H (uv c) := by
    simp [M,sm,Matrix.mulVec,dotProduct,Matrix.map_apply,apply_ite,ite_mul,Finset.sum_ite_eq']
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro detect H normal readout
    apply detect
    funext row
    rcases row with t|i|j|c
    · exact (pr H t).trans (normal.1 t)
    · exact (rows H i).trans (normal.2.1 i)
    · exact (cols H j).trans (normal.2.2 j)
    · exact (pin H c).trans (readout c)
  · intro detect H eq
    exact detect H ⟨fun t => (pr H t).symm.trans (congrFun eq _),
      fun i => (rows H i).symm.trans (congrFun eq _),
      fun j => (cols H j).symm.trans (congrFun eq _)⟩ (fun c => (pin H c).symm.trans (congrFun eq _))

private noncomputable def tm {a b r d : ℕ} (e : Fin d ↪ Fin r) :
    Matrix (Fin b) (Fin d) (MvPolynomial (Vars a b r) ℂ) := fun j i => X (e i,.inr j)

private theorem tm_action {a b r d : ℕ} (e : Fin d ↪ Fin r) (p : Vars a b r → ℂ) :
    Function.Injective (((tm e).map (eval p)).mulVec) ↔ LinearIndependent ℂ (fun i => YY p (e i)) := by
  classical
  let M := (tm e).map (eval p)
  have action (u : Fin d → ℂ) : M.mulVec u=∑ i,u i • YY p (e i) := by
    funext j
    simp [M,tm,Matrix.map_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot',Fintype.linearIndependent_iff]
  constructor
  · intro ker u h i
    exact congrFun (ker u ((action u).trans h)) i
  · intro independent u zero
    exact funext fun i => independent u ((action u).symm.trans zero) i

private theorem tm_realized {a b r d : ℕ} (hb : d≤b) (e : Fin d ↪ Fin r) :
    ∃ p : Vars a b r → ℂ, Function.Injective (((tm e).map (eval p)).mulVec) := by
  classical
  let axis : Fin d ↪ Fin b := Fin.castLEEmb hb
  let w (s : Fin r) (j : Fin b) : ℂ := if ∃ i, e i=s ∧ axis i=j then 1 else 0
  let p (z : Vars a b r) : ℂ := z.2.elim (fun _ => 0) (w z.1)
  have atMark (j i : Fin d) : YY p (e i) (axis j)=if i=j then 1 else 0 := by
    change w (e i) (axis j) = _
    simp [w]
  refine ⟨p,(tm_action e p).mpr ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro u zero j
  have eq := congrFun zero (axis j)
  simpa [Finset.sum_apply,atMark,mul_ite,Finset.sum_ite_eq'] using eq

end CriticalNormalPackets

namespace CriticalNormalPackets

open MvPolynomial

theorem common_at_coordinates {a b r k v d h : ℕ} (hb : d≤b) (s : Fin v → Fin r)
    (uv : Fin v → Fin h → Fin a × Fin b)
    (first : Fin k ↪ Fin r) (one : ∃ x y, Direct (a:=a) (b:=b) x y first)
    (pin : ∀ j, ∃ x y, Detect x y (s j) (uv j)) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin k ↪ Fin r,Direct x y e) ∧ (∀ j, Detect x y (s j) (uv j)) ∧
      (∀ e : Fin d ↪ Fin r, LinearIndependent ℂ (fun i => y (e i))) := by
  classical
  let G := (Fin k ↪ Fin r) ⊕ (Fin v ⊕ (Fin d ↪ Fin r))
  let U : G → Type := Sum.elim (fun _ => DR a b r k) (Sum.elim (fun _ => SR a b r h) (fun _ => Fin b))
  let W : G → Type := Sum.elim (fun _ => DC a b k) (Sum.elim (fun _ => Fin a × Fin b) (fun _ => Fin d))
  let _ (g : G) : Fintype (U g) := by rcases g with e|u|e <;> dsimp only [U,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let _ (g : G) : Fintype (W g) := by rcases g with e|u|e <;> dsimp only [W,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let M (g : G) : Matrix (U g) (W g) (MvPolynomial (Vars a b r) ℂ) := by
    rcases g with e|u|e
    · exact dm e
    · exact sm (s u) (uv u)
    · exact tm e
  have all (g : G) : ∃ p : Vars a b r → ℂ, Function.Injective (((M g).map (eval p)).mulVec) := by
    rcases g with e|u|e
    · obtain ⟨x₀,y₀,direct⟩ := one
      obtain ⟨σ,hσ⟩ := LastSliceBatch.permutation_of_markings e first
      let p (z : Vars a b r) : ℂ := z.2.elim (x₀ (σ z.1)) (y₀ (σ z.1))
      refine ⟨p,(dm_action e p).mpr ?_⟩
      intro F normals
      apply direct F
      intro i
      refine ⟨fun t => ?_,?_,?_⟩
      · obtain ⟨v,rfl⟩ := σ.surjective t
        exact (normals i).1 v
      · simpa only [YY,p,Sum.elim_inr,hσ] using (normals i).2.1
      · simpa only [XY,p,Sum.elim_inl,hσ] using (normals i).2.2
    · obtain ⟨x,y,detect⟩ := pin u
      let p (z : Vars a b r) : ℂ := z.2.elim (x z.1) (y z.1)
      exact ⟨p,(sm_action (s u) (uv u) p).mpr detect⟩
    · exact tm_realized hb e
  obtain ⟨p,allgood⟩ := LastSliceBatch.common_injective (U:=U) (W:=W) M all
  exact ⟨XY p,YY p,fun e => (dm_action e p).mp (allgood (.inl e)),
    fun j => (sm_action (s j) (uv j) p).mp (allgood (.inr (.inl j))),
    fun e => (tm_action e p).mp (allgood (.inr (.inr e)))⟩

theorem smaller_direct {a b r m v : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (first : Fin m ↪ Fin r) (all : ∀ e : Fin m ↪ Fin r, Direct x y e) (small : v ≤ m)
    (q : Fin v ↪ Fin r) : Direct x y q := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,m=v+n := ⟨m-v,by omega⟩
  let sub : Fin v ↪ Fin (v+n) := Fin.castAddEmb n
  obtain ⟨σ,agree⟩ := LastSliceBatch.permutation_of_markings (sub.trans first) q
  let e := first.trans σ.toEmbedding
  have tag (i : Fin v) : e (Fin.castAdd n i)=q i := agree i
  intro F normals sum
  let extend : Fin (v+n) → Fin a × Fin b → ℂ := Fin.append F 0
  have good (i : Fin (v+n)) : Normal x y (e i) (extend i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [extend,Fin.append_left,tag] using normals j
    · simpa only [extend,Fin.append_right,Pi.zero_apply] using normal_zero x y (e (Fin.natAdd v j))
  have trace : (∑ i,extend i)=0 := by
    simpa only [Fin.sum_univ_add,extend,Fin.append_left,Fin.append_right,Pi.zero_apply,
      Finset.sum_const_zero,add_zero] using sum
  have vanish := all e extend good trace
  funext i
  simpa only [extend,Fin.append_left,Pi.zero_apply] using congrFun vanish (Fin.castAdd n i)

theorem smaller_independent {I : Type*} [Fintype I] {b r d : ℕ}
    (y : Fin r → Fin b → ℂ)
    (good : ∀ e : Fin (min d r) ↪ Fin r, LinearIndependent ℂ (fun i => y (e i)))
    (q : I ↪ Fin r) (card : Fintype.card I ≤ d) : LinearIndependent ℂ (fun i => y (q i)) := by
  classical
  have room : Fintype.card I≤r := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q
  obtain ⟨sub⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (min d r)) by rw [Fintype.card_fin]; exact le_min card room)
  let e : Fin (min d r) ↪ Fin r := Fin.castLEEmb (min_le_right d r)
  obtain ⟨σ,agree⟩ := LastSliceBatch.permutation_of_markings (sub.trans e) q
  have all := (good (e.trans σ.toEmbedding)).comp sub sub.injective
  have eq : (fun i => y ((e.trans σ.toEmbedding) (sub i)))=(fun i => y (q i)) :=
    funext fun i => congrArg y (agree i)
  exact eq ▸ all

theorem common_preparation {a b r m v d h : ℕ} (ha : 0<a) (hb : 0<b) (dim : d≤b)
    (level : r=(a-1)*(b-1)+1-h) (s : Fin v → Fin r) (first : Fin m ↪ Fin r)
    (one : ∃ x y,Direct (a:=a) (b:=b) x y first) :
    ∃ uv : Fin v → Fin h → Fin a × Fin b, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin m ↪ Fin r,Direct x y e) ∧ (∀ j : Fin v,Detect x y (s j) (uv j)) ∧
      (∀ (I : Type) [Fintype I] (q : I ↪ Fin r),Fintype.card I≤d → LinearIndependent ℂ (fun i => y (q i))) := by
  classical
  obtain ⟨u,rfl⟩ : ∃ u : ℕ,a=u+1 := ⟨a-1,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ w : ℕ,b=w+1 := ⟨b-1,by omega⟩
  choose uv x₀ y₀ pin using fun i : Fin v => @grid_shared_specimen u w r h (s i)
    (by simpa only [Nat.add_sub_cancel] using level)
  obtain ⟨x,y,all,detect,gens⟩ := common_at_coordinates ((min_le_left d r).trans dim) s uv first one
    (fun i => ⟨x₀ i,y₀ i,pin i⟩)
  exact ⟨uv,x,y,all,detect,fun _ _ q card => smaller_independent y gens q card⟩

end CriticalNormalPackets

namespace CriticalNormalPackets

theorem exists_prepared_packet {a b r u m v h : ℕ} (ha : 0<a) (hb : 2*u+1≤b)
    (level : r=(a-1)*(b-1)+1-h) (room : u*m+v≤r) (small : v ≤ m)
    (one : ∃ first : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin m → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (first t) j*F t (i,j)=0) → (∀ t j, ∑ i,x (first t) i*F t (i,j)=0) →
        (∑ t,F t)=0 → F=0) :
    ∃ mark : Tags u m v ↪ Fin r, ∃ uv : Fin v → Fin h → Fin a × Fin b,
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      (∀ e : Fin m ↪ Fin r,Direct x y e) ∧ (∀ s : Fin v,Detect x y (mark (.inr s)) (uv s)) ∧
      (∀ (I : Type) [Fintype I] (q : I ↪ Fin r),Fintype.card I≤2*u+1 →
        LinearIndependent ℂ (fun i => y (q i))) ∧
      Module.finrank ℂ (relationSpace x y mark) ≤ h*v ∧
      (∀ (i : Fin u) (d : relationSpace x y mark),(∀ j : Fin m,d.val (.inl (i,j))=0) → d=0) := by
  classical
  obtain ⟨first,x₀,y₀,specimen⟩ := one
  have old : Direct x₀ y₀ first := fun F normals =>
    specimen F (fun t => (normals t).1) (fun t => (normals t).2.1) (fun t => (normals t).2.2)
  have size : Fintype.card (Tags u m v) ≤ Fintype.card (Fin r) := by
    simpa only [Tags,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using room
  obtain ⟨mark⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨uv,x,y,all,pins,gens⟩ := common_preparation ha (by omega) hb level
    (fun s : Fin v => mark (.inr s)) first ⟨x₀,y₀,old⟩
  let e (i : Fin u) : Fin m ↪ Fin r := ⟨fun j => mark (.inl (i,j)),fun j j' eq =>
    congrArg Prod.snd (Sum.inl.inj (mark.injective eq))⟩
  let shared : Fin v ↪ Fin r := Function.Embedding.inr.trans mark
  have ds := smaller_direct x y first all small shared
  exact ⟨mark,uv,x,y,all,pins,gens,relation_bounds x y mark uv (fun i => all (e i)) ds pins
    (relationSpace x y mark).subtype (Submodule.subtype_injective _) (fun d => d.property.1)
    (fun d => d.property.2)⟩

end CriticalNormalPackets

namespace CriticalDoubleTilt

theorem bilinear_coordinates (a b : ℕ) :
    ∃ E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)),
      ∀ M u v, E M u v=∑ ij : Fin a × Fin b, (u ij.1*v ij.2)*M ij := by
  let E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)) :=
    (LinearEquiv.curry ℂ ℂ (Fin a) (Fin b)).trans (Matrix.toLinearMap₂' ℂ)
  refine ⟨E,?_⟩
  intro M u v
  change Matrix.toLinearMap₂' ℂ (Matrix.of (fun i j => M (i,j))) u v=_
  rw [Matrix.toLinearMap₂'_apply,Fintype.sum_prod_type]
  simp only [Matrix.of_apply,smul_eq_mul,mul_assoc]

theorem normal_iff_bilinear {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r)
    (E : (Fin a × Fin b → ℂ) ≃ₗ[ℂ] ((Fin a → ℂ) →ₗ[ℂ] ((Fin b → ℂ) →ₗ[ℂ] ℂ)))
    (action : ∀ M u v,E M u v=∑ ij : Fin a × Fin b, (u ij.1*v ij.2)*M ij) (M : Fin a × Fin b → ℂ) :
    Normal x y s M ↔ (∀ t,E M (x t) (y t)=0) ∧ (∀ u,E M u (y s)=0) ∧ ∀ v,E M (x s) v=0 := by
  have first (u : Fin a → ℂ) (v : Fin b → ℂ) : E M u v=∑ i,u i*(∑ j,v j*M (i,j)) := by
    rw [action,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,mul_assoc]
  have second (u : Fin a → ℂ) (v : Fin b → ℂ) : E M u v=∑ j,v j*(∑ i,u i*M (i,j)) := by
    rw [first]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  constructor
  · rintro ⟨outer,left,right⟩
    refine ⟨fun t => (action M _ _).trans (outer t),?_,?_⟩
    · intro u
      simp only [first,left,mul_zero,Finset.sum_const_zero]
    · intro v
      simp only [second,right,mul_zero,Finset.sum_const_zero]
  · rintro ⟨outer,left,right⟩
    refine ⟨fun t => (action M _ _).symm.trans (outer t),?_,?_⟩
    · intro i
      have eq := left (Pi.single i 1)
      rw [first] at eq
      simpa [Pi.single_apply,ite_mul] using eq
    · intro j
      have eq := right (Pi.single j 1)
      rw [second] at eq
      simpa [Pi.single_apply,ite_mul] using eq

end CriticalDoubleTilt

namespace CriticalLargePole

universe uD

theorem select_p_functionals {A : Type*} (p : ℕ) :
    ∀ (D : Type uD) [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D],
      Module.finrank ℂ D=p →
      ∀ probe : Fin p→A→D→ₗ[ℂ]ℂ,
        (∀ i,∀ d : D,(∀ a,probe i a d=0) → d=0) →
        ∃ test : Fin p→A,∀ d : D,(∀ i,probe i (test i) d=0) → d=0 := by
  classical
  induction p with
  | zero =>
    intro D _ _ _ dim probe separates
    have : Subsingleton D := Module.finrank_zero_iff.mp dim
    exact ⟨Fin.elim0,fun d _ => Subsingleton.elim d 0⟩
  | succ p ih =>
    intro D _ _ _ dim probe separates
    have : Nontrivial D := Module.finrank_pos_iff.mp (by omega : 0<Module.finrank ℂ D)
    obtain ⟨d₀,nd₀⟩ := exists_ne (0:D)
    obtain ⟨a,ha⟩ : ∃ a,probe 0 a d₀≠0 := by
      by_contra! bad
      exact nd₀ (separates 0 d₀ bad)
    let F := probe 0 a
    let N := F.ker
    have onto : Function.Surjective F := by
      intro y
      refine ⟨(y/(F d₀)) • d₀,?_⟩
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ha]
    have dimN : Module.finrank ℂ N=p := by
      have rank := F.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self] at rank
      change Module.finrank ℂ F.ker=p
      omega
    let tail (i : Fin p) (b : A) := (probe i.succ b).domRestrict N
    have tailSep (i : Fin p) (d : N) (all : ∀ b,tail i b d=0) : d=0 :=
      Subtype.ext (separates i.succ d.val all)
    obtain ⟨test,detect⟩ := ih N dimN tail tailSep
    refine ⟨Fin.cons a test,?_⟩
    intro d eq
    have member : d∈N := eq 0
    have z := detect ⟨d,member⟩ (fun i => eq i.succ)
    exact congrArg Subtype.val z

theorem avoid_preserving_subspace {D V I : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [Finite I] (avoid : I→Submodule ℂ V)
    (proper : ∀ i,avoid i≠⊤) (E : V→ₗ[ℂ](D→ₗ[ℂ]ℂ)) (N : Submodule ℂ D) (x₀ : V)
    (detect : ∀ d∈N,E x₀ d=0 → d=0) :
    ∃ x : V,(∀ i,x∉avoid i) ∧ ∀ d∈N,E x d=0 → d=0 := by
  classical
  by_cases trivial : ∀ d∈N,d=(0:D)
  · obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid proper
    exact ⟨x,hx,fun d h _ => trivial d h⟩
  push Not at trivial
  obtain ⟨v,inside,nonzero⟩ := trivial
  let μ := E.flip v
  have nz : μ x₀≠0 := fun eq => nonzero (detect v inside eq)
  have ker : μ.ker≠⊤ := by
    intro eq
    have mem : x₀∈μ.ker := eq ▸ Submodule.mem_top
    exact nz (LinearMap.mem_ker.mp mem)
  let family : Option I→Submodule ℂ V := Option.elim' μ.ker avoid
  have good (i : Option I) : family i≠⊤ := by cases i with
    | none => exact ker
    | some i => exact proper i
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top family good
  have atX : E x v≠0 := hx none
  refine ⟨x,fun i => hx (some i),?_⟩
  intro d hd zero
  let z := (E x₀ v) • d-(E x₀ d) • v
  have mem : z∈N := N.sub_mem (N.smul_mem _ hd) (N.smul_mem _ inside)
  have vanish : E x₀ z=0 := by simp only [z,map_sub,map_smul,smul_eq_mul]; ring
  have h := congrArg (E x) (detect z mem vanish)
  have prod : E x₀ d*E x v=0 := by
    simpa only [z,map_sub,map_smul,smul_eq_mul,zero,mul_zero,zero_sub,map_zero,neg_eq_zero] using h
  exact detect d hd ((mul_eq_zero.mp prod).resolve_right atX)

private theorem fill_dual {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (v : I→V) (ind : LinearIndependent ℂ v) (values : I→ℂ) :
    ∃ f : V→ₗ[ℂ]ℂ,∀ i,f (v i)=values i := by
  classical
  let W := Submodule.span ℂ (Set.range v)
  let basis := Module.Basis.span ind
  let psi := basis.constr ℂ values
  obtain ⟨f,ef⟩ := psi.exists_extend
  refine ⟨f,?_⟩
  intro i
  have point : ((basis i:W):V)=v i := congrArg Subtype.val (Module.Basis.span_apply ind i)
  calc
    _ = (f.comp W.subtype) (basis i) := by rw [LinearMap.comp_apply]; exact congrArg f point.symm
    _ = psi (basis i) := congrArg (fun g : W→ₗ[ℂ]ℂ => g (basis i)) ef
    _ = _ := basis.constr_basis ℂ values i

end CriticalLargePole

namespace CriticalLargePole

universe uD

theorem transverse_rows {I V : Type*} [Finite I] [AddCommGroup V] [Module ℂ V] (p : ℕ) :
    ∀ (D : Type uD) [AddCommGroup D] [Module ℂ D],
    ∀ (size : I→ℕ) (base : (i:I)→Fin (size i)→V),
      (∀ i,LinearIndependent ℂ (base i)) →
      (∀ i,size i+p≤Module.finrank ℂ V) →
      ∀ (E : Fin p→V→ₗ[ℂ](D→ₗ[ℂ]ℂ)) (z₀ : Fin p→V),
      (∀ d,(∀ j,E j (z₀ j) d=0) → d=0) →
      ∃ z : Fin p→V,(∀ d,(∀ j,E j (z j) d=0) → d=0) ∧
      ∀ i,∀ (value : Fin (size i)→ℂ) (target : Fin p→ℂ),
        ∃ phi : V→ₗ[ℂ]ℂ,(∀ j,phi (base i j)=value j) ∧ ∀ j,phi (z j)=target j := by
  classical
  induction p with
  | zero =>
    intro D _ _ size base ind room E z₀ detects
    refine ⟨z₀,detects,?_⟩
    intro i vals target
    obtain ⟨phi,good⟩ := fill_dual _ (ind i) vals
    exact ⟨phi,good,fun j => Fin.elim0 j⟩
  | succ p ih =>
    intro D _ _ size base ind room E z₀ detects
    let old := LinearMap.pi (fun j : Fin p => E j.succ (z₀ j.succ))
    let avoid (i : I) := Submodule.span ℂ (Set.range (base i))
    have proper (i : I) : avoid i≠⊤ := by
      intro eq
      have smaller := finrank_le_of_span_eq_top eq
      change Module.finrank ℂ V≤Fintype.card (Fin (size i)) at smaller
      rw [Fintype.card_fin] at smaller
      have := room i
      omega
    have first (d : D) (hd : d∈old.ker) (h : E 0 (z₀ 0) d=0) : d=0 := by
      apply detects d
      exact Fin.cases h (fun j => congrFun (LinearMap.mem_ker.mp hd) j)
    obtain ⟨v,hv,keeps⟩ := avoid_preserving_subspace avoid proper (E 0) old.ker (z₀ 0) first
    let N := (E 0 v).ker
    let tail (j : Fin p) : V→ₗ[ℂ](N→ₗ[ℂ]ℂ) := (((E j.succ).flip).comp N.subtype).flip
    have residual (d : N) (zero : ∀ j,tail j (z₀ j.succ) d=0) : d=0 := by
      apply Subtype.ext
      exact keeps d.val (LinearMap.mem_ker.mpr (funext zero)) d.property
    obtain ⟨z,small,forms⟩ := ih N (fun i => size i+1) (fun i => Fin.cons v (base i))
      (fun i => (ind i).finCons (hv i)) (fun i => by have := room i; omega)
      tail (fun j => z₀ j.succ) residual
    refine ⟨Fin.cons v z,?_,?_⟩
    · intro d zero
      have member : d∈N := zero 0
      exact congrArg Subtype.val (small ⟨d,member⟩ (fun j => zero j.succ))
    · intro i value target
      obtain ⟨phi,onBase,onRows⟩ := forms i (Fin.cons (target 0) value) (fun j => target j.succ)
      exact ⟨phi,fun j => onBase j.succ,Fin.cases (onBase 0) onRows⟩

end CriticalLargePole

namespace CriticalLargePole

theorem multi_pole_frame {D V T : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup V] [Module ℂ V] [Fintype T] {p u : ℕ}
    (pu : p≤u) (room : 2*u+1≤Module.finrank ℂ V) (y : T→V)
    (general : ∀ n : ℕ,n≤2*u+1 → ∀ e : Fin n ↪ T,LinearIndependent ℂ (fun j => y (e j)))
    (pole : Fin p ↪ T) (E : Fin p→V→ₗ[ℂ](D→ₗ[ℂ]ℂ)) (z₀ : Fin p→V)
    (detect : ∀ d,(∀ j,E j (z₀ j) d=0) → d=0) :
    ∃ z : Fin p→V,(∀ d,(∀ j,E j (z j) d=0) → d=0) ∧
      ∃ h₀ h₁ : V→ₗ[ℂ]ℂ,∃ ell : Fin p→V→ₗ[ℂ]ℂ,
        (∀ j,h₀ (z j)=0) ∧ (∀ j,h₀ (y (pole j))=0) ∧
        (∀ t,t∉Set.range pole → h₀ (y t)≠0) ∧
        (∀ j,h₁ (z j)=0) ∧ (∀ j,h₁ (y (pole j))=1) ∧
        (∀ i j,ell i (z j)=if i=j then 1 else 0) ∧
        ∀ i j,ell i (y (pole j))=if i=j then 1 else 0 := by
  classical
  let Rest := {t : T // t∉Set.range pole}
  let size : Option Rest→ℕ := Option.elim' p (fun _ => p+1)
  let base : (i : Option Rest)→Fin (size i)→V
    | none => fun j => y (pole j)
    | some i => Fin.cons (y i.val) (fun j => y (pole j))
  have ind (i : Option Rest) : LinearIndependent ℂ (base i) := by
    cases i with
    | none => exact general p (by omega) pole
    | some i =>
      let tag : Fin (p+1) ↪ T := ⟨Fin.cons i.val pole,(Fin.cons_injective_iff).mpr ⟨i.property,pole.injective⟩⟩
      have eq : (fun j => y (tag j))=base (some i) := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      exact eq ▸ general (p+1) (by omega) tag
  have enough (i : Option Rest) : size i+p≤Module.finrank ℂ V := by
    cases i <;> dsimp [size] <;> omega
  obtain ⟨z,separates,fill⟩ := transverse_rows p D size base ind enough E z₀ detect
  let dual := Module.Dual.eval ℂ V
  let onZ := LinearMap.pi (fun j : Fin p => dual (z j))
  let onP := LinearMap.pi (fun j : Fin p => dual (y (pole j)))
  let W := onZ.ker ⊓ onP.ker
  have possible (i : Rest) : ∃ l∈W,dual (y i.val) l≠0 := by
    obtain ⟨l,lb,lz⟩ := fill (some i) (Fin.cons (1:ℂ) (fun _ : Fin p => 0)) (fun _ => 0)
    refine ⟨l,⟨LinearMap.mem_ker.mpr (funext lz),LinearMap.mem_ker.mpr (funext (fun j => lb j.succ))⟩,?_⟩
    change l (y i.val)≠0
    rw [show l (y i.val)=1 from lb (0 : Fin (p+1))]
    exact one_ne_zero
  obtain ⟨h₀,van,away⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W (fun i : Rest => dual (y i.val)) possible
  obtain ⟨h₁,slopes,flat⟩ := fill none (fun _ => 1) (fun _ => 0)
  choose ell ep ez using fun i : Fin p => fill none (fun j : Fin p => if i=j then 1 else 0)
    (fun j => if i=j then 1 else 0)
  exact ⟨z,separates,h₀,h₁,ell,fun j => congrFun (LinearMap.mem_ker.mp van.1) j,
    fun j => congrFun (LinearMap.mem_ker.mp van.2) j,fun t ht => away ⟨t,ht⟩,flat,slopes,ez,
    fun i j => by by_cases eq : i=j <;> simpa [base,eq] using ep i j⟩

end CriticalLargePole

namespace CriticalLargePole

open Filter Topology

theorem exists_multi_pole_injective {T D : Type*} [Fintype T] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] {p u : ℕ} (pole : Fin p ↪ T) (β : Fin u → T → ℂ)
    (N : T → D →ₗ[ℂ] ℂ) (a b : T → ℂ) (at_pole : ∀ j, a (pole j)=0)
    (slope : ∀ j, b (pole j)=1) (away : ∀ t, t ∉ Set.range pole → a t≠0)
    (indep : Function.Injective (fun w : D => fun i : Fin u =>
      ∑ j : Fin p, β i (pole j)*N (pole j) w)) :
    ∃ ε : ℂ, ε≠0 ∧ (∀ t, a t+ε*b t≠0) ∧
      ∀ w : D, (∀ i : Fin u, (∑ t, β i t*(N t w/(a t+ε*b t)))=0) → w=0 := by
  classical
  let E := Fin (Module.finrank ℂ D) → ℂ
  let e : D ≃ₗ[ℂ] E := (Module.finBasis ℂ D).equivFun
  let P : Finset T := Finset.univ.map pole
  have on (j : Fin p) : pole j ∈ P := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have off (t : T) (h : t∉P) : a t≠0 := by
    apply away
    rintro ⟨j,rfl⟩
    exact h (on j)
  let L (t : T) : E →L[ℂ] (Fin u → ℂ) := LinearMap.toContinuousLinearMap
    (LinearMap.pi (fun i : Fin u => β i t • ((N t).comp e.symm.toLinearMap)))
  let c (t : T) (z : ℂ) : ℂ := if t∈P then 1 else z/(a t+z*b t)
  let G (z : ℂ) : E →L[ℂ] (Fin u → ℂ) := ∑ t, c t z • L t
  have read (z : ℂ) (v : E) (i : Fin u) :
      G z v i = ∑ t, c t z * (β i t * N t (e.symm v)) := by
    simp only [G,sum_apply,Finset.sum_apply,smul_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have residue (v : E) (i : Fin u) :
      G 0 v i = ∑ j : Fin p, β i (pole j)*N (pole j) (e.symm v) := by
    rw [read]
    calc
      _ = ∑ t ∈ P, c t 0 * (β i t * N t (e.symm v)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        simp [c,ht]
      _ = _ := by
        rw [show P = Finset.univ.map pole from rfl,Finset.sum_map]
        simp only [c,on,if_true,one_mul]
  have inject_zero : Function.Injective (G 0) := by
    intro x y eq
    apply e.symm.injective
    apply indep
    funext i
    exact (residue x i).symm.trans ((congrFun eq i).trans (residue y i))
  have continuous_weight (t : T) : ContinuousAt (c t) 0 := by
    by_cases h : t∈P
    · simpa only [c,if_pos h] using (continuousAt_const : ContinuousAt (fun _ : ℂ => (1:ℂ)) 0)
    · simp only [c,if_neg h]
      apply ContinuousAt.div continuousAt_id
      · fun_prop
      · simpa using off t h
  have cont : ContinuousAt G 0 := by
    have partial_sum (U : Finset T) : ContinuousAt (fun z => ∑ t ∈ U, c t z • L t) 0 := by
      induction U using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : E →L[ℂ] (Fin u → ℂ))) 0)
      | insert t U ht ih =>
        simp only [Finset.sum_insert ht]
        exact ((continuous_weight t).smul continuousAt_const).add ih
    exact partial_sum Finset.univ
  have opened : ∀ᶠ z : ℂ in 𝓝 0, Function.Injective (G z) :=
    cont.tendsto.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem inject_zero)
  have near_ne : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  have near_den (t : T) : ∀ᶠ z : ℂ in 𝓝[≠] 0, a t+z*b t ≠ 0 := by
    by_cases h : t∈P
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      simpa only [at_pole,slope,mul_one,zero_add] using near_ne
    · have hc : ContinuousAt (fun z : ℂ => a t+z*b t) 0 := by fun_prop
      exact (hc.eventually_ne (by simpa using off t h)).filter_mono nhdsWithin_le_nhds
  have all_den : ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ t, a t+z*b t ≠ 0 := eventually_all.mpr near_den
  obtain ⟨ε,nonzero,den,good⟩ :=
    (near_ne.and (all_den.and (opened.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ε,nonzero,den,?_⟩
  have ratio (t : T) : c t ε = ε/(a t+ε*b t) := by
    by_cases h : t∈P
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      simp [c,on,at_pole,slope,nonzero]
    · simp [c,h]
  intro w zero
  have kill : G ε (e w)=0 := by
    funext i
    rw [read]
    simp only [e.symm_apply_apply,ratio]
    calc
      _ = ε * ∑ t, β i t*(N t w/(a t+ε*b t)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [zero,mul_zero]
  apply e.injective
  rw [map_zero]
  apply good
  simpa only [map_zero] using kill

end CriticalLargePole

namespace CriticalLargePole

theorem multi_pole_cut_weighted {E U V : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (u m v : ℕ)
    (hv : 2*u+1≤Module.finrank ℂ V) :
    let T := (Fin u × Fin m) ⊕ Fin v
    let p := min u (Module.finrank ℂ E)
    ∀ (y : T→V) (F : E→ₗ[ℂ](T→U→ₗ[ℂ](V→ₗ[ℂ]ℂ))) (β : Fin u→T→ℂ),
      (∀ n : ℕ,n≤2*u+1 → ∀ e : Fin n ↪ T,LinearIndependent ℂ (fun j => y (e j))) →
      (∀ i : Fin u,∀ d : E,(∀ j : Fin m,F d (.inl (i,j))=0) → d=0) →
      (∀ i : Fin u,∀ t : Fin u × Fin m,β i (.inl t)=if i=t.1 then 1 else 0) →
      ∃ x : Fin p→U,∃ z : Fin p→V,∃ H : V→ₗ[ℂ]ℂ,∃ ell : Fin p→V→ₗ[ℂ]ℂ,
        (∀ j,H (z j)=0) ∧ (∀ i j,ell i (z j)=if i=j then 1 else 0) ∧ (∀ t,H (y t)≠0) ∧
        ∃ R : Submodule ℂ E, (∀ d,d∈R ↔ ∀ i : Fin u,
          (∑ t,β i t*((∑ j : Fin p,F d t (x j) (z j)*ell j (y t))/H (y t)))=0) ∧
          Module.finrank ℂ R≤Module.finrank ℂ E-u := by
  classical
  intro T p y F β general exclusive norm
  have pu : p≤u := Nat.min_le_left _ _
  have pd : p≤Module.finrank ℂ E := Nat.min_le_right _ _
  obtain ⟨vectors,li⟩ : ∃ w : Fin p→E,LinearIndependent ℂ w := exists_linearIndependent_of_le_finrank pd
  let S := Submodule.span ℂ (Set.range vectors)
  have dim : Module.finrank ℂ S=p := (finrank_span_eq_card li).trans (Fintype.card_fin _)
  let row : Fin p ↪ Fin u := Fin.castLEEmb pu
  let probe (t : T) (x : U) : V→ₗ[ℂ](E→ₗ[ℂ]ℂ) := (((LinearMap.proj t).comp F).flip x).flip
  let options (j : Fin p) (v : Fin m × U × V) : S→ₗ[ℂ]ℂ :=
    (probe (.inl (row j,v.1)) v.2.1 v.2.2).domRestrict S
  have sep (j : Fin p) (d : S) (zero : ∀ v,options j v d=0) : d=0 := by
    apply Subtype.ext
    apply exclusive (row j) d.val
    intro a
    exact LinearMap.ext (fun x => LinearMap.ext (fun z => zero (a,x,z)))
  obtain ⟨test,one⟩ := select_p_functionals p S dim options sep
  let pole : Fin p ↪ T :=
    { toFun := fun j => .inl (row j,(test j).1)
      inj' := by
        intro i j e
        exact row.injective (congrArg Prod.fst (Sum.inl.inj e)) }
  let x (j : Fin p) := (test j).2.1
  let E' (j : Fin p) : V→ₗ[ℂ](S→ₗ[ℂ]ℂ) := (((probe (pole j) (x j)).flip).comp S.subtype).flip
  obtain ⟨z,detect,h₀,h₁,ell,hz₀,hp₀,away,hz₁,hp₁,ez,ep⟩ :=
    multi_pole_frame pu hv y general pole E' (fun j => (test j).2.2) one
  let N (t : T) : E→ₗ[ℂ]ℂ := ∑ j : Fin p,ell j (y t) • probe t (x j) (z j)
  have atPole (j : Fin p) (d : S) : N (pole j) d.val=E' j (z j) d := by
    simp only [N,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,ep,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  have inRow (j i : Fin p) : β (row j) (pole i)=if j=i then 1 else 0 := by
    change β (row j) (.inl (row i,(test i).1))=_
    rw [norm]
    change (if row j=row i then (1:ℂ) else 0)=if j=i then 1 else 0
    by_cases same : j=i
    · subst j; simp
    · simp [same,row.injective.ne same]
  have readPole (j : Fin p) (d : S) :
      (∑ i : Fin p,β (row j) (pole i)*N (pole i) d.val)=E' j (z j) d := by
    simpa only [inRow,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] using atPole j d
  have independent : Function.Injective (fun d : S => fun i : Fin u =>
      ∑ j : Fin p,β i (pole j)*N (pole j) d.val) := by
    intro d d' eq
    apply sub_eq_zero.mp
    apply detect
    intro j
    rw [map_sub]
    exact sub_eq_zero.mpr ((readPole j d).symm.trans ((congrFun eq (row j)).trans (readPole j d')))
  obtain ⟨ε,_,denom,cut⟩ := exists_multi_pole_injective pole β (fun t => (N t).domRestrict S)
    (fun t => h₀ (y t)) (fun t => h₁ (y t)) hp₀ hp₁ away independent
  let H := h₀+ε • h₁
  let Ψ : E→ₗ[ℂ](Fin u→ℂ) := LinearMap.pi fun i => ∑ t : T,(β i t/H (y t)) • N t
  have evaluate (d : E) (i : Fin u) : Ψ d i=∑ t : T,β i t*(N t d/H (y t)) := by
    change (∑ t : T,(β i t/H (y t)) • N t : E→ₗ[ℂ]ℂ) d=_
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    simp only [LinearMap.smul_apply,smul_eq_mul]
    ring
  have evaluate_raw (d : E) (i : Fin u) :
      Ψ d i=∑ t : T,β i t*((∑ j : Fin p,F d t (x j) (z j)*ell j (y t))/H (y t)) := by
    rw [evaluate]
    have nval (t : T) : N t d=∑ j : Fin p,F d t (x j) (z j)*ell j (y t) := by
      simp only [N,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,probe]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    simp only [nval]
  refine ⟨x,z,H,ell,fun j => by simp [H,hz₀,hz₁],ez,denom,Ψ.ker,?_,?_⟩
  · intro d
    constructor
    · intro member i
      exact (evaluate_raw d i).symm.trans (congrFun (LinearMap.mem_ker.mp member) i)
    · intro zero
      exact LinearMap.mem_ker.mpr (funext fun i => (evaluate_raw d i).trans (zero i))
  · have restricted : Function.Injective (Ψ.comp S.subtype) := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro d eq
      apply cut d
      intro i
      exact (evaluate d.val i).symm.trans (congrFun eq i)
    have bounded := Submodule.finrank_mono (LinearMap.range_comp_le_range S.subtype Ψ)
    rw [LinearMap.finrank_range_of_inj restricted,dim] at bounded
    have total := Ψ.finrank_range_add_finrank_ker
    dsimp only [p] at bounded
    omega

theorem multi_pole_cut {E U V : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (u m v : ℕ)
    (hv : 2*u+1≤Module.finrank ℂ V) :
    let T := (Fin u × Fin m) ⊕ Fin v
    let p := min u (Module.finrank ℂ E)
    ∀ (y : T→V) (F : E→ₗ[ℂ](T→U→ₗ[ℂ](V→ₗ[ℂ]ℂ))),
      (∀ n : ℕ,n≤2*u+1 → ∀ e : Fin n ↪ T,LinearIndependent ℂ (fun j => y (e j))) →
      (∀ i : Fin u,∀ d : E,(∀ j : Fin m,F d (.inl (i,j))=0) → d=0) →
      let β (i : Fin u) (t : T) : ℂ := t.elim (fun z => if i=z.1 then 1 else 0) (fun _ => 1)
      ∃ x : Fin p→U,∃ z : Fin p→V,∃ H : V→ₗ[ℂ]ℂ,∃ ell : Fin p→V→ₗ[ℂ]ℂ,
        (∀ j,H (z j)=0) ∧ (∀ i j,ell i (z j)=if i=j then 1 else 0) ∧ (∀ t,H (y t)≠0) ∧
        ∃ R : Submodule ℂ E, (∀ d,d∈R ↔ ∀ i : Fin u,
          (∑ t,β i t*((∑ j : Fin p,F d t (x j) (z j)*ell j (y t))/H (y t)))=0) ∧
          Module.finrank ℂ R≤Module.finrank ℂ E-u := by
  intro T p y F general exclusive β
  exact multi_pole_cut_weighted u m v hv y F β general exclusive (fun _ _ => rfl)

end CriticalLargePole

namespace CriticalLargeLift

abbrev Form (K U V : Type*) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] :=
  U →ₗ[K] (V →ₗ[K] K)

def Compatible {K U V I T W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (x : I → U) (y : I → V) (mark : T → I)
    (β : W → T → K) (F : T → Form K U V) : Prop :=
  (∀ t i,F t (x i) (y i)=0) ∧ (∀ t p,F t p (y (mark t))=0) ∧
    (∀ t v,F t (x (mark t)) v=0) ∧ ∀ i,(∑ t,β i t • F t)=0

def Represents {K U V I T W D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] [AddCommGroup D] [Module K D]
    (x : I → U) (y : I → V) (mark : T → I) (β : W → T → K) (F : D →ₗ[K] (T → Form K U V)) : Prop :=
  Function.Injective F ∧ ∀ G, Compatible x y mark β G ↔ ∃ d,F d=G

end CriticalLargeLift

namespace CriticalLargeLift

theorem adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {p : ℕ} (h : V →ₗ[K] K) (hh : h≠0) (z : Fin p → V) (ell : Fin p → V →ₗ[K] K)
    (hz : ∀ i,h (z i)=0) (dual : ∀ i j,ell i (z j)=if i=j then 1 else 0) :
    ∃ B : Module.Basis (Fin (Module.finrank K V-1)) K h.ker, ∃ tag : Fin p ↪ Fin (Module.finrank K V-1),
      (∀ i,(B (tag i) : V)=z i) ∧ (∀ i j,ell i (B j : V)=if j=tag i then 1 else 0) := by
  classical
  let Z (j : Fin p) : h.ker := ⟨z j,hz j⟩
  let L := LinearMap.pi (fun j : Fin p => (ell j).comp h.ker.subtype)
  let make := Fintype.linearCombination K Z
  have section_id (v : Fin p → K) : L (make v)=v := by
    funext i
    change ((ell i).comp h.ker.subtype) (∑ j,v j • Z j)=v i
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,LinearMap.comp_apply,Submodule.subtype_apply,Z,dual]
    simp [mul_ite]
  let lift : ((Fin p → K) × L.ker) →ₗ[K] h.ker := make.comp (LinearMap.fst K (Fin p → K) L.ker) +
    L.ker.subtype.comp (LinearMap.snd K (Fin p → K) L.ker)
  have act (a : (Fin p → K) × L.ker) : lift a=make a.1+(a.2 : h.ker) := rfl
  have project (a : (Fin p → K) × L.ker) : L (lift a)=a.1 := by
    rw [act,map_add,section_id,LinearMap.mem_ker.mp a.2.property,add_zero]
  have inj : Function.Injective lift := by
    intro a b eq
    have first := (project a).symm.trans ((congrArg L eq).trans (project b))
    refine Prod.ext first (Subtype.ext ?_)
    rw [act,act,first] at eq
    exact add_left_cancel eq
  have onto : Function.Surjective lift := by
    intro w
    have mem : w-make (L w)∈L.ker := by rw [LinearMap.mem_ker,map_sub,section_id,sub_self]
    exact ⟨(L w,⟨_,mem⟩),(act _).trans (by simp)⟩
  let e := LinearEquiv.ofBijective lift ⟨inj,onto⟩
  let coord := Pi.basisFun K (Fin p)
  let tail := Module.finBasis K L.ker
  let base := (coord.prod tail).map e
  have prescribed (i : Fin p) : base (.inl i)=Z i := by
    rw [show base (.inl i)=lift ((coord.prod tail) (.inl i)) from rfl,act]
    simp [coord,make]
  have values (i : Fin p) (j : Fin p ⊕ Fin (Module.finrank K L.ker)) :
      ell i (base j : V)=if j=.inl i then 1 else 0 := by
    have read := congrFun (project ((coord.prod tail) j)) i
    change ell i (base j : V)=((coord.prod tail) j).1 i at read
    rw [read]
    rcases j with v | t
    · by_cases same : i=v
      · subst v; simp [coord]
      · simp [coord,same,Ne.symm same]
    · simp
  have card := Module.finrank_eq_card_basis base
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let ids : (Fin p ⊕ Fin (Module.finrank K L.ker)) ≃ Fin (Module.finrank K V-1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,←card]; omega)
  let tag := (Function.Embedding.inl (α:=Fin p) (β:=Fin (Module.finrank K L.ker))).trans ids.toEmbedding
  refine ⟨base.reindex ids,tag,?_,?_⟩
  · intro i
    change ((base.reindex ids) (ids (.inl i)) : V)=z i
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,prescribed]
  · intro i j
    obtain ⟨j,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change ell i (base j : V)=if ids j=ids (.inl i) then 1 else 0
    simpa only [Equiv.apply_eq_iff_eq] using values i j

end CriticalLargeLift

namespace CriticalLargeLift

open _root_.FriedlandOrdinaryH1.CriticalLastSlice.TwoPlanes

theorem multi_normal_iff {K U V I J A : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype A] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h : V →ₗ[K] K) (hy : h (y t)≠0)
    (u : A → U) (z : A → V) (ell : A → V →ₗ[K] K)
    (B : Module.Basis J K h.ker) (tag : A ↪ J) (atZ : ∀ i,(B (tag i) : V)=z i)
    (dual : ∀ i j,ell i (B j : V)=if j=tag i then 1 else 0)
    (F : Form K U V) (g : V →ₗ[K] K) (G : Form K (U × K) V) (split : ∀ p,G p=F p.1+p.2 • g) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((∑ i,ell i (B j : V) • u i),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    ((∀ i,G (X i) (Y i)=0) ∧ (∀ p,G p (y t)=0) ∧ ∀ v,G (x t,0) v=0) ↔
      (∀ i,F (x i) (y i)=0) ∧ (∀ p,F p (y t)=0) ∧ (∀ v,F (x t) v=0) ∧
      g= -(∑ i,F (u i) (z i) • ell i)+((∑ i,F (u i) (z i)*ell i (y t))/h (y t)) • h := by
  intro X Y
  let e := ∑ i,F (u i) (z i) • ell i
  have evaluations (v : V) : e v=∑ i,F (u i) (z i)*ell i v := by
    simp only [e,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have agree (j : J) : F (∑ i,ell i (B j : V) • u i) (B j : V)=e (B j : V) := by
    rw [evaluations,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    by_cases hit : j=tag i
    · rw [hit,atZ,mul_comm]
    · rw [dual i j,if_neg hit,zero_mul,mul_zero]
  have newPoint (j : J) : G (X (.inr j)) (Y (.inr j))=0 ↔ g (B j : V)= -e (B j : V) := by
    change G ((∑ i,ell i (B j : V) • u i),1) (B j : V)=0 ↔ _
    rw [split]
    simp only [one_smul,LinearMap.add_apply,agree]
    constructor <;> intro eq <;> linear_combination eq
  have row : (g (y t)=0 ∧ ∀ j,g (B j : V)= -e (B j : V)) ↔
      g= -e+((∑ i,F (u i) (z i)*ell i (y t))/h (y t)) • h := by
    have neg : (-(1 : K)) • e= -e := by
      ext v
      change (-1 : K)*e v= -e v
      ring
    have single := tilted_row_iff h e g B (y t) hy 1
    rw [neg,one_mul,evaluations (y t)] at single
    simpa only [neg_one_mul] using single
  constructor
  · rintro ⟨points,left,right⟩
    refine ⟨fun i => by simpa [X,Y,split] using points (.inl i),
      fun p => by simpa [split] using left (p,0),fun v => by simpa [split] using right v,?_⟩
    exact row.mp ⟨by simpa [split] using left (0,1),fun j => (newPoint j).mp (points (.inr j))⟩
  · rintro ⟨old,left,right,last⟩
    obtain ⟨transverse,basis⟩ := row.mpr last
    refine ⟨?_,?_,?_⟩
    · rintro (i|j)
      · simpa [X,Y,split] using old i
      · exact (newPoint j).mpr (basis j)
    · intro p
      simp [split,left,transverse]
    · intro v
      simp [split,right]

end CriticalLargeLift

namespace CriticalLargeLift

open _root_.FriedlandOrdinaryH1.CriticalLastSlice.TwoPlanes

theorem linear_lift {K U V T A D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype A] [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] (T → Form K U V)) (inj : Function.Injective F)
    (u : A → U) (z : A → V) (ell : A → V →ₗ[K] K) (h : V →ₗ[K] K) (y : T → V) :
    let row (d : D) (t : T) := -(∑ i,F d t (u i) (z i) • ell i) +
      ((∑ i,F d t (u i) (z i)*ell i (y t))/h (y t)) • h
    ∃ H : D →ₗ[K] (T → Form K (U × K) V), Function.Injective H ∧
      ∀ d t p,H d t p=F d t p.1+p.2 • row d t := by
  intro row
  let ev (t : T) (i : A) : D →ₗ[K] K := (((LinearMap.proj t).comp F).flip (u i)).flip (z i)
  let c (t : T) : D →ₗ[K] K := (h (y t))⁻¹ • ∑ i,ell i (y t) • ev t i
  have scalar (t : T) (d : D) : c t d=(∑ i,F d t (u i) (z i)*ell i (y t))/h (y t) := by
    simp only [c,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by change (h (y t))⁻¹*(ell i (y t)*F d t (u i) (z i))=_; ring)
  let R (t : T) : D →ₗ[K] (V →ₗ[K] K) := -(∑ i,(ev t i).smulRight (ell i)) + (c t).smulRight h
  have rowval (t : T) (d : D) : R t d=row d t := by
    simp only [R,row,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,scalar]
    rfl
  choose A' act using fun (d : D) (t : T) => tilted_form_exists (F d t) (R t d)
  let H : D →ₗ[K] (T → Form K (U × K) V) := {
    toFun := A'
    map_add' := by
      intro a b
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change A' (a+b) t p v=A' a t p v+A' b t p v
      rw [act,act,act]
      simp only [map_add,Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    map_smul' := by
      intro s a
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change A' (s • a) t p v=s*A' a t p v
      rw [act,act]
      simp only [map_smul,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      ring }
  refine ⟨H,?_,fun d t p => (act d t p).trans (by rw [rowval])⟩
  intro a b eq
  apply inj
  funext t
  apply LinearMap.ext
  intro p
  have same := congrArg (fun G : T → Form K (U × K) V => G t (p,0)) eq
  change A' a t (p,0)=A' b t (p,0) at same
  simpa only [act,zero_smul,add_zero] using same

theorem relation_iff {K U V T A : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] [Fintype A]
    (u : A → U) (z : A → V) (ell : A → V →ₗ[K] K) (h : V →ₗ[K] K) (hn : h≠0) (y : T → V)
    (F : T → Form K U V) (g : T → V →ₗ[K] K) (w : T → K) (H : T → Form K (U × K) V)
    (split : ∀ t p,H t p=F t p.1+p.2 • g t)
    (row : ∀ t,g t= -(∑ i,F t (u i) (z i) • ell i)+((∑ i,F t (u i) (z i)*ell i (y t))/h (y t)) • h) :
    (∑ t,w t • H t)=0 ↔ (∑ t,w t • F t)=0 ∧
      (∑ t,w t*((∑ i,F t (u i) (z i)*ell i (y t))/h (y t)))=0 := by
  apply (tilted_sum_forms H F g w split).trans
  let c (t : T) := (∑ i,F t (u i) (z i)*ell i (y t))/h (y t)
  have last (old : (∑ t,w t • F t)=0) : (∑ t,w t • g t)=(∑ t,w t*c t) • h := by
    have zero (i : A) : (∑ t,w t*F t (u i) (z i))=0 := by
      have eq := LinearMap.congr_fun (LinearMap.congr_fun old (u i)) (z i)
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using eq
    have cancel : (∑ t,w t • (∑ i,F t (u i) (z i) • ell i))=0 := by
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul,zero,zero_smul]
    calc
      _ = -(∑ t,w t • (∑ i,F t (u i) (z i) • ell i)) + (∑ t,(w t*c t) • h) := by
        simp only [row,c,smul_add,smul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,smul_smul]
      _ = _ := by rw [cancel,neg_zero,zero_add,← Finset.sum_smul]
  constructor
  · rintro ⟨old,bottom⟩
    rw [last old] at bottom
    exact ⟨old,(smul_eq_zero.mp bottom).resolve_right hn⟩
  · rintro ⟨old,cut⟩
    exact ⟨old,(last old).trans (by rw [show (∑ t,w t*c t)=0 from cut,zero_smul])⟩

end CriticalLargeLift

namespace CriticalLargeLift

open _root_.FriedlandOrdinaryH1.CriticalLastSlice.TwoPlanes

theorem selected_step {K U V I T W D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T] [AddCommGroup D] [Module K D]
    (x : I → U) (y : I → V) (mark : T → I) (β : W → T → K) (F : D →ₗ[K] (T → Form K U V))
    (old : Represents x y mark β F) {p : ℕ} (u : Fin p → U) (z : Fin p → V)
    (h : V →ₗ[K] K) (ell : Fin p → V →ₗ[K] K) (hh : h≠0) (hz : ∀ i,h (z i)=0)
    (dual : ∀ i j,ell i (z j)=if i=j then 1 else 0) (hy : ∀ t,h (y (mark t))≠0)
    (R : Submodule K D) (survives : ∀ d,d∈R ↔ ∀ i,(∑ t,β i t*((∑ j,F d t (u j) (z j)*ell j (y (mark t)))/h (y (mark t))))=0) :
    let S := I ⊕ Fin (Module.finrank K V-1)
    ∃ X : S → U × K, ∃ Y : S → V, ∃ H : R →ₗ[K] (T → Form K (U × K) V),
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      Represents X Y (fun t => .inl (mark t)) β H ∧ ∀ d t v,H d t (v,0)=F d.val t v := by
  classical
  intro S
  obtain ⟨B,tag,atZ,adapted⟩ := adapted_basis h hh z ell hz dual
  let X : S → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((∑ i,ell i (B j : V) • u i),1))
  let Y : S → V := Sum.elim y (fun j => (B j : V))
  let row (d : D) (t : T) := -(∑ i,F d t (u i) (z i) • ell i)+
    ((∑ i,F d t (u i) (z i)*ell i (y (mark t)))/h (y (mark t))) • h
  obtain ⟨L,inj,act⟩ := linear_lift F old.1 u z ell h (fun t => y (mark t))
  let H := L.comp R.subtype
  have read (d : R) (t : T) (v : U) : H d t (v,0)=F d.val t v := by
    change L d.val t (v,0)=_
    rw [act]
    simp
  refine ⟨X,Y,H,fun _ => rfl,fun _ => rfl,⟨inj.comp (Submodule.subtype_injective _),?_⟩,read⟩
  intro G
  constructor
  · rintro ⟨samples,left,right,relations⟩
    let f (t : T) := (G t).comp (LinearMap.inl K U K)
    let g (t : T) := G t (0,1)
    have sp (t : T) (v : U × K) : G t v=f t v.1+v.2 • g t := tilted_form_decompose (G t) v.1 v.2
    have facts (t : T) := (multi_normal_iff x y (mark t) h (hy t) u z ell B tag atZ adapted
      (f t) (g t) (G t) (sp t)).mp ⟨samples t,left t,right t⟩
    have cuts (i : W) := (relation_iff u z ell h hh (fun t => y (mark t)) f g (β i) G sp
      (fun t => (facts t).2.2.2)).mp (relations i)
    obtain ⟨d,rep⟩ := (old.2 f).mp ⟨fun t => (facts t).1,fun t => (facts t).2.1,
      fun t => (facts t).2.2.1,fun i => (cuts i).1⟩
    have mem : d∈R := (survives d).mpr (fun i => by rw [rep]; exact (cuts i).2)
    have same (t : T) : g t=row d t := by dsimp only [row]; rw [rep]; exact (facts t).2.2.2
    refine ⟨⟨d,mem⟩,?_⟩
    funext t
    apply LinearMap.ext
    intro v
    change L d t v=G t v
    have extRow : L d t v=F d t v.1+v.2 • row d t := act d t v
    rw [extRow,sp,rep,same]
  · rintro ⟨d,rfl⟩
    have oldData := (old.2 (F d.val)).mpr ⟨d.val,rfl⟩
    have normal (t : T) := (multi_normal_iff x y (mark t) h (hy t) u z ell B tag atZ adapted
      (F d.val t) (row d.val t) (L d.val t) (act d.val t)).mpr
        ⟨oldData.1 t,oldData.2.1 t,oldData.2.2.1 t,rfl⟩
    refine ⟨fun t => (normal t).1,fun t => (normal t).2.1,fun t => (normal t).2.2,?_⟩
    intro i
    exact (relation_iff u z ell h hh (fun t => y (mark t)) (F d.val) (row d.val) (β i) (L d.val)
      (act d.val) (fun _ => rfl)).mpr ⟨oldData.2.2.2 i,(survives d.val).mp d.property i⟩

end CriticalLargeLift

namespace CriticalLargeLift

private theorem final_coordinates {U I T W V : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [AddCommGroup V] [Module ℂ V] [Fintype I] [Fintype T]
    (x : I → U) (y : I → V) (mark : T ↪ I) (β : W → T → ℂ)
    (zero : ∀ G : T → Form ℂ U V,Compatible x y mark β G → G=0) :
    ∃ m : T ↪ Fin (Fintype.card I), ∃ X : Fin (Fintype.card I) → (Fin (Module.finrank ℂ U) → ℂ),
    ∃ Y : Fin (Fintype.card I) → V, ∀ G : T → Form ℂ (Fin (Module.finrank ℂ U) → ℂ) V,
      Compatible X Y m β G → G=0 := by
  classical
  let ids := Fintype.equivFin I
  let coord := (Module.finBasis ℂ U).equivFun
  let m := mark.trans ids.toEmbedding
  let X (i : Fin (Fintype.card I)) := coord (x (ids.symm i))
  let Y (i : Fin (Fintype.card I)) := y (ids.symm i)
  have back (t : T) : ids.symm (m t)=mark t := ids.symm_apply_apply _
  refine ⟨m,X,Y,?_⟩
  rintro G ⟨samples,left,right,rels⟩
  let H (t : T) := (G t).comp coord.toLinearMap
  have result : H=0 := by
    apply zero H
    refine ⟨?_,?_,?_,?_⟩
    · intro t i
      simpa only [H,X,Y,LinearMap.comp_apply,LinearEquiv.coe_coe,ids.symm_apply_apply] using samples t (ids i)
    · intro t p
      simpa only [H,Y,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using left t (coord p)
    · intro t v
      simpa only [H,X,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using right t v
    · intro i
      apply LinearMap.ext
      intro p
      have h := LinearMap.congr_fun (rels i) (coord p)
      simpa only [H,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearMap.zero_apply] using h
  funext t
  apply LinearMap.ext
  intro p
  have h := congrArg (fun fs : T → Form ℂ U V => fs t (coord.symm p)) result
  simpa only [H,LinearMap.comp_apply,LinearEquiv.coe_coe,coord.apply_symm_apply,Pi.zero_apply,
    LinearMap.zero_apply] using h

theorem iterated_vanishing (s u m v b : ℕ) (room : 2*u+1≤b) :
    let T := (Fin u × Fin m) ⊕ Fin v
    let V := Fin b → ℂ
    let β (i : Fin u) (t : T) : ℂ := t.elim (fun z => if i=z.1 then 1 else 0) (fun _ => 1)
    ∀ (U I D : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Fintype I]
      [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D],
    ∀ (x : I → U) (y : I → V) (mark : T ↪ I) (F : D →ₗ[ℂ] (T → Form ℂ U V)),
      Represents x y mark β F →
      (∀ n : ℕ,n≤2*u+1 → ∀ e : Fin n ↪ T,LinearIndependent ℂ (fun j => y (mark (e j)))) →
      (∀ i : Fin u,∀ d : D,(∀ j : Fin m,F d (.inl (i,j))=0) → d=0) →
      Module.finrank ℂ D≤u*s →
      ∃ m' : T ↪ Fin (Fintype.card I+s*(b-1)),
      ∃ X : Fin (Fintype.card I+s*(b-1)) → (Fin (Module.finrank ℂ U+s) → ℂ),
      ∃ Y : Fin (Fintype.card I+s*(b-1)) → V,
      ∀ G : T → Form ℂ (Fin (Module.finrank ℂ U+s) → ℂ) V,Compatible X Y m' β G → G=0 := by
  classical
  intro T V β
  have rankV : Module.finrank ℂ V=b := by simp only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  induction s with
  | zero =>
    intro U I D _ _ _ _ _ _ _ x y mark F old _ _ bound
    rw [Nat.mul_zero] at bound
    rw [show Fintype.card I+0*(b-1)=Fintype.card I by rw [Nat.zero_mul,Nat.add_zero],
      Nat.add_zero (Module.finrank ℂ U)]
    apply final_coordinates x y mark β
    intro G good
    obtain ⟨d,rep⟩ := (old.2 G).mp good
    have trivial : Subsingleton D := (Module.finrank_zero_iff (R:=ℂ) (M:=D)).mp (by omega)
    exact rep.symm.trans ((congrArg F (trivial.elim d 0)).trans F.map_zero)
  | succ s ih =>
    intro U I D _ _ _ _ _ _ _ x y mark F old general exclusive bound
    rcases isEmpty_or_nonempty T with empty | occupied
    · let _ : IsEmpty T := empty
      exact ⟨⟨fun t => isEmptyElim t,fun t => isEmptyElim t⟩,0,0,fun G _ => funext (fun t => isEmptyElim t)⟩
    · let t₀ : T := Classical.choice occupied
      obtain ⟨uu,zz,h,ell,hz,dual,hy,R,survive,rank⟩ :=
        CriticalLargePole.multi_pole_cut (E:=D) (U:=U) (V:=V) u m v (by rw [rankV]; exact room)
          (fun t : T => y (mark t)) F general exclusive
      have hn : h≠0 := fun eq => hy t₀ (by rw [eq]; rfl)
      obtain ⟨X,Y,H,_,atY,next,restrict⟩ := selected_step x y (fun t : T => mark t) β F old uu zz h ell hn hz dual hy R survive
      let S := I ⊕ Fin (Module.finrank ℂ V-1)
      let m' : T ↪ S := mark.trans Function.Embedding.inl
      have gen (n : ℕ) (hn : n≤2*u+1) (e : Fin n ↪ T) : LinearIndependent ℂ (fun j => Y (m' (e j))) := by
        change LinearIndependent ℂ (fun j => Y (.inl (mark (e j))))
        simpa only [atY] using general n hn e
      have sep (i : Fin u) (d : R) (none : ∀ j : Fin m,H d (.inl (i,j))=0) : d=0 := by
        apply Subtype.ext
        apply exclusive i d.val
        intro j
        apply LinearMap.ext
        intro p
        change F d.val (.inl (i,j)) p=0
        rw [← restrict,none,LinearMap.zero_apply]
      have budget : Module.finrank ℂ R≤u*s := by rw [Nat.mul_succ] at bound; omega
      have later := ih (U × ℂ) S (↥R) X Y m' H next gen sep budget
      have rows : Module.finrank ℂ (U × ℂ)+s=Module.finrank ℂ U+(s+1) := by
        rw [Module.finrank_prod,Module.finrank_self]
        omega
      have count : Fintype.card S+s*(b-1)=Fintype.card I+(s+1)*(b-1) := by
        simp only [S,Fintype.card_sum,Fintype.card_fin,rankV,Nat.succ_mul]
        omega
      rwa [count,rows] at later

end CriticalLargeLift

namespace CriticalLargeAxes

def OrdinarySpecimen (a b r m : ℕ) : Prop :=
  ∃ mark : Fin m ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∀ F : Fin m → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
      (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) →
      (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
      (∑ t,F t)=0 → F=0

def PacketSpecimen (a b r m u v : ℕ) : Prop :=
  ∃ mark : ((Fin u × Fin m) ⊕ Fin v) ↪ Fin r,
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : ((Fin u × Fin m) ⊕ Fin v) → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b,(x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j,y (mark t) j*F t (i,j)=0) →
        (∀ t j, ∑ i,x (mark t) i*F t (i,j)=0) →
        (∀ w : Fin u,(∑ j : Fin m,F (.inl (w,j)))+(∑ j : Fin v,F (.inr j))=0) → F=0

end CriticalLargeAxes

namespace CriticalLargeLift

open CriticalNormalPackets (Tags relationSpace)

theorem packet_weight_sum {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {u m v : ℕ}
    (G : Tags u m v → E) (i : Fin u) :
    let β (t : Tags u m v) : K := t.elim (fun z => if i=z.1 then 1 else 0) (fun _ => 1)
    (∑ t,β t • G t)=(∑ j : Fin m,G (.inl (i,j)))+(∑ j : Fin v,G (.inr j)) := by
  intro β
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [β,Sum.elim_inl,Sum.elim_inr,one_smul]
  congr 1
  calc
    _ = ∑ k : Fin u, if i=k then (∑ j : Fin m,G (.inl (k,j))) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases eq : i=k <;> simp [eq]
    _ = _ := by simp

theorem prepared_family {a b r u m v : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (mark : Tags u m v → Fin r) :
    let T := Tags u m v
    let D := relationSpace x y mark
    let β (i : Fin u) (t : T) : ℂ := t.elim (fun z => if i=z.1 then 1 else 0) (fun _ => 1)
    ∃ F : D →ₗ[ℂ] (T → Form ℂ (Fin a → ℂ) (Fin b → ℂ)), Represents x y mark β F ∧
      ∀ (d : D) t,F d t=0 ↔ d.val t=0 := by
  intro T D β
  obtain ⟨E,action⟩ := CriticalDoubleTilt.bilinear_coordinates a b
  let all := LinearEquiv.piCongrRight (fun _ : T => E)
  let F := all.toLinearMap.comp D.subtype
  have read (G : T → Fin a × Fin b → ℂ) : G∈D ↔ Compatible x y mark β (fun t => E (G t)) := by
    constructor
    · intro belongs
      have norm (t : T) := (CriticalDoubleTilt.normal_iff_bilinear x y (mark t) E action (G t)).mp (belongs.1 t)
      refine ⟨fun t => (norm t).1,fun t => (norm t).2.1,fun t => (norm t).2.2,?_⟩
      intro i
      have eq := congrArg E ((packet_weight_sum (K:=ℂ) G i).trans (belongs.2 i))
      simpa only [map_sum,map_smul,map_zero] using eq
    · rintro ⟨sample,left,right,weight⟩
      refine ⟨fun t => (CriticalDoubleTilt.normal_iff_bilinear x y (mark t) E action (G t)).mpr
        ⟨sample t,left t,right t⟩,?_⟩
      intro i
      rw [← packet_weight_sum (K:=ℂ) G i]
      apply E.injective
      simpa only [map_sum,map_smul,map_zero] using weight i
  refine ⟨F,⟨all.injective.comp (Submodule.subtype_injective _),?_⟩,?_⟩
  · intro G
    constructor
    · intro conditions
      let M (t : T) := E.symm (G t)
      have eq (t : T) : E (M t)=G t := E.apply_symm_apply _
      have full : (fun t => E (M t))=G := funext eq
      have member := (read M).mpr (full ▸ conditions)
      exact ⟨⟨M,member⟩,full⟩
    · rintro ⟨d,rfl⟩
      exact (read d.val).mp d.property
  · intro d t
    change E (d.val t)=0 ↔ d.val t=0
    exact ⟨fun eq => E.injective (eq.trans E.map_zero.symm),fun eq => by rw [eq,map_zero]⟩

end CriticalLargeLift

namespace CriticalLargeAxes

theorem packet_of_multi_tilts {a b r h u m v s : ℕ} (ha : 0<a) (hv : 2*u+1≤b)
    (level : r=(a-1)*(b-1)+1-h) (room : u*m+v≤r) (small : v ≤ m) (cut : h*v≤u*s)
    (one : OrdinarySpecimen a b r m) : PacketSpecimen (a+s) b (r+s*(b-1)) m u v := by
  classical
  obtain ⟨mark,_,x,y,_,_,gens,dimension,exclusives⟩ :=
    CriticalNormalPackets.exists_prepared_packet ha hv level room small one
  let T := CriticalNormalPackets.Tags u m v
  let D := CriticalNormalPackets.relationSpace x y mark
  let β (i : Fin u) (t : T) : ℂ := t.elim (fun z => if i=z.1 then 1 else 0) (fun _ => 1)
  obtain ⟨F,rep,tag⟩ := CriticalLargeLift.prepared_family x y mark
  have gen (n : ℕ) (hn : n≤2*u+1) (e : Fin n ↪ T) : LinearIndependent ℂ (fun i => y (mark (e i))) :=
    gens (Fin n) (e.trans mark) (by simpa only [Fintype.card_fin] using hn)
  have exclusive (i : Fin u) (d : D) (hit : ∀ j : Fin m,F d (.inl (i,j))=0) : d=0 :=
    exclusives i d (fun j => (tag d (.inl (i,j))).mp (hit j))
  have raw := CriticalLargeLift.iterated_vanishing s u m v b hv (Fin a → ℂ) (Fin r) (↥D)
    x y mark F rep gen exclusive (dimension.trans cut)
  have count : Fintype.card (Fin r)+s*(b-1)=r+s*(b-1) := by rw [Fintype.card_fin]
  have axes : Module.finrank ℂ (Fin a → ℂ)+s=a+s := by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [count,axes] at raw
  obtain ⟨out,X,Y,zero⟩ := raw
  refine ⟨out,X,Y,?_⟩
  intro G sampled left right relation
  obtain ⟨E,action⟩ := CriticalDoubleTilt.bilinear_coordinates (a+s) b
  let H (t : T) := E (G t)
  have norm (t : T) := (CriticalDoubleTilt.normal_iff_bilinear X Y (out t) E action (G t)).mp
    ⟨sampled t,left t,right t⟩
  have weight (i : Fin u) : (∑ t,β i t • H t)=0 := by
    have eq := congrArg E ((CriticalLargeLift.packet_weight_sum (K:=ℂ) G i).trans (relation i))
    simpa only [H,map_sum,map_smul,map_zero] using eq
  have done := zero H ⟨fun t => (norm t).1,fun t => (norm t).2.1,fun t => (norm t).2.2,weight⟩
  funext t
  change G t=0
  exact E.injective ((congrFun done t : E (G t)=0).trans E.map_zero.symm)

end CriticalLargeAxes

namespace CriticalLargeAxis

lemma ordinary_threshold_step {k v h a b : ℕ} (hk : 3 ≤ k) (hv : v ≤ 2) (hh : 2 ≤ h)
    (ha : 3 ≤ a) (ordered : a ≤ b) (large : k*(h+1)+v ≤ a+b-2) :
    let w := (a+b-2)/(h+1)
    let c := b-w
    let core := (a-1)*(c-1)+1-h
    let full := (a-1)*(b-1)+1-(h+1)
    0<w ∧ c+w=b ∧ 3 ≤ c ∧ k*h+v ≤ a+c-2 ∧
      w+1 ≤ 1+(a+c-2)/h ∧ core+((a-1)*w-1)=full := by
  intro w c core full
  have pos : 0<h+1 := by omega
  have minimum : k ≤ w := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have small : w < b-2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have three := Nat.mul_le_mul_right (h+1) hk
    have lower := Nat.mul_le_mul_left (b-2) (show 3 ≤ h+1 by omega)
    omega
  have joined : c+w=b := Nat.sub_add_cancel (by omega)
  have cmin : 3 ≤ c := by omega
  have pay : h*w ≤ a+c-2 := by
    have q := Nat.div_mul_le_self (a+b-2) (h+1)
    change w*(h+1) ≤ a+b-2 at q
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm w h] at q
    omega
  have preserved : k*h+v ≤ a+c-2 := by
    by_cases exactWidth : w=k
    · have coeff : k*(h+1)=k*h+k := by rw [Nat.mul_add,Nat.mul_one]
      omega
    · have boost := Nat.mul_le_mul_left h (show k+1 ≤ w by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm h k] at boost
      omega
  have mark : w ≤ (a+c-2)/h := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rwa [Nat.mul_comm])
  have dim : a+c-2 ≤ (a-1)*(c-1) := by
    obtain ⟨i,hi⟩ : ∃ i, a=i+3 := ⟨a-3,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j, c=j+3 := ⟨c-3,by omega⟩
    rw [hi,hj,show i+3-1=i+2 by omega,show j+3-1=j+2 by omega,
      show i+3+(j+3)-2=i+j+4 by omega]
    nlinarith only [Nat.zero_le i,Nat.zero_le j,Nat.zero_le (i*j)]
  have cost : h ≤ k*h := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (show 1 ≤ k by omega)
  have core_eq : core+h=(a-1)*(c-1)+1 := Nat.sub_add_cancel (by omega)
  have tail := Nat.mul_pos (show 0 < a-1 by omega) (show 0 < w by omega)
  have split : (a-1)*(b-1)=(a-1)*(c-1)+(a-1)*w := by
    rw [show b-1=c-1+w by omega,Nat.mul_add]
  refine ⟨by omega,joined,cmin,preserved,by omega,?_⟩
  dsimp only [full]
  omega

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt CriticalLargeAxes

private lemma turn_specimen {a b r m : ℕ} (one : OrdinarySpecimen a b r m) :
    OrdinarySpecimen b a r m := by
  obtain ⟨first,x,y,old⟩ := one
  have direct : Direct x y first := fun H normal => old H
    (fun t => (normal t).1) (fun t => (normal t).2.1) (fun t => (normal t).2.2)
  have reverse := transpose_marked_normals first x y direct
  exact ⟨first,y,x,fun H prod row col => reverse H (fun t => ⟨prod t,row t,col t⟩)⟩

theorem ordinary_from_two {k v : ℕ} (hk : 3 ≤ k) (hv : v ≤ 2)
    (initial : ∀ a b : ℕ, 3 ≤ a → a ≤ b → k*2+v ≤ a+b-2 →
      OrdinarySpecimen a b ((a-1)*(b-1)+1-2) (1+(a+b-2)/2))
    (h : ℕ) (hh : 2 ≤ h) :
    ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → k*h+v ≤ a+b-2 →
      OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) := by
  let Good (l a b : ℕ) := OrdinarySpecimen a b ((a-1)*(b-1)+1-l) (1+(a+b-2)/l)
  change ∀ a b, 3 ≤ a → 3 ≤ b → k*h+v ≤ a+b-2 → Good h a b
  have flip (l a b : ℕ) (one : Good l a b) : Good l b a := by
    change OrdinarySpecimen b a ((b-1)*(a-1)+1-l) (1+(b+a-2)/l)
    rw [Nat.mul_comm (b-1) (a-1),Nat.add_comm b a]
    exact turn_specimen one
  induction h,hh using Nat.le_induction with
  | base =>
    intro a b ha hb wide
    rcases le_total a b with order|order
    · exact initial a b ha order wide
    · exact flip 2 b a (initial b a hb order (by omega))
  | succ h hh ih =>
    have ordered (a b : ℕ) (ha : 3 ≤ a) (ab : a ≤ b) (wide : k*(h+1)+v ≤ a+b-2) :
        Good (h+1) a b := by
      let w := (a+b-2)/(h+1)
      let c := b-w
      let r₀ := (a-1)*(c-1)+1-h
      let r := (a-1)*(b-1)+1-(h+1)
      obtain ⟨wpos,join,cbig,cwide,fit,points⟩ := ordinary_threshold_step hk hv hh ha ab wide
      obtain ⟨old,x,y,full⟩ := ih a c ha cbig cwide
      let mark : Fin (w+1) ↪ Fin r₀ := (Fin.castLEEmb fit).trans old
      have direct : Direct x y old := fun H normal => full H
        (fun t => (normal t).1) (fun t => (normal t).2.1) (fun t => (normal t).2.2)
      have small : Direct x y mark := restrict_marked_normals fit old x y direct
      obtain ⟨X,Y,d,nz,sep,_,_⟩ := separated_realization (by omega : 2≤a) (by omega : 2≤c) mark ⟨x,y,small⟩
      have apart (i j : Fin (w+1)) (ne : i≠j) : X (mark i) ∉ Submodule.span ℂ {X (mark j)} := by
        intro member
        obtain ⟨z,eq⟩ := Submodule.mem_span_singleton.mp member
        exact sep i j ne z eq.symm
      have next := split_ordinary (a:=a) (b:=c) (w:=w) (r:=r₀) ha wpos le_rfl mark X Y d nz apart
      dsimp only at next
      rw [show c+w=b from join,show r₀+((a-1)*w-1)=r from points] at next
      obtain ⟨first,xx,yy,ind⟩ := next
      change OrdinarySpecimen a b r (1+w)
      rw [Nat.add_comm 1 w]
      exact ⟨first,xx,yy,fun H pr le ri => ind H (fun t => ⟨pr t,le t,ri t⟩)⟩
    intro a b ha hb wide
    rcases le_total a b with order|order
    · exact ordered a b ha order wide
    · exact flip (h+1) b a (ordered b a hb order (by omega))

private lemma threshold_base (a b : ℕ) (ha : 3 ≤ a) (ab : a ≤ b) (large : 7 ≤ a+b-2)
    (six : a=3 → b=6 → OrdinarySpecimen 3 6 9 4)
    (seven : a=3 → b=7 → OrdinarySpecimen 3 7 11 5) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-2) (1+(a+b-2)/2) := by
  by_cases both : 4≤a
  · exact ordinary_raw 2 a b (by decide) (by omega) (by omega)
  obtain rfl : a=3 := by omega
  by_cases width6 : b=6
  · subst b; exact six rfl rfl
  by_cases width7 : b=7
  · subst b; exact seven rfl rfl
  have long : 8≤b := by omega
  rw [show (3-1)*(b-1)+1-2=(3-1)*(b-1)-1 by omega,show 1+(3+b-2)/2=(3+b)/2 by omega]
  exact CriticalLastSlice.TwoPlanes.Cross.half_batch (a:=3) (b:=b)
    (by decide) (by omega) (Or.inr long) (by omega)

theorem ordinary_three_plus_of_seeds (six : OrdinarySpecimen 3 6 9 4) (seven : OrdinarySpecimen 3 7 11 5)
    (h a b : ℕ) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b) (large : 3*h+1 ≤ a+b-2) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) := by
  apply ordinary_from_two (k:=3) (v:=1) (by decide) (by decide) _ h hh a b ha hb large
  intro A B hA order size
  exact threshold_base A B hA order (by omega) (fun _ _ => six) (fun _ _ => seven)

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalLargeAxes

private lemma ordinary_of_one_packet {a b r m v : ℕ} (one : PacketSpecimen a b r m 1 v) :
    OrdinarySpecimen a b r (m+v) := by
  classical
  obtain ⟨mark,x,y,direct⟩ := one
  let T := (Fin 1 × Fin m) ⊕ Fin v
  let e : T ≃ Fin (m+v) := Fintype.equivFinOfCardEq (by simp [T])
  let first := e.symm.toEmbedding.trans mark
  have points (t : T) : first (e t)=mark t := by change mark (e.symm (e t))=mark t; rw [e.symm_apply_apply]
  refine ⟨first,x,y,?_⟩
  intro H prod row col total
  let F (t : T) := H (e t)
  have sum : (∑ t,F t)=0 := (e.sum_comp H).trans total
  have relation (k : Fin 1) : (∑ j : Fin m,F (.inl (k,j)))+(∑ l : Fin v,F (.inr l))=0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_one] at sum
    simpa only [show k=0 from Subsingleton.elim _ _] using sum
  have zero := direct F (fun t => prod (e t))
    (fun t i => by simpa only [points,F] using row (e t) i)
    (fun t j => by simpa only [points,F] using col (e t) j) relation
  funext t ij
  simpa only [F,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun (congrFun zero (e.symm t)) ij

theorem three_six_specimen : OrdinarySpecimen 3 6 9 4 := by
  have square : OrdinarySpecimen 3 3 3 3 := CriticalSquareFlows.odd_square_marking 3 (by decide) (by decide)
  have narrow : OrdinarySpecimen 3 4 5 3 := CriticalSquareFlows.near_square_of_square 3 (by decide) square
  have packet : PacketSpecimen 6 3 9 3 1 1 := packet_of_multi_tilts
    (h:=2) (a:=4) (b:=3) (r:=5) (m:=3) (u:=1) (v:=1) (s:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (turn_specimen narrow)
  exact turn_specimen (ordinary_of_one_packet packet)

theorem ordinary_three_plus_raw (seven : OrdinarySpecimen 3 7 11 5)
    (h a b : ℕ) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b) (large : 3*h+1 ≤ a+b-2) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) :=
  ordinary_three_plus_of_seeds three_six_specimen seven h a b hh ha hb large

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalLargeAxes

set_option maxHeartbeats 12000000 in

set_option maxRecDepth 10000 in

theorem three_seven_specimen : OrdinarySpecimen 3 7 11 5 := by
  let pick : Fin 5 ↪ Fin 11 := Fin.castLEEmb (by decide)
  let x : Fin 11 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, -1, 2], ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1]]
  let y : Fin 11 → Fin 7 → ℂ := ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, -1, 1, -1, 0], ![0, 0, 0, 0, 1, 1, -1], ![1, 0, 1, -1, -1, -1, 0], ![-1, 1, -1, -1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 1, -1, 1, 0, 0, -1]]
  refine ⟨pick,x,y,?_⟩
  intro F outer rows cols total
  let f (t : Fin 5) (i : Fin 3) (j : Fin 7) : ℂ := F t (i,j)
  have ry0 (i : Fin 3) : f 0 i 0 = 0 := by
    simpa [f,pick,y,Fin.sum_univ_succ] using rows 0 i
  have lx0 (j : Fin 7) : f 0 0 j = 0 := by
    have h := cols 0 j
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change ((1 : ℂ) * f 0 0 j + ((0 : ℂ) * f 0 1 j + ((0 : ℂ) * f 0 2 j + (0 : ℂ)))) = 0 at h
    linear_combination h
  have ry1 (i : Fin 3) : f 1 i 1 = 0 := by
    simpa [f,pick,y,Fin.sum_univ_succ] using rows 1 i
  have lx1 (j : Fin 7) : f 1 1 j = 0 := by
    have h := cols 1 j
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change ((0 : ℂ) * f 1 0 j + ((1 : ℂ) * f 1 1 j + ((0 : ℂ) * f 1 2 j + (0 : ℂ)))) = 0 at h
    linear_combination h
  have ry2 (i : Fin 3) : f 2 i 2 = 0 := by
    simpa [f,pick,y,Fin.sum_univ_succ] using rows 2 i
  have lx2 (j : Fin 7) : f 2 2 j = 0 := by
    have h := cols 2 j
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change ((0 : ℂ) * f 2 0 j + ((0 : ℂ) * f 2 1 j + ((1 : ℂ) * f 2 2 j + (0 : ℂ)))) = 0 at h
    linear_combination h
  have ry3 (i : Fin 3) : f 3 i 3 = 0 := by
    simpa [f,pick,y,Fin.sum_univ_succ] using rows 3 i
  have lx3 (j : Fin 7) : f 3 0 j + f 3 1 j + f 3 2 j = 0 := by
    have h := cols 3 j
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change ((1 : ℂ) * f 3 0 j + ((1 : ℂ) * f 3 1 j + ((1 : ℂ) * f 3 2 j + (0 : ℂ)))) = 0 at h
    linear_combination h
  have ry4 (i : Fin 3) : f 4 i 4 = 0 := by
    simpa [f,pick,y,Fin.sum_univ_succ] using rows 4 i
  have lx4 (j : Fin 7) : f 4 0 j - f 4 1 j + 2 * f 4 2 j = 0 := by
    have h := cols 4 j
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change ((1 : ℂ) * f 4 0 j + ((-1 : ℂ) * f 4 1 j + ((2 : ℂ) * f 4 2 j + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op0 (t : Fin 5) : f t 0 0 = 0 := by
    have h := outer t 0
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (1 : ℂ) * f t 0 0 + ((1 : ℂ) * (0 : ℂ) * f t 0 1 + ((1 : ℂ) * (0 : ℂ) * f t 0 2 + ((1 : ℂ) * (0 : ℂ) * f t 0 3 + ((1 : ℂ) * (0 : ℂ) * f t 0 4 + ((1 : ℂ) * (0 : ℂ) * f t 0 5 + ((1 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (1 : ℂ) * f t 1 0 + ((0 : ℂ) * (0 : ℂ) * f t 1 1 + ((0 : ℂ) * (0 : ℂ) * f t 1 2 + ((0 : ℂ) * (0 : ℂ) * f t 1 3 + ((0 : ℂ) * (0 : ℂ) * f t 1 4 + ((0 : ℂ) * (0 : ℂ) * f t 1 5 + ((0 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (1 : ℂ) * f t 2 0 + ((0 : ℂ) * (0 : ℂ) * f t 2 1 + ((0 : ℂ) * (0 : ℂ) * f t 2 2 + ((0 : ℂ) * (0 : ℂ) * f t 2 3 + ((0 : ℂ) * (0 : ℂ) * f t 2 4 + ((0 : ℂ) * (0 : ℂ) * f t 2 5 + ((0 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op1 (t : Fin 5) : f t 1 1 = 0 := by
    have h := outer t 1
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((0 : ℂ) * (0 : ℂ) * f t 0 0 + ((0 : ℂ) * (1 : ℂ) * f t 0 1 + ((0 : ℂ) * (0 : ℂ) * f t 0 2 + ((0 : ℂ) * (0 : ℂ) * f t 0 3 + ((0 : ℂ) * (0 : ℂ) * f t 0 4 + ((0 : ℂ) * (0 : ℂ) * f t 0 5 + ((0 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 1 0 + ((1 : ℂ) * (1 : ℂ) * f t 1 1 + ((1 : ℂ) * (0 : ℂ) * f t 1 2 + ((1 : ℂ) * (0 : ℂ) * f t 1 3 + ((1 : ℂ) * (0 : ℂ) * f t 1 4 + ((1 : ℂ) * (0 : ℂ) * f t 1 5 + ((1 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (0 : ℂ) * f t 2 0 + ((0 : ℂ) * (1 : ℂ) * f t 2 1 + ((0 : ℂ) * (0 : ℂ) * f t 2 2 + ((0 : ℂ) * (0 : ℂ) * f t 2 3 + ((0 : ℂ) * (0 : ℂ) * f t 2 4 + ((0 : ℂ) * (0 : ℂ) * f t 2 5 + ((0 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op2 (t : Fin 5) : f t 2 2 = 0 := by
    have h := outer t 2
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((0 : ℂ) * (0 : ℂ) * f t 0 0 + ((0 : ℂ) * (0 : ℂ) * f t 0 1 + ((0 : ℂ) * (1 : ℂ) * f t 0 2 + ((0 : ℂ) * (0 : ℂ) * f t 0 3 + ((0 : ℂ) * (0 : ℂ) * f t 0 4 + ((0 : ℂ) * (0 : ℂ) * f t 0 5 + ((0 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (0 : ℂ) * f t 1 0 + ((0 : ℂ) * (0 : ℂ) * f t 1 1 + ((0 : ℂ) * (1 : ℂ) * f t 1 2 + ((0 : ℂ) * (0 : ℂ) * f t 1 3 + ((0 : ℂ) * (0 : ℂ) * f t 1 4 + ((0 : ℂ) * (0 : ℂ) * f t 1 5 + ((0 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 2 0 + ((1 : ℂ) * (0 : ℂ) * f t 2 1 + ((1 : ℂ) * (1 : ℂ) * f t 2 2 + ((1 : ℂ) * (0 : ℂ) * f t 2 3 + ((1 : ℂ) * (0 : ℂ) * f t 2 4 + ((1 : ℂ) * (0 : ℂ) * f t 2 5 + ((1 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op3 (t : Fin 5) : f t 0 3 + f t 1 3 + f t 2 3 = 0 := by
    have h := outer t 3
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (0 : ℂ) * f t 0 0 + ((1 : ℂ) * (0 : ℂ) * f t 0 1 + ((1 : ℂ) * (0 : ℂ) * f t 0 2 + ((1 : ℂ) * (1 : ℂ) * f t 0 3 + ((1 : ℂ) * (0 : ℂ) * f t 0 4 + ((1 : ℂ) * (0 : ℂ) * f t 0 5 + ((1 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 1 0 + ((1 : ℂ) * (0 : ℂ) * f t 1 1 + ((1 : ℂ) * (0 : ℂ) * f t 1 2 + ((1 : ℂ) * (1 : ℂ) * f t 1 3 + ((1 : ℂ) * (0 : ℂ) * f t 1 4 + ((1 : ℂ) * (0 : ℂ) * f t 1 5 + ((1 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 2 0 + ((1 : ℂ) * (0 : ℂ) * f t 2 1 + ((1 : ℂ) * (0 : ℂ) * f t 2 2 + ((1 : ℂ) * (1 : ℂ) * f t 2 3 + ((1 : ℂ) * (0 : ℂ) * f t 2 4 + ((1 : ℂ) * (0 : ℂ) * f t 2 5 + ((1 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op4 (t : Fin 5) : f t 0 4 - f t 1 4 + 2 * f t 2 4 = 0 := by
    have h := outer t 4
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (0 : ℂ) * f t 0 0 + ((1 : ℂ) * (0 : ℂ) * f t 0 1 + ((1 : ℂ) * (0 : ℂ) * f t 0 2 + ((1 : ℂ) * (0 : ℂ) * f t 0 3 + ((1 : ℂ) * (1 : ℂ) * f t 0 4 + ((1 : ℂ) * (0 : ℂ) * f t 0 5 + ((1 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((-1 : ℂ) * (0 : ℂ) * f t 1 0 + ((-1 : ℂ) * (0 : ℂ) * f t 1 1 + ((-1 : ℂ) * (0 : ℂ) * f t 1 2 + ((-1 : ℂ) * (0 : ℂ) * f t 1 3 + ((-1 : ℂ) * (1 : ℂ) * f t 1 4 + ((-1 : ℂ) * (0 : ℂ) * f t 1 5 + ((-1 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((2 : ℂ) * (0 : ℂ) * f t 2 0 + ((2 : ℂ) * (0 : ℂ) * f t 2 1 + ((2 : ℂ) * (0 : ℂ) * f t 2 2 + ((2 : ℂ) * (0 : ℂ) * f t 2 3 + ((2 : ℂ) * (1 : ℂ) * f t 2 4 + ((2 : ℂ) * (0 : ℂ) * f t 2 5 + ((2 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op5 (t : Fin 5) : -f t 0 0 - f t 0 3 + f t 0 4 - f t 0 5 - f t 1 0 - f t 1 3 + f t 1 4 - f t 1 5 = 0 := by
    have h := outer t 5
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (-1 : ℂ) * f t 0 0 + ((1 : ℂ) * (0 : ℂ) * f t 0 1 + ((1 : ℂ) * (0 : ℂ) * f t 0 2 + ((1 : ℂ) * (-1 : ℂ) * f t 0 3 + ((1 : ℂ) * (1 : ℂ) * f t 0 4 + ((1 : ℂ) * (-1 : ℂ) * f t 0 5 + ((1 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (-1 : ℂ) * f t 1 0 + ((1 : ℂ) * (0 : ℂ) * f t 1 1 + ((1 : ℂ) * (0 : ℂ) * f t 1 2 + ((1 : ℂ) * (-1 : ℂ) * f t 1 3 + ((1 : ℂ) * (1 : ℂ) * f t 1 4 + ((1 : ℂ) * (-1 : ℂ) * f t 1 5 + ((1 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (-1 : ℂ) * f t 2 0 + ((0 : ℂ) * (0 : ℂ) * f t 2 1 + ((0 : ℂ) * (0 : ℂ) * f t 2 2 + ((0 : ℂ) * (-1 : ℂ) * f t 2 3 + ((0 : ℂ) * (1 : ℂ) * f t 2 4 + ((0 : ℂ) * (-1 : ℂ) * f t 2 5 + ((0 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op6 (t : Fin 5) : f t 0 4 + f t 0 5 - f t 0 6 - f t 1 4 - f t 1 5 + f t 1 6 = 0 := by
    have h := outer t 6
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (0 : ℂ) * f t 0 0 + ((1 : ℂ) * (0 : ℂ) * f t 0 1 + ((1 : ℂ) * (0 : ℂ) * f t 0 2 + ((1 : ℂ) * (0 : ℂ) * f t 0 3 + ((1 : ℂ) * (1 : ℂ) * f t 0 4 + ((1 : ℂ) * (1 : ℂ) * f t 0 5 + ((1 : ℂ) * (-1 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((-1 : ℂ) * (0 : ℂ) * f t 1 0 + ((-1 : ℂ) * (0 : ℂ) * f t 1 1 + ((-1 : ℂ) * (0 : ℂ) * f t 1 2 + ((-1 : ℂ) * (0 : ℂ) * f t 1 3 + ((-1 : ℂ) * (1 : ℂ) * f t 1 4 + ((-1 : ℂ) * (1 : ℂ) * f t 1 5 + ((-1 : ℂ) * (-1 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (0 : ℂ) * f t 2 0 + ((0 : ℂ) * (0 : ℂ) * f t 2 1 + ((0 : ℂ) * (0 : ℂ) * f t 2 2 + ((0 : ℂ) * (0 : ℂ) * f t 2 3 + ((0 : ℂ) * (1 : ℂ) * f t 2 4 + ((0 : ℂ) * (1 : ℂ) * f t 2 5 + ((0 : ℂ) * (-1 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op7 (t : Fin 5) : f t 0 0 + f t 0 2 - f t 0 3 - f t 0 4 - f t 0 5 + f t 2 0 + f t 2 2 - f t 2 3 - f t 2 4 - f t 2 5 = 0 := by
    have h := outer t 7
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (1 : ℂ) * f t 0 0 + ((1 : ℂ) * (0 : ℂ) * f t 0 1 + ((1 : ℂ) * (1 : ℂ) * f t 0 2 + ((1 : ℂ) * (-1 : ℂ) * f t 0 3 + ((1 : ℂ) * (-1 : ℂ) * f t 0 4 + ((1 : ℂ) * (-1 : ℂ) * f t 0 5 + ((1 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (1 : ℂ) * f t 1 0 + ((0 : ℂ) * (0 : ℂ) * f t 1 1 + ((0 : ℂ) * (1 : ℂ) * f t 1 2 + ((0 : ℂ) * (-1 : ℂ) * f t 1 3 + ((0 : ℂ) * (-1 : ℂ) * f t 1 4 + ((0 : ℂ) * (-1 : ℂ) * f t 1 5 + ((0 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (1 : ℂ) * f t 2 0 + ((1 : ℂ) * (0 : ℂ) * f t 2 1 + ((1 : ℂ) * (1 : ℂ) * f t 2 2 + ((1 : ℂ) * (-1 : ℂ) * f t 2 3 + ((1 : ℂ) * (-1 : ℂ) * f t 2 4 + ((1 : ℂ) * (-1 : ℂ) * f t 2 5 + ((1 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op8 (t : Fin 5) : -f t 0 0 + f t 0 1 - f t 0 2 - f t 0 3 + f t 0 4 + f t 2 0 - f t 2 1 + f t 2 2 + f t 2 3 - f t 2 4 = 0 := by
    have h := outer t 8
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((1 : ℂ) * (-1 : ℂ) * f t 0 0 + ((1 : ℂ) * (1 : ℂ) * f t 0 1 + ((1 : ℂ) * (-1 : ℂ) * f t 0 2 + ((1 : ℂ) * (-1 : ℂ) * f t 0 3 + ((1 : ℂ) * (1 : ℂ) * f t 0 4 + ((1 : ℂ) * (0 : ℂ) * f t 0 5 + ((1 : ℂ) * (0 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((0 : ℂ) * (-1 : ℂ) * f t 1 0 + ((0 : ℂ) * (1 : ℂ) * f t 1 1 + ((0 : ℂ) * (-1 : ℂ) * f t 1 2 + ((0 : ℂ) * (-1 : ℂ) * f t 1 3 + ((0 : ℂ) * (1 : ℂ) * f t 1 4 + ((0 : ℂ) * (0 : ℂ) * f t 1 5 + ((0 : ℂ) * (0 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((-1 : ℂ) * (-1 : ℂ) * f t 2 0 + ((-1 : ℂ) * (1 : ℂ) * f t 2 1 + ((-1 : ℂ) * (-1 : ℂ) * f t 2 2 + ((-1 : ℂ) * (-1 : ℂ) * f t 2 3 + ((-1 : ℂ) * (1 : ℂ) * f t 2 4 + ((-1 : ℂ) * (0 : ℂ) * f t 2 5 + ((-1 : ℂ) * (0 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op9 (t : Fin 5) : f t 1 6 + f t 2 6 = 0 := by
    have h := outer t 9
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((0 : ℂ) * (0 : ℂ) * f t 0 0 + ((0 : ℂ) * (0 : ℂ) * f t 0 1 + ((0 : ℂ) * (0 : ℂ) * f t 0 2 + ((0 : ℂ) * (0 : ℂ) * f t 0 3 + ((0 : ℂ) * (0 : ℂ) * f t 0 4 + ((0 : ℂ) * (0 : ℂ) * f t 0 5 + ((0 : ℂ) * (1 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 1 0 + ((1 : ℂ) * (0 : ℂ) * f t 1 1 + ((1 : ℂ) * (0 : ℂ) * f t 1 2 + ((1 : ℂ) * (0 : ℂ) * f t 1 3 + ((1 : ℂ) * (0 : ℂ) * f t 1 4 + ((1 : ℂ) * (0 : ℂ) * f t 1 5 + ((1 : ℂ) * (1 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 2 0 + ((1 : ℂ) * (0 : ℂ) * f t 2 1 + ((1 : ℂ) * (0 : ℂ) * f t 2 2 + ((1 : ℂ) * (0 : ℂ) * f t 2 3 + ((1 : ℂ) * (0 : ℂ) * f t 2 4 + ((1 : ℂ) * (0 : ℂ) * f t 2 5 + ((1 : ℂ) * (1 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have op10 (t : Fin 5) : f t 1 1 - f t 1 2 + f t 1 3 - f t 1 6 - f t 2 1 + f t 2 2 - f t 2 3 + f t 2 6 = 0 := by
    have h := outer t 10
    simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero] at h
    change (((0 : ℂ) * (0 : ℂ) * f t 0 0 + ((0 : ℂ) * (1 : ℂ) * f t 0 1 + ((0 : ℂ) * (-1 : ℂ) * f t 0 2 + ((0 : ℂ) * (1 : ℂ) * f t 0 3 + ((0 : ℂ) * (0 : ℂ) * f t 0 4 + ((0 : ℂ) * (0 : ℂ) * f t 0 5 + ((0 : ℂ) * (-1 : ℂ) * f t 0 6 + (0 : ℂ)))))))) + (((1 : ℂ) * (0 : ℂ) * f t 1 0 + ((1 : ℂ) * (1 : ℂ) * f t 1 1 + ((1 : ℂ) * (-1 : ℂ) * f t 1 2 + ((1 : ℂ) * (1 : ℂ) * f t 1 3 + ((1 : ℂ) * (0 : ℂ) * f t 1 4 + ((1 : ℂ) * (0 : ℂ) * f t 1 5 + ((1 : ℂ) * (-1 : ℂ) * f t 1 6 + (0 : ℂ)))))))) + (((-1 : ℂ) * (0 : ℂ) * f t 2 0 + ((-1 : ℂ) * (1 : ℂ) * f t 2 1 + ((-1 : ℂ) * (-1 : ℂ) * f t 2 2 + ((-1 : ℂ) * (1 : ℂ) * f t 2 3 + ((-1 : ℂ) * (0 : ℂ) * f t 2 4 + ((-1 : ℂ) * (0 : ℂ) * f t 2 5 + ((-1 : ℂ) * (-1 : ℂ) * f t 2 6 + (0 : ℂ)))))))) + (0 : ℂ)))) = 0 at h
    linear_combination h
  have totalAt (i : Fin 3) (j : Fin 7) : f 0 i j + f 1 i j + f 2 i j + f 3 i j + f 4 i j = 0 := by
    have h := congrFun total (i,j)
    simp [Finset.sum_apply,Fin.sum_univ_succ] at h
    dsimp only [f]
    linear_combination h
  have h0 : f 0 0 0 = 0 := by
    exact ry0 0
  have h1 : f 0 1 0 = 0 := by
    exact ry0 1
  have h2 : f 0 2 0 = 0 := by
    exact ry0 2
  have h3 : f 0 0 1 = 0 := by
    exact lx0 1
  have h4 : f 0 0 2 = 0 := by
    exact lx0 2
  have h5 : f 0 0 3 = 0 := by
    exact lx0 3
  have h6 : f 0 0 4 = 0 := by
    exact lx0 4
  have h7 : f 0 0 5 = 0 := by
    exact lx0 5
  have h8 : f 0 0 6 = 0 := by
    exact lx0 6
  have h9 : f 0 1 1 = 0 := by
    exact op1 0
  have h10 : f 0 2 2 = 0 := by
    exact op2 0
  have h11 : f 1 0 1 = 0 := by
    exact ry1 0
  have h12 : f 1 1 1 = 0 := by
    exact ry1 1
  have h13 : f 1 2 1 = 0 := by
    exact ry1 2
  have h14 : f 1 1 0 = 0 := by
    exact lx1 0
  have h15 : f 1 1 2 = 0 := by
    exact lx1 2
  have h16 : f 1 1 3 = 0 := by
    exact lx1 3
  have h17 : f 1 1 4 = 0 := by
    exact lx1 4
  have h18 : f 1 1 5 = 0 := by
    exact lx1 5
  have h19 : f 1 1 6 = 0 := by
    exact lx1 6
  have h20 : f 1 0 0 = 0 := by
    exact op0 1
  have h21 : f 1 2 2 = 0 := by
    exact op2 1
  have h22 : f 1 2 6 = 0 := by
    linear_combination (op9 1) - h19
  have h23 : f 1 2 3 = 0 := by
    linear_combination -(op10 1) + h12 - h13 - h15 + h16 - h19 + h21 + h22
  have h24 : f 1 0 3 = 0 := by
    linear_combination (op3 1) - h16 - h23
  have h25 : f 2 0 2 = 0 := by
    exact ry2 0
  have h26 : f 2 1 2 = 0 := by
    exact ry2 1
  have h27 : f 2 2 2 = 0 := by
    exact ry2 2
  have h28 : f 2 2 0 = 0 := by
    exact lx2 0
  have h29 : f 2 2 1 = 0 := by
    exact lx2 1
  have h30 : f 2 2 3 = 0 := by
    exact lx2 3
  have h31 : f 2 2 4 = 0 := by
    exact lx2 4
  have h32 : f 2 2 5 = 0 := by
    exact lx2 5
  have h33 : f 2 2 6 = 0 := by
    exact lx2 6
  have h34 : f 2 0 0 = 0 := by
    exact op0 2
  have h35 : f 2 1 1 = 0 := by
    exact op1 2
  have h36 : f 2 1 6 = 0 := by
    linear_combination (op9 2) - h33
  have h37 : f 2 1 3 = 0 := by
    linear_combination (op10 2) + h26 - h27 + h29 + h30 - h33 - h35 + h36
  have h38 : f 2 0 3 = 0 := by
    linear_combination (op3 2) - h30 - h37
  have h39 : f 3 0 3 = 0 := by
    exact ry3 0
  have h40 : f 3 1 3 = 0 := by
    exact ry3 1
  have h41 : f 3 2 3 = 0 := by
    exact ry3 2
  have h42 : f 3 0 0 = 0 := by
    exact op0 3
  have h43 : f 3 1 1 = 0 := by
    exact op1 3
  have h44 : f 3 2 2 = 0 := by
    exact op2 3
  have h45 : f 4 0 4 = 0 := by
    exact ry4 0
  have h46 : f 4 1 4 = 0 := by
    exact ry4 1
  have h47 : f 4 2 4 = 0 := by
    exact ry4 2
  have h48 : f 4 0 0 = 0 := by
    exact op0 4
  have h49 : f 4 1 1 = 0 := by
    exact op1 4
  have h50 : f 4 2 2 = 0 := by
    exact op2 4
  have h51 : f 4 0 3 = 0 := by
    linear_combination (totalAt 0 3) - h5 - h24 - h38 - h39
  have h52 : f 0 1 3 + f 0 2 3 = 0 := by
    linear_combination (op3 0) - h5
  have h53 : f 0 1 6 + f 0 2 6 = 0 := by
    exact op9 0
  have h54 : -f 1 0 4 + f 1 0 5 = 0 := by
    linear_combination -(op5 1) - h14 - h16 + h17 - h18 - h20 - h24
  have h55 : -f 2 0 4 + f 2 1 4 = 0 := by
    linear_combination -(op4 2) + 2 * h31
  have h56 : f 2 0 4 + f 2 0 5 = 0 := by
    linear_combination -(op7 2) + h25 + h27 + h28 - h30 - h31 - h32 + h34 - h38
  have h57 : f 2 0 1 + f 2 0 4 = 0 := by
    linear_combination (op8 2) + h25 - h27 - h28 + h29 - h30 + h31 + h34 + h38
  have h58 : f 3 1 0 + f 3 2 0 = 0 := by
    linear_combination (lx3 0) - h42
  have h59 : f 3 0 1 + f 3 2 1 = 0 := by
    linear_combination (lx3 1) - h43
  have h60 : f 3 0 2 + f 3 1 2 = 0 := by
    linear_combination (lx3 2) - h44
  have h61 : f 3 1 6 + f 3 2 6 = 0 := by
    exact op9 3
  have h62 : f 3 0 6 = 0 := by
    linear_combination (lx3 6) - h61
  have h63 : -f 4 0 2 + f 4 1 2 = 0 := by
    linear_combination -(lx4 2) + 2 * h50
  have h64 : f 4 1 3 + f 4 2 3 = 0 := by
    linear_combination (op3 4) - h51
  have h65 : 3 * f 4 2 3 = 0 := by
    linear_combination (lx4 3) - h51 + h64
  have h66 : 3 * f 0 2 3 = 0 := by
    linear_combination -3 * (totalAt 1 3) + 3 * h16 + 3 * h37 + 3 * h40 + 3 * h52 + 3 * h64 - h65
  have h67 : -3 * f 0 1 4 + 3 * f 0 1 5 = 0 := by
    linear_combination -3 * (op5 0) - 3 * h0 - 3 * h1 - 3 * h5 + 3 * h6 - 3 * h7 - 3 * h52 + h66
  have h68 : 3 * f 0 2 4 + 3 * f 0 2 5 = 0 := by
    linear_combination -3 * (op7 0) + 3 * h0 + 3 * h2 + 3 * h4 - 3 * h5 - 3 * h6 - 3 * h7 + 3 * h10 - h66
  have h69 : 3 * f 0 2 1 + 3 * f 0 2 4 = 0 := by
    linear_combination -3 * (op8 0) - 3 * h0 + 3 * h2 + 3 * h3 - 3 * h4 - 3 * h5 + 3 * h6 + 3 * h10 + h66
  have h70 : f 4 1 6 + f 4 2 6 = 0 := by
    exact op9 4
  have h71 : f 0 1 4 - 2 * f 0 2 4 = 0 := by
    linear_combination -(op4 0) + h6
  have h72 : f 1 0 4 + 2 * f 1 2 4 = 0 := by
    linear_combination (op4 1) + h17
  have h73 : -2 * f 1 0 4 + f 1 0 6 = 0 := by
    linear_combination -(op6 1) - h17 - h18 + h19 + h54
  have h74 : f 4 1 0 - 2 * f 4 2 0 = 0 := by
    linear_combination -(lx4 0) + h48
  have h75 : f 4 0 1 + 2 * f 4 2 1 = 0 := by
    linear_combination (lx4 1) + h49
  have h76 : f 4 0 6 - 3 * f 4 1 6 = 0 := by
    linear_combination (lx4 6) - 2 * h70
  have h77 : 3 * f 0 1 6 - 12 * f 0 2 4 = 0 := by
    linear_combination 3 * (op6 0) - 3 * h6 - 3 * h7 + 3 * h8 + h67 + 6 * h71
  have h78 : 3 * f 0 1 2 + 21 * f 0 2 4 = 0 := by
    linear_combination -3 * (op10 0) + 3 * h9 + 3 * h10 + 3 * h52 + 3 * h53 - 2 * h66 - h69 - 2 * h77
  have h79 : 2 * f 0 2 4 - f 1 0 4 + 2 * f 3 2 4 = 0 := by
    linear_combination 2 * (totalAt 2 4) - 2 * h31 - 2 * h47 - h72
  have h80 : f 2 0 4 + f 2 0 6 + f 2 1 5 = 0 := by
    linear_combination -(op6 2) + h36 - h55 + h56
  have h81 : f 3 0 5 + f 3 1 5 + f 3 2 5 = 0 := by
    exact lx3 5
  have h82 : f 1 0 2 + f 3 0 2 + f 4 0 2 = 0 := by
    linear_combination (totalAt 0 2) - h4 - h25
  have h83 : f 1 0 4 + f 2 0 4 + f 3 0 4 = 0 := by
    linear_combination (totalAt 0 4) - h6 - h45
  have h84 : f 1 2 0 + f 3 2 0 + f 4 2 0 = 0 := by
    linear_combination (totalAt 2 0) - h2 - h28
  have h85 : -3 * f 0 2 4 + 3 * f 3 2 1 + 3 * f 4 2 1 = 0 := by
    linear_combination 3 * (totalAt 2 1) - 3 * h13 - 3 * h29 - h69
  have h86 : f 4 0 5 - f 4 1 5 + 2 * f 4 2 5 = 0 := by
    exact lx4 5
  have h87 : 3 * f 4 0 5 + 3 * f 4 1 5 + 6 * f 4 2 0 = 0 := by
    linear_combination -3 * (op5 4) + 3 * h45 + 3 * h46 - 3 * h48 - 3 * h51 - 3 * h64 + h65 - 3 * h74
  have h88 : 6 * f 4 0 2 + 12 * f 4 2 0 = 0 := by
    linear_combination 6 * (op7 4) + 6 * h45 + 6 * h47 - 6 * h48 - 6 * h50 + 6 * h51 + 2 * h65 + 3 * h86 + h87
  have h89 : -18 * f 4 2 0 + 18 * f 4 2 1 = 0 := by
    linear_combination -6 * (op8 4) + 6 * h45 - 6 * h47 - 6 * h48 + 6 * h50 - 6 * h51 + 2 * h65 + 6 * h75 - h88
  have h90 : 36 * f 4 1 6 - 18 * f 4 2 0 = 0 := by
    linear_combination -18 * (op10 4) + 18 * h49 + 18 * h50 - 18 * h63 + 18 * h64 - 12 * h65 + 18 * h70 - 3 * h88 - h89
  have h91 : 36 * f 4 1 5 + 54 * f 4 2 0 = 0 := by
    linear_combination -18 * (op6 4) + 18 * h45 - 18 * h46 - 18 * h76 + 6 * h87 - h90
  have h92 : f 2 1 0 - f 3 2 0 + 2 * f 4 2 0 = 0 := by
    linear_combination (totalAt 1 0) - h1 - h14 - h58 - h74
  have h93 : 144 * f 0 2 4 + 36 * f 3 1 6 + 18 * f 4 2 0 = 0 := by
    linear_combination 36 * (totalAt 1 6) - 36 * h19 - 36 * h36 - 12 * h77 - h90
  have h94 : 126 * f 0 2 4 + 18 * f 3 0 2 + 36 * f 4 2 0 = 0 := by
    linear_combination 18 * (op10 3) - 18 * h40 + 18 * h41 - 18 * h43 - 18 * h44 + 18 * h60 - 18 * h61 + 6 * h85 - h89 + h93
  have h95 : -2 * f 0 2 4 + f 1 0 4 + 2 * f 3 0 4 + 2 * f 3 1 4 = 0 := by
    linear_combination 2 * (lx3 4) - h79
  have h96 : -6 * f 0 2 4 + 3 * f 1 0 4 + 4 * f 3 0 4 = 0 := by
    linear_combination 2 * (op4 3) - 2 * h79 + h95
  have h97 : 18 * f 0 2 4 + 9 * f 1 0 4 - 36 * f 4 2 0 = 0 := by
    linear_combination 36 * (totalAt 0 1) - 36 * h3 - 36 * h11 - 36 * h57 - 36 * h59 - 36 * h75 + 36 * h83 + 12 * h85 + 2 * h89 - 9 * h96
  have h98 : 36 * f 3 0 5 - 36 * f 3 1 5 - 162 * f 4 2 0 = 0 := by
    linear_combination 36 * (op6 3) + 36 * h62 - h93 + 18 * h95 - 18 * h96 + 4 * h97
  have h99 : -36 * f 0 2 4 + 36 * f 3 1 5 + 324 * f 4 2 0 = 0 := by
    linear_combination 36 * (totalAt 0 5) - 36 * h7 - 36 * h54 - 36 * h56 + 36 * h83 - 12 * h87 + h91 - 9 * h96 - 5 * h97 - h98
  have h100 : 36 * f 3 2 0 + 414 * f 4 2 0 = 0 := by
    linear_combination 36 * (op5 3) + 36 * h39 + 36 * h40 + 36 * h42 + 36 * h58 - 18 * h95 + 2 * h97 + h98 + 2 * h99
  have h101 : -360 * f 0 2 4 + 450 * f 4 2 0 = 0 := by
    linear_combination 36 * (op8 1) - 36 * h11 + 36 * h13 + 36 * h20 - 36 * h21 - 36 * h23 + 36 * h24 + 18 * h72 + 36 * h82 - 36 * h84 - 6 * h88 - 2 * h94 - 6 * h97 + h100
  have h102 : 21780 * f 0 2 4 = 0 := by
    linear_combination -900 * (op7 3) - 900 * h39 - 900 * h41 + 900 * h42 + 900 * h44 - 450 * h79 - 900 * h81 + 50 * h94 - 225 * h96 + 25 * h97 + 25 * h99 + 25 * h100 - 43 * h101
  have h103 : 108900 * f 1 2 5 = 0 := by
    linear_combination -108900 * (op7 1) + 108900 * h20 + 108900 * h21 - 108900 * h23 - 108900 * h24 - 108900 * h54 - 54450 * h72 + 108900 * h82 + 108900 * h84 - 18150 * h88 - 6050 * h94 - 18150 * h97 - 3025 * h100 + 2057 * h101 + 84 * h102
  have h104 : 108900 * f 2 1 5 = 0 := by
    linear_combination -108900 * (op5 2) - 108900 * h34 - 108900 * h37 - 108900 * h38 + 108900 * h55 - 108900 * h56 + 326700 * h83 - 108900 * h92 - 81675 * h96 - 9075 * h97 - 3025 * h100 + 2541 * h101 + 27 * h102
  have z54 : f 2 1 5 = 0 := by
    have val : (108900 : ℂ) * f 2 1 5 = 0 := h104
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z40 : f 1 2 5 = 0 := by
    have val : (108900 : ℂ) * f 1 2 5 = 0 := h103
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z18 : f 0 2 4 = 0 := by
    have val : (21780 : ℂ) * f 0 2 4 = 0 := h102
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z98 : f 4 2 0 = 0 := by
    have val : (450 : ℂ) * f 4 2 0 = 0 := by simpa [z18] using h101
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z77 : f 3 2 0 = 0 := by
    have val : (36 : ℂ) * f 3 2 0 = 0 := by simpa [z98] using h100
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z75 : f 3 1 5 = 0 := by
    have val : (36 : ℂ) * f 3 1 5 = 0 := by simpa [z98,z18] using h99
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z68 : f 3 0 5 = 0 := by
    have val : (36 : ℂ) * f 3 0 5 = 0 := by simpa [z75,z98] using h98
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z25 : f 1 0 4 = 0 := by
    have val : (9 : ℂ) * f 1 0 4 = 0 := by simpa [z18,z98] using h97
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z67 : f 3 0 4 = 0 := by
    have val : (4 : ℂ) * f 3 0 4 = 0 := by simpa [z18,z25] using h96
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z74 : f 3 1 4 = 0 := by
    have val : (2 : ℂ) * f 3 1 4 = 0 := by simpa [z67,z18,z25] using h95
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z65 : f 3 0 2 = 0 := by
    have val : (18 : ℂ) * f 3 0 2 = 0 := by simpa [z18,z98] using h94
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z76 : f 3 1 6 = 0 := by
    have val : (36 : ℂ) * f 3 1 6 = 0 := by simpa [z18,z98] using h93
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z49 : f 2 1 0 = 0 := by
    simpa [z77,z98] using h92
  have z96 : f 4 1 5 = 0 := by
    have val : (36 : ℂ) * f 4 1 5 = 0 := by simpa [z98] using h91
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z97 : f 4 1 6 = 0 := by
    have val : (36 : ℂ) * f 4 1 6 = 0 := by simpa [z98] using h90
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z99 : f 4 2 1 = 0 := by
    have val : (18 : ℂ) * f 4 2 1 = 0 := by simpa [z98] using h89
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z86 : f 4 0 2 = 0 := by
    have val : (6 : ℂ) * f 4 0 2 = 0 := by simpa [z98] using h88
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z89 : f 4 0 5 = 0 := by
    have val : (3 : ℂ) * f 4 0 5 = 0 := by simpa [z96,z98] using h87
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z103 : f 4 2 5 = 0 := by
    have val : (2 : ℂ) * f 4 2 5 = 0 := by simpa [z89,z96] using h86
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z78 : f 3 2 1 = 0 := by
    have val : (3 : ℂ) * f 3 2 1 = 0 := by simpa [z99,z18] using h85
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z35 : f 1 2 0 = 0 := by
    simpa [z77,z98] using h84
  have z46 : f 2 0 4 = 0 := by
    simpa [z25,z67] using h83
  have z23 : f 1 0 2 = 0 := by
    simpa [z65,z86] using h82
  have z82 : f 3 2 5 = 0 := by
    simpa [z68,z75] using h81
  have z48 : f 2 0 6 = 0 := by
    simpa [z54,z46] using h80
  have z81 : f 3 2 4 = 0 := by
    have val : (2 : ℂ) * f 3 2 4 = 0 := by simpa [z18,z25] using h79
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z9 : f 0 1 2 = 0 := by
    have val : (3 : ℂ) * f 0 1 2 = 0 := by simpa [z18] using h78
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z13 : f 0 1 6 = 0 := by
    have val : (3 : ℂ) * f 0 1 6 = 0 := by simpa [z18] using h77
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z90 : f 4 0 6 = 0 := by
    simpa [z97] using h76
  have z85 : f 4 0 1 = 0 := by
    simpa [z99] using h75
  have z91 : f 4 1 0 = 0 := by
    simpa [z98] using h74
  have z27 : f 1 0 6 = 0 := by
    simpa [z25] using h73
  have z39 : f 1 2 4 = 0 := by
    have val : (2 : ℂ) * f 1 2 4 = 0 := by simpa [z25] using h72
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z11 : f 0 1 4 = 0 := by
    simpa [z18] using h71
  have z104 : f 4 2 6 = 0 := by
    simpa [z97] using h70
  have z15 : f 0 2 1 = 0 := by
    have val : (3 : ℂ) * f 0 2 1 = 0 := by simpa [z18] using h69
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z19 : f 0 2 5 = 0 := by
    have val : (3 : ℂ) * f 0 2 5 = 0 := by simpa [z18] using h68
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z12 : f 0 1 5 = 0 := by
    have val : (3 : ℂ) * f 0 1 5 = 0 := by simpa [z11] using h67
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z17 : f 0 2 3 = 0 := by
    have val : (3 : ℂ) * f 0 2 3 = 0 := h66
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z101 : f 4 2 3 = 0 := by
    have val : (3 : ℂ) * f 4 2 3 = 0 := h65
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have z94 : f 4 1 3 = 0 := by
    simpa [z101] using h64
  have z93 : f 4 1 2 = 0 := by
    simpa [z86] using h63
  have z69 : f 3 0 6 = 0 := by
    exact h62
  have z83 : f 3 2 6 = 0 := by
    simpa [z76] using h61
  have z72 : f 3 1 2 = 0 := by
    simpa [z65] using h60
  have z64 : f 3 0 1 = 0 := by
    simpa [z78] using h59
  have z70 : f 3 1 0 = 0 := by
    simpa [z77] using h58
  have z43 : f 2 0 1 = 0 := by
    simpa [z46] using h57
  have z47 : f 2 0 5 = 0 := by
    simpa [z46] using h56
  have z53 : f 2 1 4 = 0 := by
    simpa [z46] using h55
  have z26 : f 1 0 5 = 0 := by
    simpa [z25] using h54
  have z20 : f 0 2 6 = 0 := by
    simpa [z13] using h53
  have z10 : f 0 1 3 = 0 := by
    simpa [z17] using h52
  have z87 : f 4 0 3 = 0 := by
    exact h51
  have z100 : f 4 2 2 = 0 := by
    exact h50
  have z92 : f 4 1 1 = 0 := by
    exact h49
  have z84 : f 4 0 0 = 0 := by
    exact h48
  have z102 : f 4 2 4 = 0 := by
    exact h47
  have z95 : f 4 1 4 = 0 := by
    exact h46
  have z88 : f 4 0 4 = 0 := by
    exact h45
  have z79 : f 3 2 2 = 0 := by
    exact h44
  have z71 : f 3 1 1 = 0 := by
    exact h43
  have z63 : f 3 0 0 = 0 := by
    exact h42
  have z80 : f 3 2 3 = 0 := by
    exact h41
  have z73 : f 3 1 3 = 0 := by
    exact h40
  have z66 : f 3 0 3 = 0 := by
    exact h39
  have z45 : f 2 0 3 = 0 := by
    exact h38
  have z52 : f 2 1 3 = 0 := by
    exact h37
  have z55 : f 2 1 6 = 0 := by
    exact h36
  have z50 : f 2 1 1 = 0 := by
    exact h35
  have z42 : f 2 0 0 = 0 := by
    exact h34
  have z62 : f 2 2 6 = 0 := by
    exact h33
  have z61 : f 2 2 5 = 0 := by
    exact h32
  have z60 : f 2 2 4 = 0 := by
    exact h31
  have z59 : f 2 2 3 = 0 := by
    exact h30
  have z57 : f 2 2 1 = 0 := by
    exact h29
  have z56 : f 2 2 0 = 0 := by
    exact h28
  have z58 : f 2 2 2 = 0 := by
    exact h27
  have z51 : f 2 1 2 = 0 := by
    exact h26
  have z44 : f 2 0 2 = 0 := by
    exact h25
  have z24 : f 1 0 3 = 0 := by
    exact h24
  have z38 : f 1 2 3 = 0 := by
    exact h23
  have z41 : f 1 2 6 = 0 := by
    exact h22
  have z37 : f 1 2 2 = 0 := by
    exact h21
  have z21 : f 1 0 0 = 0 := by
    exact h20
  have z34 : f 1 1 6 = 0 := by
    exact h19
  have z33 : f 1 1 5 = 0 := by
    exact h18
  have z32 : f 1 1 4 = 0 := by
    exact h17
  have z31 : f 1 1 3 = 0 := by
    exact h16
  have z30 : f 1 1 2 = 0 := by
    exact h15
  have z28 : f 1 1 0 = 0 := by
    exact h14
  have z36 : f 1 2 1 = 0 := by
    exact h13
  have z29 : f 1 1 1 = 0 := by
    exact h12
  have z22 : f 1 0 1 = 0 := by
    exact h11
  have z16 : f 0 2 2 = 0 := by
    exact h10
  have z8 : f 0 1 1 = 0 := by
    exact h9
  have z6 : f 0 0 6 = 0 := by
    exact h8
  have z5 : f 0 0 5 = 0 := by
    exact h7
  have z4 : f 0 0 4 = 0 := by
    exact h6
  have z3 : f 0 0 3 = 0 := by
    exact h5
  have z2 : f 0 0 2 = 0 := by
    exact h4
  have z1 : f 0 0 1 = 0 := by
    exact h3
  have z14 : f 0 2 0 = 0 := by
    exact h2
  have z7 : f 0 1 0 = 0 := by
    exact h1
  have z0 : f 0 0 0 = 0 := by
    exact h0
  funext t ij
  obtain ⟨i,j⟩ := ij
  change f t i j = 0
  fin_cases t <;> fin_cases i <;> fin_cases j
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7
  · exact z8
  · exact z9
  · exact z10
  · exact z11
  · exact z12
  · exact z13
  · exact z14
  · exact z15
  · exact z16
  · exact z17
  · exact z18
  · exact z19
  · exact z20
  · exact z21
  · exact z22
  · exact z23
  · exact z24
  · exact z25
  · exact z26
  · exact z27
  · exact z28
  · exact z29
  · exact z30
  · exact z31
  · exact z32
  · exact z33
  · exact z34
  · exact z35
  · exact z36
  · exact z37
  · exact z38
  · exact z39
  · exact z40
  · exact z41
  · exact z42
  · exact z43
  · exact z44
  · exact z45
  · exact z46
  · exact z47
  · exact z48
  · exact z49
  · exact z50
  · exact z51
  · exact z52
  · exact z53
  · exact z54
  · exact z55
  · exact z56
  · exact z57
  · exact z58
  · exact z59
  · exact z60
  · exact z61
  · exact z62
  · exact z63
  · exact z64
  · exact z65
  · exact z66
  · exact z67
  · exact z68
  · exact z69
  · exact z70
  · exact z71
  · exact z72
  · exact z73
  · exact z74
  · exact z75
  · exact z76
  · exact z77
  · exact z78
  · exact z79
  · exact z80
  · exact z81
  · exact z82
  · exact z83
  · exact z84
  · exact z85
  · exact z86
  · exact z87
  · exact z88
  · exact z89
  · exact z90
  · exact z91
  · exact z92
  · exact z93
  · exact z94
  · exact z95
  · exact z96
  · exact z97
  · exact z98
  · exact z99
  · exact z100
  · exact z101
  · exact z102
  · exact z103
  · exact z104

end CriticalLargeAxis

end

section

namespace CriticalLargeAxis

open CriticalLargeAxes

theorem ordinary_optimal_raw (h a b : ℕ) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (large : 3*h+1 ≤ a+b-2) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) :=
  ordinary_three_plus_raw three_seven_specimen h a b hh ha hb large

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalLargeAxes

theorem four_four_specimen : OrdinarySpecimen 4 4 7 3 := by
  classical
  let e : (Fin 4 ⊕ Fin 3) ≃ Fin 7 := finSumFinEquiv
  let prev : Fin 3 → Fin 3 := ![2,0,1]
  let unit (i u : Fin 4) : ℂ := if u=i then 1 else 0
  let X : (Fin 4 ⊕ Fin 3) → Fin 4 → ℂ :=
    Sum.elim unit (fun i u => unit i.castSucc u + unit 3 u)
  let Y : (Fin 4 ⊕ Fin 3) → Fin 4 → ℂ :=
    Sum.elim unit (fun i u => unit 3 u - unit (prev i).castSucc u)
  let mark : Fin 3 ↪ Fin 7 := ⟨fun i => e (.inl i.castSucc), fun i j h =>
    Fin.ext (congrArg (fun v : Fin 4 => v.val) (Sum.inl.inj (e.injective h)))⟩
  refine ⟨mark, fun s => X (e.symm s), fun s => Y (e.symm s), ?_⟩
  intro F outer row col total
  have rightArm (t : Fin 3) (i : Fin 4) : F t (i,t.castSucc)=0 := by
    have h := row t i
    change (∑ j : Fin 4,Y (e.symm (e (.inl t.castSucc))) j * F t (i,j))=0 at h
    simpa [Y,unit,ite_mul] using h
  have leftArm (t : Fin 3) (j : Fin 4) : F t (t.castSucc,j)=0 := by
    have h := col t j
    change (∑ i : Fin 4,X (e.symm (e (.inl t.castSucc))) i * F t (i,j))=0 at h
    simpa [X,unit,ite_mul] using h
  have diag (t : Fin 3) (i : Fin 4) : F t (i,i)=0 := by
    simpa [X,Y,unit,Fintype.sum_prod_type,ite_mul] using outer t (e (.inl i))
  have sumAt (i j : Fin 4) : (∑ t, F t (i,j))=0 := by
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun total (i,j)
  have onlyThree (g : Fin 3 → ℂ) (i j t : Fin 3) (distinct : i≠j)
      (gi : g i=0) (gj : g j=0) (all : (∑ k,g k)=0) : g t=0 := by
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp_all [Fin.sum_univ_three]
  have top (t i j : Fin 3) : F t (i.castSucc,j.castSucc)=0 := by
    by_cases eq : i=j
    · subst j
      exact diag t i.castSucc
    · exact onlyThree (fun k => F k (i.castSucc,j.castSucc)) i j t eq
        (leftArm i j.castSucc) (rightArm j i.castSucc) (sumAt i.castSucc j.castSucc)
  have paired (t i : Fin 3) : F t (i.castSucc,3)=F t (3,(prev i).castSucc) := by
    have h := outer t (e (.inr i))
    simp [X,Y,unit,Fintype.sum_prod_type,add_mul,mul_sub,sub_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul] at h
    linear_combination h + top t i (prev i) - diag t 3
  have right (t i : Fin 3) : F t (i.castSucc,3)=0 := by
    have distinct : i≠prev i := by fin_cases i <;> decide
    exact onlyThree (fun k => F k (i.castSucc,3)) i (prev i) t distinct
      (leftArm i 3) ((paired (prev i) i).trans (rightArm (prev i) 3)) (sumAt i.castSucc 3)
  have bottom (t j : Fin 3) : F t (3,j.castSucc)=0 := by
    have hit : ∃ i,prev i=j := by
      fin_cases j
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
    obtain ⟨i,rfl⟩ := hit
    exact (paired t i).symm.trans (right t i)
  funext t p
  obtain ⟨i,j⟩ := p
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact Fin.lastCases (diag t 3) (fun j => bottom t j) j
  · exact Fin.lastCases (right t i) (fun j => top t i j) j

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt CriticalLargeAxes

private lemma band_transpose {h a b m : ℕ}
    (one : OrdinarySpecimen a b ((a-1)*(b-1)+1-h) m) :
    OrdinarySpecimen b a ((b-1)*(a-1)+1-h) m := by
  rw [Nat.mul_comm (b-1) (a-1)]
  obtain ⟨mark,x,y,d⟩ := one
  have direct : Direct x y mark := fun F normal => d F
    (fun t => (normal t).1) (fun t => (normal t).2.1) (fun t => (normal t).2.2)
  have reversed := transpose_marked_normals mark x y direct
  exact ⟨mark,y,x,fun F pr le ri => reversed F (fun t => ⟨pr t,le t,ri t⟩)⟩

private lemma pad_two_normal_columns {a c m : ℕ} (ha : 3 ≤ a) (hc : 3 ≤ c)
    (one : OrdinarySpecimen a c ((a-1)*(c-1)-1) m) :
    ∀ b, c ≤ b → OrdinarySpecimen a b ((a-1)*(b-1)-1) m := by
  intro b cb
  induction b,cb using Nat.le_induction with
  | base => exact one
  | succ b cb ih =>
    have hit := CriticalSquareFlows.add_one_column (by omega : 0<a) ih
    have area : (a-1)*((b+1)-1)=(a-1)*(b-1)+(a-1) := by
      rw [show b+1-1=(b-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    have positive := Nat.mul_pos (show 0<a-1 by omega) (show 0<b-1 by omega)
    rwa [show (a-1)*(b-1)-1+(a-1)=(a-1)*((b+1)-1)-1 by omega] at hit

theorem level_two_three_marks (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-2) 3 := by
  have square : OrdinarySpecimen 3 3 3 3 := CriticalSquareFlows.odd_square_marking 3 (by decide) (by decide)
  have row := pad_two_normal_columns (a:=3) (c:=3) (m:=3) (by decide) (by decide) square b hb
  have col : OrdinarySpecimen b 3 ((b-1)*(3-1)+1-2) 3 := band_transpose (h:=2) row
  have big := pad_two_normal_columns (a:=b) (c:=3) (m:=3) hb (by decide) col a ha
  exact band_transpose (h:=2) big

private lemma add_two_columns {a c r : ℕ} (ha : 3 ≤ a) (hc : 2 ≤ c) (one : OrdinarySpecimen a c r 3) :
    OrdinarySpecimen a (c+2) (r+((a-1)*2-1)) 3 := by
  obtain ⟨mark,x,y,good⟩ := one
  have direct : Direct x y mark := fun F normal => good F
    (fun t => (normal t).1) (fun t => (normal t).2.1) (fun t => (normal t).2.2)
  obtain ⟨X,Y,d,nz,sep,_,_⟩ := separated_realization (by omega : 2≤a) hc mark ⟨x,y,direct⟩
  have apart (i j : Fin 3) (ne : i≠j) : X (mark i) ∉ Submodule.span ℂ {X (mark j)} := by
    intro member
    obtain ⟨z,eq⟩ := Submodule.mem_span_singleton.mp member
    exact sep i j ne z eq.symm
  obtain ⟨first,XX,YY,D⟩ := split_ordinary (w:=2) ha (by decide) (by decide) mark X Y d nz apart
  exact ⟨first,XX,YY,fun F pr le ri => D F (fun t => ⟨pr t,le t,ri t⟩)⟩

theorem ordinary_fixed_three {h : ℕ} (hh : 2 ≤ h) :
    ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → 2*h ≤ a+b-2 →
      (a+b-2=2*h → a%2=0 → b%2=0 → OrdinarySpecimen 4 4 7 3) →
      OrdinarySpecimen a b ((a-1)*(b-1)+1-h) 3 := by
  induction h,hh using Nat.le_induction with
  | base => exact fun a b ha hb _ _ => level_two_three_marks a b ha hb
  | succ h hh ih =>
    have ordered (a b : ℕ) (ha : 3 ≤ a) (ab : a ≤ b) (big : 2*(h+1) ≤ a+b-2)
        (need : a+b-2=2*(h+1) → a%2=0 → b%2=0 → OrdinarySpecimen 4 4 7 3) :
        OrdinarySpecimen a b ((a-1)*(b-1)+1-(h+1)) 3 := by
      by_cases narrow : b ≤ 4
      · obtain rfl : h=2 := by omega
        obtain rfl : a=4 := by omega
        obtain rfl : b=4 := by omega
        exact need rfl rfl rfl
      let c := b-2
      have room : 3 ≤ c := by dsimp only [c]; omega
      have join : c+2=b := by dsimp only [c]; omega
      have old := ih a c ha room (by omega) (fun eq evenA evenC => need (by omega) evenA (by omega))
      have dim : a+c-2 ≤ (a-1)*(c-1) := by
        obtain ⟨i,hi⟩ : ∃ i, a=i+3 := ⟨a-3,by omega⟩
        obtain ⟨j,hj⟩ : ∃ j, c=j+3 := ⟨c-3,by omega⟩
        rw [hi,hj,show i+3-1=i+2 by omega,show j+3-1=j+2 by omega,
          show i+3+(j+3)-2=i+j+4 by omega]
        nlinarith only [Nat.zero_le i,Nat.zero_le j,Nat.zero_le (i*j)]
      have prod : (a-1)*(b-1)=(a-1)*(c-1)+(a-1)*2 := by
        rw [show b-1=(c-1)+2 by omega,Nat.mul_add]
      have points : (a-1)*(c-1)+1-h+((a-1)*2-1)=(a-1)*(b-1)+1-(h+1) := by omega
      have out := add_two_columns ha (by omega : 2 ≤ c) old
      rwa [join,points] at out
    intro a b ha hb big need
    rcases le_total a b with order|order
    · exact ordered a b ha order big need
    · exact band_transpose (h:=h+1) (ordered b a hb order (by omega)
        (fun eq evenB evenA => need (by omega) evenA evenB))

theorem ordinary_except_three_local (h a b : ℕ) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (big : 2*h ≤ a+b-2) (off : a+b-2≠3*h)
    (need : a+b-2=2*h → a%2=0 → b%2=0 → OrdinarySpecimen 4 4 7 3) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) := by
  by_cases upper : 3*h+1 ≤ a+b-2
  · exact ordinary_optimal_raw h a b hh ha hb upper
  have count : (a+b-2)/h=2 := Nat.div_eq_of_lt_le big (by omega)
  rw [count]
  exact ordinary_fixed_three hh a b ha hb big need

theorem ordinary_except_three_of_four_square (four : OrdinarySpecimen 4 4 7 3)
    (h a b : ℕ) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (big : 2*h ≤ a+b-2) (off : a+b-2≠3*h) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) :=
  ordinary_except_three_local h a b hh ha hb big off (fun _ _ _ => four)

end CriticalLargeAxis

namespace CriticalLargeAxis

open CriticalDoubleTilt CriticalLargeAxes

private lemma band_one_row {a b r m v : ℕ} (one : PacketSpecimen a b r m 1 v) :
    OrdinarySpecimen a b r (m+v) := by
  classical
  obtain ⟨mark,x,y,direct⟩ := one
  let T := (Fin 1 × Fin m) ⊕ Fin v
  let e : T ≃ Fin (m+v) := Fintype.equivFinOfCardEq (by simp [T])
  let first := e.symm.toEmbedding.trans mark
  have points (t : T) : first (e t)=mark t := by change mark (e.symm (e t))=mark t; rw [e.symm_apply_apply]
  refine ⟨first,x,y,?_⟩
  intro H prod row col total
  let F (t : T) := H (e t)
  have sum : (∑ t,F t)=0 := (e.sum_comp H).trans total
  have relation (k : Fin 1) : (∑ j : Fin m,F (.inl (k,j)))+(∑ l : Fin v,F (.inr l))=0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_one] at sum
    simpa only [show k=0 from Subsingleton.elim _ _] using sum
  have zero := direct F (fun t => prod (e t))
    (fun t i => by simpa only [points,F] using row (e t) i)
    (fun t j => by simpa only [points,F] using col (e t) j) relation
  funext t ij
  simpa only [F,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun (congrFun zero (e.symm t)) ij

private lemma add_three_columns {a c r : ℕ} (ha : 3 ≤ a) (hc : 2 ≤ c)
    (one : OrdinarySpecimen a c r 4) :
    OrdinarySpecimen a (c+3) (r+((a-1)*3-1)) 4 := by
  obtain ⟨mark,x,y,good⟩ := one
  have direct : Direct x y mark := fun F normal => good F
    (fun t => (normal t).1) (fun t => (normal t).2.1) (fun t => (normal t).2.2)
  obtain ⟨X,Y,d,nz,sep,_,_⟩ := separated_realization (by omega : 2≤a) hc mark ⟨x,y,direct⟩
  have apart (i j : Fin 4) (ne : i≠j) : X (mark i) ∉ Submodule.span ℂ {X (mark j)} := by
    intro member
    obtain ⟨z,eq⟩ := Submodule.mem_span_singleton.mp member
    exact sep i j ne z eq.symm
  obtain ⟨first,XX,YY,D⟩ := split_ordinary (w:=3) ha (by decide) (by decide) mark X Y d nz apart
  exact ⟨first,XX,YY,fun F pr le ri => D F (fun t => ⟨pr t,le t,ri t⟩)⟩

theorem three_times_bases :
    OrdinarySpecimen 3 8 12 4 ∧ OrdinarySpecimen 4 7 16 4 ∧ OrdinarySpecimen 5 6 18 4 := by
  have square : OrdinarySpecimen 3 3 3 3 := CriticalSquareFlows.odd_square_marking 3 (by decide) (by decide)
  have small : OrdinarySpecimen 3 5 6 3 := add_two_columns (a:=3) (c:=3)
    (by decide) (by decide) square
  have swapped : OrdinarySpecimen 5 3 6 3 := band_transpose (h:=3) (a:=3) (b:=5) small
  have three_eight : PacketSpecimen 8 3 12 3 1 1 := packet_of_multi_tilts
    (h:=3) (a:=5) (b:=3) (r:=6) (m:=3) (u:=1) (v:=1) (s:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) swapped
  have five_six : PacketSpecimen 6 5 18 3 1 1 := packet_of_multi_tilts
    (h:=3) (a:=3) (b:=5) (r:=6) (m:=3) (u:=1) (v:=1) (s:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) small
  have core : OrdinarySpecimen 4 4 8 4 := ordinary_raw 2 4 4 (by decide) (by decide) (by decide)
  refine ⟨?_,add_three_columns (a:=4) (c:=4) (by decide) (by decide) core,?_⟩
  · exact band_transpose (h:=3) (a:=8) (b:=3) (band_one_row three_eight)
  · exact band_transpose (h:=3) (a:=6) (b:=5) (band_one_row five_six)

theorem ordinary_on_three_line {h : ℕ} (hh : 3 ≤ h) :
    ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → a+b-2=3*h →
      OrdinarySpecimen a b ((a-1)*(b-1)+1-h) 4 := by
  induction h,hh using Nat.le_induction with
  | base =>
    have ordered (a b : ℕ) (ha : 3 ≤ a) (ab : a ≤ b) (sum : a+b-2=9) :
        OrdinarySpecimen a b ((a-1)*(b-1)+1-3) 4 := by
      obtain ⟨left,middle,right⟩ := three_times_bases
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : (a=3 ∧ b=8) ∨ (a=4 ∧ b=7) ∨ (a=5 ∧ b=6) := by omega
      · exact left
      · exact middle
      · exact right
    intro a b ha hb sum
    rcases le_total a b with order|order
    · exact ordered a b ha order sum
    · exact band_transpose (h:=3) (ordered b a hb order (by omega))
  | succ h hh ih =>
    have ordered (a b : ℕ) (ha : 3 ≤ a) (ab : a ≤ b) (sum : a+b-2=3*(h+1)) :
        OrdinarySpecimen a b ((a-1)*(b-1)+1-(h+1)) 4 := by
      let c := b-3
      have room : 3 ≤ c := by dsimp only [c]; omega
      have join : c+3=b := by dsimp only [c]; omega
      have oldsum : a+c-2=3*h := by omega
      have core := ih a c ha room oldsum
      have sizes := ordinary_threshold_step (k:=3) (v:=0) (by decide) (by decide)
        (show 2 ≤ h by omega) ha ab (by omega : 3*(h+1)+0 ≤ a+b-2)
      have floor : (a+b-2)/(h+1)=3 := by rw [sum,Nat.mul_div_cancel _ (by omega : 0<h+1)]
      have count := sizes.2.2.2.2.2
      rw [floor] at count
      have out := add_three_columns ha (by omega : 2≤c) core
      rwa [join,show (a-1)*(c-1)+1-h+((a-1)*3-1)=(a-1)*(b-1)+1-(h+1) from count] at out
    intro a b ha hb sum
    rcases le_total a b with order|order
    · exact ordered a b ha order sum
    · exact band_transpose (h:=h+1) (ordered b a hb order (by omega))

theorem ordinary_twice_raw (h a b : ℕ) (hh : 2 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (big : 2*h ≤ a+b-2) (exception : ¬(h=2 ∧ ((a=3 ∧ b=5) ∨ (a=5 ∧ b=3)))) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) := by
  by_cases line : a+b-2=3*h
  · rw [show (a+b-2)/h=3 by rw [line,Nat.mul_div_cancel _ (by omega : 0<h)]]
    by_cases base : h=2
    · subst h
      obtain ⟨rfl,rfl⟩ : a=4 ∧ b=4 := by omega
      exact ordinary_raw 2 4 4 (by decide) (by decide) (by decide)
    · exact ordinary_on_three_line (by omega : 3≤h) a b ha hb line
  · exact ordinary_except_three_of_four_square four_four_specimen h a b hh ha hb big line

theorem ordinary_twice_large (h a b : ℕ) (hh : 3 ≤ h) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (big : 2*h ≤ a+b-2) :
    OrdinarySpecimen a b ((a-1)*(b-1)+1-h) (1+(a+b-2)/h) :=
  ordinary_twice_raw h a b (by omega) ha hb big (by omega)

end CriticalLargeAxis

namespace CriticalLargeAxes

theorem ordinary_two_marks {a b r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (room : (a-2)*(b-2)+2 ≤ r) : OrdinarySpecimen a b r 2 := by
  classical
  let T := Fin 2 ⊕ (Fin (a-2) × Fin (b-2))
  have size : Fintype.card T ≤ Fintype.card (Fin r) := by
    simpa only [T,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.add_comm 2] using room
  obtain ⟨samples⟩ := Function.Embedding.nonempty_of_card_le size
  let mark : Fin 2 ↪ Fin r := Function.Embedding.inl.trans samples
  let coords : T → Fin a × Fin b := Sum.elim
    (fun t => (Fin.castLE ha t,Fin.castLE hb t))
    (fun ij => (⟨ij.1.val+2,by have := ij.1.isLt; omega⟩,⟨ij.2.val+2,by have := ij.2.isLt; omega⟩))
  let pos := Function.extend samples coords (fun _ => (⟨0,by omega⟩,⟨0,by omega⟩))
  have atPoint (t : T) : pos (samples t)=coords t := samples.injective.extend_apply _ _ _
  let x (p : Fin r) (i : Fin a) : ℂ := if i=(pos p).1 then 1 else 0
  let y (p : Fin r) (j : Fin b) : ℂ := if j=(pos p).2 then 1 else 0
  refine ⟨mark,x,y,?_⟩
  intro F sampled rows cols sumF
  have row (t : Fin 2) (j : Fin b) : F t (Fin.castLE ha t,j)=0 := by
    have atMark : pos (mark t)=coords (.inl t) := atPoint (.inl t)
    simpa [x,atMark,coords,ite_mul] using cols t j
  have col (t : Fin 2) (i : Fin a) : F t (i,Fin.castLE hb t)=0 := by
    have atMark : pos (mark t)=coords (.inl t) := atPoint (.inl t)
    simpa [y,atMark,coords,ite_mul] using rows t i
  have all (t : Fin 2) (z : T) : F t (coords z)=0 := by
    simpa [x,y,atPoint,Fintype.sum_prod_type,ite_mul] using sampled t (samples z)
  have share (t s : Fin 2) (ij : Fin a × Fin b) (van : F s ij=0) : F t ij=0 := by
    have both := congrFun sumF ij
    simp only [Fin.sum_univ_two,Pi.add_apply,Pi.zero_apply] at both
    have cases (k : Fin 2) : k=0 ∨ k=1 := by fin_cases k <;> decide
    rcases cases s with rfl|rfl <;> rcases cases t with rfl|rfl <;>
      first | exact van | simpa [van] using both
  funext t ij
  rcases ij with ⟨i,j⟩
  change F t (i,j)=0
  by_cases hi : i.val<2
  · let s : Fin 2 := ⟨i.val,hi⟩
    have same : Fin.castLE ha s=i := Fin.ext rfl
    exact share t s _ (by simpa only [same] using row s j)
  by_cases hj : j.val<2
  · let s : Fin 2 := ⟨j.val,hj⟩
    have same : Fin.castLE hb s=j := Fin.ext rfl
    exact share t s _ (by simpa only [same] using col s i)
  let left : Fin (a-2) := ⟨i.val-2,by have := i.isLt; omega⟩
  let right : Fin (b-2) := ⟨j.val-2,by have := j.isLt; omega⟩
  have coord : coords (.inr (left,right))=(i,j) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [coords,left,right] <;> omega
  exact coord ▸ all t (.inr (left,right))

theorem two_marks_level_budget {a b r h : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (level : r+h=(a-1)*(b-1)+1) :
    (a-2)*(b-2)+2 ≤ r ↔ h+2 ≤ a+b-2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
  have calcLevel : (2+x-1)*(2+y-1)+1=(2+x-2)*(2+y-2)+(2+x+(2+y)-2) := by
    rw [show 2+x-1=x+1 by omega,show 2+y-1=y+1 by omega,
      show 2+x-2=x by omega,show 2+y-2=y by omega,show 2+x+(2+y)-2=x+y+2 by omega]
    ring
  rw [calcLevel] at level
  omega

theorem ordinary_two_mark_interval {a b r h : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (level : r+h=(a-1)*(b-1)+1) (lo : h+2 ≤ a+b-2) (hi : a+b-2<2*h) :
    OrdinarySpecimen a b r (1+(a+b-2)/h) := by
  have hp : 0<h := by omega
  have lower : 1 ≤ (a+b-2)/h := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have upper : (a+b-2)/h<2 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  rw [show (a+b-2)/h=1 by omega]
  exact ordinary_two_marks ha hb ((two_marks_level_budget ha hb level).mpr lo)

end CriticalLargeAxes

end

section

namespace CriticalRationalPackets

open Arxiv.«0805.3777» CriticalLargeAxes

theorem ordinary_at_width {h A B r : ℕ} (hh : 3 ≤ h) (ha : 3 ≤ A) (hb : 3 ≤ B)
    (width : h+2 ≤ A+B-2) (level : r+h=(A-1)*(B-1)+1) :
    OrdinarySpecimen A B r (1+(A+B-2)/h) := by
  by_cases high : 2*h ≤ A+B-2
  · rw [show r=(A-1)*(B-1)+1-h by omega]
    exact CriticalLargeAxis.ordinary_twice_large h A B hh ha hb high
  · exact ordinary_two_mark_interval (by omega) (by omega) level width (by omega)

end CriticalRationalPackets

end

end FriedlandOrdinaryH1

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2.H1 := by
  intro a b r h ha ab hh width level
  exact FriedlandOrdinaryH1.CriticalRationalPackets.ordinary_at_width hh
    ((by decide : 3 ≤ 4).trans ha) (((by decide : 3 ≤ 4).trans ha).trans ab) width level
