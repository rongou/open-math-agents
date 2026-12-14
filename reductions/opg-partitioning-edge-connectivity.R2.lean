import OMAStatements.S_opg_partitioning_edge_connectivity
namespace OMA.R_opg_partitioning_edge_connectivity_R2
open OMA.S_opg_partitioning_edge_connectivity Finset Relation
open scoped Classical

/-!
# DeVos's partition conjecture on rings of bipartite blocks
Credit: @Deldor14. Source: Open Problem Garden, Partitioning edge-connectivity.

Write k = a+b+2. It suffices to solve the problem on balanced simple bipartite
graphs consisting of disjoint K_{k,k}'s and a matching between different
blocks. In particular every degree is k or k+1. The two remaining cases
distinguish a connected part from two multiply edge-connected parts.

Replace each vertex by a cyclic sequence of blocks. Join consecutive blocks
by k-1 independent edges and use the spare ports for the original edges.
Fewer than k deletions cannot disconnect a block or break two links of its
ring. Contracting the rings transports both parts back simultaneously.
-/

section
variable {V E X D : Type} {k : ℕ}

private theorem stable (ends : E → Sym2 V) (A : Set E) :
    EdgeConn k ends A ↔
    ∀ F : Finset E, F.card < k → ∀ P : V → Prop,
      (∀ e ∈ A, e ∉ F → ∀ x y, ends e = s(x,y) → (P x ↔ P y)) →
      ∀ x y, P x ↔ P y := by
  constructor
  · intro h F hF P hp x y
    have r := h F hF x y
    induction r with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨e,he,hf,eq⟩ := step
      exact ih.trans (hp e he hf _ _ eq)
  · intro h F hF x y
    let r := fun u v => ∃ e ∈ A, e ∉ F ∧ ends e = s(u,v)
    apply (h F hF (ReflTransGen r x) ?_ x y).mp .refl
    intro e he hf u v eq
    exact ⟨fun p => p.tail (show r u v from ⟨e,he,hf,eq⟩),
      fun p => p.tail (show r v u from ⟨e,he,hf,eq.trans Sym2.eq_swap⟩)⟩

private theorem oriented {ends : E → Sym2 V} {A : Set E} {F : Finset E} {P : V → Prop}
    (l r : E → V) (he : ∀ e, ends e = s(l e,r e))
    (h : ∀ e ∈ A, e ∉ F → (P (l e) ↔ P (r e))) :
    ∀ e ∈ A, e ∉ F → ∀ x y, ends e = s(x,y) → (P x ↔ P y) := by
  intro e ha hf x y eq
  rcases Sym2.eq_iff.mp ((he e).symm.trans eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h e ha hf
  · exact (h e ha hf).symm

private theorem survive {I : Type} [Fintype I] (F : Finset D)
    (small : F.card < Fintype.card I) (f g : I → D)
    (sep : ∀ i j, (f i = f j ∨ f i = g j ∨ g i = f j ∨ g i = g j) → i = j) :
    ∃ i, f i ∉ F ∧ g i ∉ F := by
  by_contra! h
  let t (i : I) := if f i ∈ F then f i else g i
  have ht (i) : t i ∈ F := by unfold t; split <;> first | assumption | exact h i (by assumption)
  have hi : Function.Injective t := by
    intro i j he
    apply sep i j
    unfold t at he
    split at he <;> split at he <;> simp [he]
  have u := Fintype.card_le_of_injective (fun i => (⟨t i,ht i⟩ : ↥F))
    (fun _ _ eq => hi (congrArg Subtype.val eq))
  rw [Fintype.card_coe] at u
  omega

private theorem block {d : ℕ} (F : Finset D) (small : F.card < d+2)
    (e : Fin (d+2) × Fin (d+2) → D) (hi : Function.Injective e)
    (P Q : Fin (d+2) → Prop)
    (h : ∀ i j, e (i,j) ∉ F → (P i ↔ Q j)) :
    (∀ i, P i ↔ P 0) ∧ (∀ j, Q j ↔ P 0) := by
  have lt : F.card < Fintype.card (Fin (d+2)) := by simpa
  have a (i) : P i ↔ P 0 := by
    obtain ⟨j,hj,h0⟩ := survive F lt (fun j => e (i,j)) (fun j => e (0,j))
      (by intro s t u; rcases u with u|u|u|u <;> exact congrArg Prod.snd (hi u))
    exact (h i j hj).trans (h 0 j h0).symm
  refine ⟨a,fun j => ?_⟩
  obtain ⟨i,hu,_⟩ := survive F lt (fun i => e (i,j)) (fun i => e (i,j))
    (by intro s t u; rcases u with u|u|u|u <;> exact congrArg Prod.fst (hi u))
  exact (h i j hu).symm.trans (a i)

open scoped Fin.NatCast in
private theorem boundary {n : ℕ} (P : Fin (n+2) → Prop) (x y)
    (hx : P x) (hy : ¬ P y) : ∃ i, P i ∧ ¬ P (i+1) := by
  by_contra! h
  have t (m : ℕ) : P (x + (m : Fin (n+2))) := by
    induction m with
    | zero => simpa
    | succ m ih => rw [Nat.cast_succ,← add_assoc]; exact h _ ih
  apply hy
  have he : ((y-x).val : Fin (n+2)) = y-x := Fin.natCast_eq_mk (y-x).isLt
  simpa only [he,add_sub_cancel] using t (y-x).val

private theorem ringConst {d n : ℕ} (F : Finset D) (small : F.card < d+2)
    (e : Fin (n+2) × Fin (d+1) → D) (hi : Function.Injective e)
    (P : Fin (n+2) → Prop)
    (h : ∀ i j, e (i,j) ∉ F → (P i ↔ P (i+1))) (x y) : P x ↔ P y := by
  suffices ∀ s t, P s → P t from ⟨this x y,this y x⟩
  intro s t hs
  by_contra ht
  obtain ⟨i,u,v⟩ := boundary P s t hs ht
  obtain ⟨j,w,z⟩ := boundary (fun p => ¬ P p) t s ht (not_not.mpr hs)
  have ne : i ≠ j := by rintro rfl; contradiction
  let f : Fin (d+1) ⊕ Fin (d+1) → D := Sum.elim (fun l => e (i,l)) (fun l => e (j,l))
  have hf : Function.Injective f := by
    rintro (a|a) (b|b) he <;> simp only [f,Sum.elim_inl,Sum.elim_inr,hi.eq_iff,
      Prod.mk.injEq,ne,Ne.symm ne] at he <;> simp_all only [true_and,false_and]
  have lt : F.card < Fintype.card (Fin (d+1) ⊕ Fin (d+1)) := by
    rw [Fintype.card_sum,Fintype.card_fin]; omega
  obtain ⟨l,hl,_⟩ := survive F lt f f (by intro a b hab; apply hf; simpa using hab)
  cases l with
  | inl a => exact v ((h i a hl).mp u)
  | inr b => exact z (fun hj => w ((h j b hl).mpr hj))

private theorem contract (ends : E → Sym2 V) (big : D → Sym2 X)
    (π : X → V) (sur : Function.Surjective π) (ext : E → D)
    (proj : ∀ d x y, big d = s(x,y) → π x = π y ∨
      ∃ e, d = ext e ∧ ends e = s(π x,π y))
    (A : Set D) (h : EdgeConn k big A) : EdgeConn k ends (ext ⁻¹' A) := by
  rw [stable] at h ⊢
  intro F hF P hp u v
  obtain ⟨x,rfl⟩ := sur u
  obtain ⟨y,rfl⟩ := sur v
  have hs : (F.image ext).card < k := lt_of_le_of_lt card_image_le hF
  apply h _ hs (fun t => P (π t)) _ x y
  intro d hd hf l r eq
  rcases proj d l r eq with hh|⟨e,rfl,ee⟩
  · rw [hh]
  · exact hp e hd (fun t => hf (mem_image.mpr ⟨e,t,rfl⟩)) _ _ ee

private theorem liftConn [Fintype E] (ends : E → Sym2 V) (big : D → Sym2 X)
    (π : X → V) (ext : E → D) (inj : Function.Injective ext)
    (l r : E → X) (he : ∀ e, ends e = s(π (l e),π (r e)))
    (hb : ∀ e, big (ext e) = s(l e,r e))
    (fib : ∀ F : Finset D, F.card < k → ∀ P : X → Prop,
      (∀ d, d ∉ F → ∀ x y, big d = s(x,y) → (P x ↔ P y)) →
      ∃ Q : V → Prop, ∀ x, P x ↔ Q (π x))
    (h : EdgeConn k ends Set.univ) : EdgeConn k big Set.univ := by
  rw [stable] at h ⊢
  intro F hF P hp x y
  obtain ⟨Q,hq⟩ := fib F hF P (fun d => hp d trivial)
  let G := univ.filter (fun e => ext e ∈ F)
  have hg : G.card < k := by
    apply lt_of_le_of_lt _ hF
    exact card_le_card_of_injOn ext (fun _ t => (mem_filter.mp t).2) inj.injOn
  refine (hq x).trans ((h G hg Q ?_ _ _).trans (hq y).symm)
  refine oriented (fun e => π (l e)) (fun e => π (r e)) he ?_
  intro e _ hn
  have ht : ext e ∉ F := fun hm => hn (mem_filter.mpr ⟨mem_univ _,hm⟩)
  exact (hq _).symm.trans ((hp (ext e) trivial ht _ _ (hb e)).trans (hq _))
end

private theorem makeRing {V E : Type} [Fintype V] [Fintype E] (a b : ℕ)
    (ends : E → Sym2 V) (loop : ∀ e, ¬ (ends e).IsDiag)
    (orig : EdgeConn (a+b+2) ends Set.univ) (solve :
    ∀ (B M : Type) [Fintype B] [Fintype M]
      (L R : M → B × Fin (a+b+2)), Function.Injective L → Function.Injective R →
      (∀ m, (L m).1 ≠ (R m).1) →
      let ends : ((B × Fin (a+b+2) × Fin (a+b+2)) ⊕ M) →
          Sym2 (Bool × (B × Fin (a+b+2))) :=
        Sum.elim (fun t => s((false,t.1,t.2.1),(true,t.1,t.2.2)))
          (fun m => s((false,L m),(true,R m)))
      EdgeConn (a+b+2) ends Set.univ →
        ∃ A : Set _, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ
    ) : ∃ A : Set E, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ := by
  have rep (e) : ∃ x y, ends e = s(x,y) := by
    exact Sym2.inductionOn (ends e) (fun u v => ⟨u,v,rfl⟩)
  choose l r he using rep
  have hl (e) : l e ≠ r e := by
    have := loop e
    rwa [he,Sym2.mk_isDiag_iff] at this
  let n := Fintype.card E
  let d := a+b
  let J := Fin (n+2)
  let B := V × J
  let M := (B × Fin (d+1)) ⊕ E
  let code : E → J := fun e => (Fintype.equivFin E e).castSucc.castSucc
  have ic : Function.Injective code := by
    intro e f eq
    exact (Fintype.equivFin E).injective (Fin.ext (congrArg (fun z : J => z.val) eq))
  let L : M → B × Fin (d+2) := Sum.elim
    (fun p => (p.1,p.2.succ)) (fun e => ((l e,code e),0))
  let R : M → B × Fin (d+2) := Sum.elim
    (fun p => ((p.1.1,p.1.2+1),p.2.succ)) (fun e => ((r e,code e),0))
  have il : Function.Injective L := by
    rintro (⟨⟨x,i⟩,j⟩|e) (⟨⟨y,u⟩,v⟩|f) eq <;>
      simp [L,M,B,J,ic.eq_iff] at eq ⊢ <;> first | exact eq | exact eq.2 | exact Fin.succ_ne_zero _ eq.2.symm
  have ir : Function.Injective R := by
    rintro (⟨⟨x,i⟩,j⟩|e) (⟨⟨y,u⟩,v⟩|f) eq <;>
      simp [R,M,B,J,ic.eq_iff] at eq ⊢ <;> first | exact eq | exact eq.2 | exact Fin.succ_ne_zero _ eq.2.symm
  have apart (m) : (L m).1 ≠ (R m).1 := by
    rcases m with ⟨⟨x,i⟩,j⟩|e
    · have h1 : (1 : Fin (n+2)) ≠ 0 := by exact one_ne_zero
      intro hx
      have hh : i = i+1 := congrArg Prod.snd hx
      exact h1 (add_left_cancel (hh.symm.trans (add_zero i).symm))
    · exact fun eq => hl e (congrArg Prod.fst eq)
  let X := Bool × (B × Fin (d+2))
  let D := (B × Fin (d+2) × Fin (d+2)) ⊕ M
  let big : D → Sym2 X :=
    Sum.elim (fun t => s((false,t.1,t.2.1),(true,t.1,t.2.2)))
      (fun m => s((false,L m),(true,R m)))
  let π := fun x : X => x.2.1.1
  let ext : E → D := fun e => Sum.inr (Sum.inr e)
  have xc : Function.Injective ext := by
    intro e f eq
    exact Sum.inr.inj (Sum.inr.inj eq)
  have sur : Function.Surjective π := fun v => ⟨(false,(v,0),0),rfl⟩
  have proj (t : D) (x y) (eq : big t = s(x,y)) :
      π x = π y ∨ ∃ e, t = ext e ∧ ends e = s(π x,π y) := by
    rcases t with p|p|e
    · change s((false,p.1,p.2.1),(true,p.1,p.2.2)) = s(x,y) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact Or.inl rfl
    · change s((false,L (Sum.inl p)),(true,R (Sum.inl p))) = s(x,y) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact Or.inl rfl
    · change s((false,L (Sum.inr e)),(true,R (Sum.inr e))) = s(x,y) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨e,rfl,he e⟩
      · exact Or.inr ⟨e,rfl,(he e).trans Sym2.eq_swap⟩
  have hc : EdgeConn (a+b+2) big Set.univ := by
    refine liftConn ends big π ext xc (fun e => (false,L (Sum.inr e)))
      (fun e => (true,R (Sum.inr e))) he (fun _ => rfl) ?_ orig
    intro F hF P hp
    let T := fun (v : V) (i : J) => P (false,(v,i),0)
    have whole (v : V) (i : J) :
        (∀ j, P (false,(v,i),j) ↔ T v i) ∧ (∀ j, P (true,(v,i),j) ↔ T v i) := by
      refine block (d := d) F hF (fun z => Sum.inl ((v,i),z)) ?_ _ _ ?_
      · exact fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq)
      · exact fun u w hh => hp (Sum.inl ((v,i),u,w)) hh _ _ rfl
    have chain (v : V) (x y : J) : T v x ↔ T v y := by
      refine ringConst (d := d) (n := n) F hF
        (fun z => Sum.inr (Sum.inl ((v,z.1),z.2))) ?_ (T v) ?_ x y
      · rintro ⟨i,u⟩ ⟨j,w⟩ eq
        have h := Sum.inl.inj (Sum.inr.inj eq)
        exact congrArg (fun p : B × Fin (d+1) => (p.1.2,p.2)) h
      · intro i j hh
        have h : P (false,(v,i),j.succ) ↔ P (true,(v,i+1),j.succ) :=
          hp (Sum.inr (Sum.inl ((v,i),j))) hh _ _ rfl
        exact ((whole v i).1 j.succ).symm.trans (h.trans ((whole v (i+1)).2 j.succ))
    refine ⟨fun v => T v 0,?_⟩
    rintro ⟨u,⟨v,i⟩,j⟩
    cases u
    · exact ((whole v i).1 j).trans (chain v i 0)
    · exact ((whole v i).2 j).trans (chain v i 0)
  obtain ⟨A,hA,hB⟩ := solve B M L R il ir apart hc
  exact ⟨ext ⁻¹' A,contract ends big π sur ext proj A hA,
    contract ends big π sur ext proj Aᶜ hB⟩

/-- The block-and-matching case with a connected first part. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a = 1 → a ≤ b →
    ∀ (B M : Type) [Fintype B] [Fintype M]
      (L R : M → B × Fin (a+b+2)), Function.Injective L → Function.Injective R →
      (∀ m, (L m).1 ≠ (R m).1) →
      let ends : ((B × Fin (a+b+2) × Fin (a+b+2)) ⊕ M) →
          Sym2 (Bool × (B × Fin (a+b+2))) :=
        Sum.elim (fun t => s((false,t.1,t.2.1),(true,t.1,t.2.2)))
          (fun m => s((false,L m),(true,R m)))
      EdgeConn (a+b+2) ends Set.univ →
        ∃ A : Set _, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ

/-- The block-and-matching case with both parts at least two-edge-connected. -/
def H2 : Prop :=
  ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
    ∀ (B M : Type) [Fintype B] [Fintype M]
      (L R : M → B × Fin (a+b+2)), Function.Injective L → Function.Injective R →
      (∀ m, (L m).1 ≠ (R m).1) →
      let ends : ((B × Fin (a+b+2) × Fin (a+b+2)) ⊕ M) →
          Sym2 (Bool × (B × Fin (a+b+2))) :=
        Sum.elim (fun t => s((false,t.1,t.2.1),(true,t.1,t.2.2)))
          (fun m => s((false,L m),(true,R m)))
      EdgeConn (a+b+2) ends Set.univ →
        ∃ A : Set _, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ

theorem ordered (h1 : H1) (h2 : H2) (a b : ℕ) (ab : a ≤ b)
    (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V)
    (hl : ∀ e, ¬ (ends e).IsDiag) (h : EdgeConn (a+b+2) ends Set.univ) :
    ∃ A : Set E, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ := by
  by_cases az : a = 0
  · subst a
    refine ⟨∅,fun _ hf => by omega,?_⟩
    rw [Set.compl_empty]
    exact fun F hf => h F (by omega)
  apply makeRing a b ends hl h
  by_cases ao : a = 1
  · exact h1 a b ao ab
  · exact h2 a b (by omega) ab

theorem main : H1 → H2 → type_of% @OMA.S_opg_partitioning_edge_connectivity.main := by
  intro h1 h2 a b V E _ _ ends hl h
  rcases le_total a b with hab|hab
  · exact ordered h1 h2 a b hab V E ends hl h
  · have hs : EdgeConn (b+a+2) ends Set.univ := by rwa [Nat.add_comm b a]
    obtain ⟨A,hA,hB⟩ := ordered h1 h2 b a hab V E ends hl hs
    exact ⟨Aᶜ,hB,by simpa using hA⟩

end OMA.R_opg_partitioning_edge_connectivity_R2
