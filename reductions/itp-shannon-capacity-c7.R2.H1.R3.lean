import OMAReductions.R_itp_shannon_capacity_c7_R2
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
This reduction gives an integral coloring formulation on the factorial
type classes from the parent. Coordinate relabeling is transitive. A
greedy covering proof loses at most a factor 6d+2 relative to uniform
fractional covering. The exact type size is (7l)!/(l!)^7. The pure
chromatic growth threshold is 7 divided by the seven-cycle Lovasz number.

The largest-type lemma and cyclic shifts in type_lower use the parent
reduction by @Acelogic. The relationship between Shannon capacity and
coloring rates for vertex-transitive graphs is classical, as in
arXiv:2205.04953. The estimates here apply to the specified balanced
finite graphs; proving a strict gap remains open.
-/
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R3
open Finset Equiv SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators

private def move {d : ℕ} (p : Perm (Fin d)) (w : Fin d → Fin 7) : Fin d → Fin 7 :=
  fun i => w (p.symm i)

private theorem move_comp {d : ℕ} (p t : Perm (Fin d)) (w : Fin d → Fin 7) :
    move (p.trans t) w=move t (move p w) := rfl

private theorem move_inj {d : ℕ} (p : Perm (Fin d)) : Function.Injective (move p) := by
  intro a b same
  funext i
  simpa [move] using congrFun same (p i)

private def balanced {d : ℕ} (l : ℕ) (x : Fin d → Fin 7) : Prop :=
  ∀ s, (univ.filter (fun i => x i=s)).card=l

private noncomputable def words (d l : ℕ) : Finset (Fin d → Fin 7) := by
  classical
  exact univ.filter (balanced l)

private theorem mem_words {d l : ℕ} {x : Fin d → Fin 7} : x ∈ words d l ↔ balanced l x := by
  classical
  simp [words]

private theorem fiber_card {d l : ℕ} {w : Fin d → Fin 7} (hw : balanced l w) (s : Fin 7) :
    Fintype.card {i // w i=s}=l := by
  rw [Fintype.card_subtype]
  exact hw s

private theorem transitive {d l : ℕ} {x y : Fin d → Fin 7} (hx : balanced l x) (hy : balanced l y) :
    ∃ t : Perm (Fin d), move t x=y := by
  classical
  let e (s : Fin 7) : {i // x i=s} ≃ {i // y i=s} :=
    Fintype.equivOfCardEq ((fiber_card hx s).trans (fiber_card hy s).symm)
  let t := (Equiv.sigmaFiberEquiv x).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  refine ⟨t,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := t.surjective j
  rw [move,t.symm_apply_apply]
  exact (e (x i) ⟨i,rfl⟩).property.symm

private theorem move_balanced {d l : ℕ} {w : Fin d → Fin 7} (hw : balanced l w) (p : Perm (Fin d)) :
    balanced l (move p w) := by
  intro s
  rw [←Fintype.card_subtype]
  have e : {i // move p w i=s} ≃ {i // w i=s} :=
    p.symm.subtypeEquiv (q:=fun i => w i=s) (fun _ => Iff.rfl)
  exact (Fintype.card_congr e).trans (fiber_card hw s)

private noncomputable def translated {d : ℕ} (C : Finset (Fin d → Fin 7)) (p : Perm (Fin d)) :
    Finset (Fin d → Fin 7) := by classical exact C.image (move p)

private theorem in_translated {d : ℕ} (C : Finset (Fin d → Fin 7)) (p t : Perm (Fin d)) (x : Fin d → Fin 7) :
    move t x ∈ translated C (p.trans t) ↔ x ∈ translated C p := by
  classical
  simp only [translated,mem_image,move_comp,(move_inj t).eq_iff]

private theorem incidence {d l : ℕ} (C : Finset (Fin d → Fin 7)) {x y : Fin d → Fin 7}
    (hx : balanced l x) (hy : balanced l y) :
    (univ.filter (fun p : Perm (Fin d) => x ∈ translated C p)).card =
    (univ.filter (fun p : Perm (Fin d) => y ∈ translated C p)).card := by
  classical
  obtain ⟨t,rfl⟩ := transitive hx hy
  let e : Perm (Perm (Fin d)) :=
    ⟨fun p => p.trans t,fun p => p.trans t.symm,fun p => by ext i; simp,fun p => by ext i; simp⟩
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (q:=fun p => move t x ∈ translated C p)
    (fun p => (in_translated C p t x).symm))

private theorem translate_indep {d : ℕ} {C : Finset (Fin d → Fin 7)} (p : Perm (Fin d))
    (ind : (strongPow (cycleGraph 7) d).IsIndepSet (C : Set _)) :
    (strongPow (cycleGraph 7) d).IsIndepSet (translated C p : Set _) := by
  classical
  intro u hu v hv ne adj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have different : x≠y := fun eq => ne (congrArg (move p) eq)
  exact ind hx hy different ⟨different,fun i => by simpa [move] using adj.2 (p i)⟩

private theorem double_count {α ι : Type*} [Fintype ι] [DecidableEq α] (S : Finset α) (F : ι → Finset α) :
    (∑ i : ι,(S ∩ F i).card) = ∑ x ∈ S,(univ.filter (fun i : ι => x ∈ F i)).card := by
  classical
  simp only [show ∀ i, S ∩ F i = S.filter (fun x => x ∈ F i) by intro i; ext x; simp,
    card_eq_sum_ones,sum_filter]
  rw [sum_comm]

private theorem averaged {α ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α] (T : Finset α) (F : ι → Finset α)
    (c : ℕ) (size : ∀ i, (F i).card=c) (inside : ∀ i,F i ⊆ T)
    (regular : ∀ x ∈ T, ∀ y ∈ T, (univ.filter (fun i : ι => x ∈ F i)).card=(univ.filter (fun i : ι => y ∈ F i)).card)
    (R : Finset α) (hr : R ⊆ T) : ∃ i : ι, R.card*c ≤ T.card*(R ∩ F i).card := by
  classical
  by_cases empty : T=∅
  · have := Finset.subset_empty.mp (empty ▸ hr)
    exact ⟨Classical.arbitrary ι,by simp [this]⟩
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let h := (univ.filter (fun i : ι => x ∈ F i)).card
  have total (S : Finset α) (hs : S ⊆ T) : (∑ i : ι,(S ∩ F i).card)=S.card*h := by
    rw [double_count]
    calc ∑ y ∈ S,(univ.filter (fun i : ι => y ∈ F i)).card =
        ∑ _ ∈ S,h := sum_congr rfl (fun y hy => regular y (hs hy) x hx)
      _ = S.card*h := by simp
  have counts : Fintype.card ι*c=T.card*h := by
    simpa [fun i => inter_eq_right.mpr (inside i),size] using total T (fun _ hi => hi)
  obtain ⟨i,_,best⟩ := univ.exists_max_image (fun i : ι => (R ∩ F i).card) univ_nonempty
  have cap : R.card*h ≤ Fintype.card ι*(R ∩ F i).card := by
    rw [←total R hr]
    simpa using (sum_le_sum fun j hj => best j hj)
  refine ⟨i,?_⟩
  apply (mul_le_mul_iff_right₀ (Fintype.card_pos (α:=ι))).mp
  calc Fintype.card ι*(R.card*c)=R.card*(T.card*h) := by rw [←counts]; ring
    _ = T.card*(R.card*h) := by ring
    _ ≤ T.card*(Fintype.card ι*(R ∩ F i).card) := Nat.mul_le_mul_left _ cap
    _ = Fintype.card ι*(T.card*(R ∩ F i).card) := by ring

private theorem partial_cover {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (T : Finset α) (F : ι → Finset α) (c : ℕ)
    (avg : ∀ R ⊆ T, ∃ i, R.card*c ≤ T.card*(R ∩ F i).card)
    (R : Finset α) (hr : R ⊆ T) (k : ℕ) :
    ∃ (D : Finset ι) (L : Finset α), D.card ≤ k ∧ L ⊆ R ∧
      (∀ x ∈ R, x ∉ L → ∃ i ∈ D,x ∈ F i) ∧
      (T.card+k*c)*L.card ≤ T.card*R.card := by
  induction k with
  | zero => exact ⟨∅,R,by simp,Subset.rfl,fun _ h no => (no h).elim,by simp⟩
  | succ k ih =>
    obtain ⟨D,L,sz,sub,covered,bound⟩ := ih
    obtain ⟨i,avgI⟩ := avg L (sub.trans hr)
    let U := L \ F i
    have uL : U ⊆ L := sdiff_subset
    have count : U.card+(L ∩ F i).card=L.card := card_sdiff_add_card_inter _ _
    refine ⟨insert i D,U,(card_insert_le i D).trans (by omega),uL.trans sub,?_,?_⟩
    · intro x hx notU
      by_cases hL : x ∈ L
      · exact ⟨i,mem_insert_self _ _,by by_contra no; exact notU (mem_sdiff.mpr ⟨hL,no⟩)⟩
      · obtain ⟨j,hj,inF⟩ := covered x hx hL
        exact ⟨j,mem_insert_of_mem hj,inF⟩
    · apply le_trans _ bound
      have lu := card_le_card uL
      have eq := congrArg (fun a => T.card*a) count
      nlinarith only [avgI,eq,Nat.mul_le_mul_right c lu,Nat.mul_le_mul_left (k*c) lu]

private theorem halves {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (T : Finset α) (F : ι → Finset α) {c : ℕ} (cp : 0 < c) (cle : c ≤ T.card)
    (avg : ∀ R ⊆ T, ∃ i, R.card*c ≤ T.card*(R ∩ F i).card) (m : ℕ) :
    ∃ (D : Finset ι) (L : Finset α), D.card ≤ m*(T.card/c+1) ∧ L ⊆ T ∧
      (∀ x ∈ T, x ∉ L → ∃ i ∈ D,x ∈ F i) ∧ 2^m*L.card ≤ T.card := by
  let k := T.card/c+1
  have npos := lt_of_lt_of_le cp cle
  have big : T.card ≤ k*c := by
    have h := Nat.mod_add_div T.card c
    have hm := Nat.mod_lt T.card cp
    dsimp [k]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (T.card/c) c]
    omega
  induction m with
  | zero => exact ⟨∅,T,by simp,Subset.rfl,fun _ h no => (no h).elim,by simp⟩
  | succ m ih =>
    obtain ⟨D,L,sz,sub,covered,bound⟩ := ih
    obtain ⟨E,U,sz',uL,more,ub⟩ := partial_cover T F c avg L sub k
    have hlf : 2*U.card ≤ L.card := by
      apply (mul_le_mul_iff_right₀ npos).mp
      calc T.card*(2*U.card) = (T.card+T.card)*U.card := by ring
        _ ≤ (T.card+k*c)*U.card := Nat.mul_le_mul_right _ (Nat.add_le_add_left big _)
        _ ≤ T.card*L.card := ub
    refine ⟨D ∪ E,U,?_,uL.trans sub,?_,?_⟩
    · calc (D ∪ E).card ≤ D.card+E.card := card_union_le _ _
           _ ≤ m*k+k := Nat.add_le_add sz sz'
           _ = (m+1)*k := by ring
    · intro x hx no
      by_cases hL : x ∈ L
      · obtain ⟨i,hi,hf⟩ := more x hL no
        exact ⟨i,mem_union_right _ hi,hf⟩
      · obtain ⟨i,hi,hf⟩ := covered x hx hL
        exact ⟨i,mem_union_left _ hi,hf⟩
    · simpa only [pow_succ,Nat.mul_assoc] using (Nat.mul_le_mul_left (2^m) hlf).trans bound

private def isCover {d : ℕ} (l : ℕ) (D : Finset (Finset (Fin d → Fin 7))) : Prop :=
  (∀ A ∈ D, A ⊆ words d l ∧ (strongPow (cycleGraph 7) d).IsIndepSet (A : Set _)) ∧
  ∀ x ∈ words d l, ∃ A ∈ D,x ∈ A

/-- An integral coloring obtained by greedily covering with coordinate
translates. The loss relative to the orbit's fractional covering number
is at most 6d+2. A vertex in several classes may take any one color. -/
theorem integral_cover {d l : ℕ} (C : Finset (Fin d → Fin 7)) (cp : 0 < C.card)
    (ind : (strongPow (cycleGraph 7) d).IsIndepSet (C : Set _)) (bal : ∀ w ∈ C, balanced l w) :
    ∃ D : Finset (Finset (Fin d → Fin 7)), isCover l D ∧
      D.card*C.card ≤ (6*d+2)*(words d l).card := by
  classical
  let T := words d l
  let F := translated C
  have inside (i : Perm (Fin d)) : F i ⊆ T := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_words.mpr (move_balanced (bal w hw) i)
  have size (i : Perm (Fin d)) : (F i).card=C.card := card_image_of_injective _ (move_inj i)
  have sub : C ⊆ T := fun w hw => mem_words.mpr (bal w hw)
  have cle := card_le_card sub
  have avg := averaged T F C.card size inside (fun _ hx _ hy => incidence C (mem_words.mp hx) (mem_words.mp hy))
  obtain ⟨D,L,sz,_,covered,bound⟩ := halves T F cp cle avg (3*d+1)
  have small : T.card < 2^(3*d+1) := by
    have hu : T.card ≤ 7^d := by simpa using card_le_univ T
    have h := Nat.pow_le_pow_left (by decide : 7 ≤ 2^3) d
    rw [←pow_mul] at h
    rw [pow_succ]
    have hp : 0 < 2^(3*d) := by positivity
    omega
  have empty : L=∅ := card_eq_zero.mp (by
    by_contra! pos
    have := Nat.mul_le_mul_left (2^(3*d+1)) (show 1 ≤ L.card by omega)
    simp only [mul_one] at this
    omega)
  refine ⟨D.image F,⟨?_,?_⟩,?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact ⟨inside i,translate_indep i ind⟩
  · intro x hx
    obtain ⟨i,hi,mem⟩ := covered x hx (by simp [empty])
    exact ⟨F i,mem_image_of_mem F hi,mem⟩
  · have upper : (T.card/C.card+1)*C.card ≤ 2*T.card := by
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self T.card C.card
      omega
    calc (D.image F).card*C.card ≤ D.card*C.card := Nat.mul_le_mul_right _ card_image_le
      _ ≤ ((3*d+1)*(T.card/C.card+1))*C.card := Nat.mul_le_mul_right _ sz
      _ ≤ (3*d+1)*(2*T.card) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ upper
      _ = (6*d+2)*T.card := by ring

private theorem coloring_bound {d l : ℕ} (D : Finset (Finset (Fin d → Fin 7))) (cover : isCover l D)
    (v : ℝ) (large : ∀ C : Finset (Fin d → Fin 7), (strongPow (cycleGraph 7) d).IsIndepSet (C : Set _) →
      (∀ w ∈ C,balanced l w) → (C.card:ℝ) ≤ v) : ((words d l).card:ℝ) ≤ (D.card:ℝ)*v := by
  classical
  have sub : words d l ⊆ D.biUnion id := by
    intro w hw
    obtain ⟨A,hA,hwA⟩ := cover.2 w hw
    exact mem_biUnion.mpr ⟨A,hA,hwA⟩
  have h : (words d l).card ≤ ∑ A ∈ D,A.card := (card_le_card sub).trans card_biUnion_le
  calc ((words d l).card:ℝ) ≤ ∑ A ∈ D,(A.card:ℝ) := by exact_mod_cast h
    _ ≤ ∑ _ ∈ D,v := sum_le_sum fun A hA => large A (cover.1 A hA).2
      (fun w hw => mem_words.mp ((cover.1 A hA).1 hw))
    _ = (D.card:ℝ)*v := by simp

/-- Finite integral coloring with logarithmic loss in the word count,
given explicitly as a linear factor in the word length. -/
def H1 : Prop := ∀ d l : ℕ, ∀ C : Finset (Fin d → Fin 7), 0 < C.card →
    (strongPow (cycleGraph 7) d).IsIndepSet (C : Set _) → (∀ w ∈ C, balanced l w) →
    ∃ D : Finset (Finset (Fin d → Fin 7)), isCover l D ∧
      D.card*C.card ≤ (6*d+2)*(words d l).card

theorem H1_holds : H1 := fun _ _ C cp h b => integral_cover C cp h b

/-- A uniform exponential lower bound on the number of colors.
Independent color classes may overlap, since each word can select one. -/
private def normalizedLower : Prop := ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle 7 ∧
  ∀ J : ℕ, ∃ j ≥ J, ∀ D : Finset (Finset (Fin (7*j.factorial) → Fin 7)), isCover j.factorial D →
    ((words (7*j.factorial) j.factorial).card:ℝ) ≤ (D.card:ℝ)*b^(7*j.factorial)

private theorem absorb {b a : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ N : ℕ, ∀ k ≥ N,(6*(k:ℝ)+2)*b^k ≤ a^k := by
  have r : 1 < a/b := (one_lt_div hb).mpr hba
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 1 r).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨N,cut⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max 1 N,fun k hk => ?_⟩
  have h := cut k ((le_max_right _ _).trans hk)
  change (k:ℝ)^1/(a/b)^k < 1/8 at h
  rw [pow_one, div_lt_iff₀ (pow_pos (by linarith : 0 < a/b) _)] at h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast ((le_max_left 1 N).trans hk)
  have large : 6*(k:ℝ)+2 ≤ (a/b)^k := by linarith
  rw [div_pow,le_div_iff₀ (pow_pos hb _)] at large
  exact large

private theorem of_normalized : H1 → normalizedLower → OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  rintro construct ⟨b,hb,ht,colors⟩
  let a := (b+lovaszThetaOddCycle 7)/2
  have hba : b < a := by dsimp [a]; linarith
  obtain ⟨N,cut⟩ := absorb hb hba
  refine ⟨a,hb.trans hba,by dsimp [a]; linarith,?_⟩
  intro J
  obtain ⟨j,hj,cl⟩ := colors (max N J)
  let d := 7*j.factorial
  have nd : N ≤ d := by
    have := (le_max_left _ _).trans hj
    have := Nat.self_le_factorial j
    dsimp [d]; omega
  refine ⟨j,(le_max_right _ _).trans hj,?_⟩
  intro C hi bal
  by_cases cp : 0 < C.card
  · obtain ⟨D,cv,cheap⟩ := construct d j.factorial C cp hi bal
    have cap : (D.card:ℝ)*C.card ≤ (6*(d:ℝ)+2)*(words d j.factorial).card := by exact_mod_cast cheap
    have positiveT : 0 < (words d j.factorial).card := lt_of_lt_of_le cp
      (card_le_card (fun w hw => mem_words.mpr (bal w hw)))
    have color := cl D cv
    have cpos : 0 ≤ (C.card:ℝ) := by positivity
    have power : 0 ≤ b^d := (pow_pos hb _).le
    have first := mul_le_mul_of_nonneg_right color cpos
    have second := mul_le_mul_of_nonneg_right cap power
    have combined : ((words d j.factorial).card:ℝ)*C.card ≤
        ((words d j.factorial).card:ℝ)*((6*(d:ℝ)+2)*b^d) := by
      change ((words d j.factorial).card:ℝ)*(C.card:ℝ) ≤ ((D.card:ℝ)*b^d)*(C.card:ℝ) at first
      calc _ ≤ _ := first
           _ = ((D.card:ℝ)*C.card)*b^d := by ring
           _ ≤ _ := second
           _ = _ := by ring
    exact ((mul_le_mul_iff_right₀ (by exact_mod_cast positiveT : (0:ℝ)<(words d j.factorial).card)).mp combined).trans (cut d nd)
  · have z : C.card=0 := by omega
    rw [z,Nat.cast_zero]
    exact (pow_pos (hb.trans hba) _).le

theorem normalized_equivalent : normalizedLower ↔ OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  refine ⟨of_normalized H1_holds,?_⟩
  rintro ⟨b,hb,ht,large⟩
  refine ⟨b,hb,ht,?_⟩
  intro J
  obtain ⟨j,hj,lim⟩ := large J
  exact ⟨j,hj,fun D cv => coloring_bound D cv _ lim⟩

/-- An ordered list of the positions of each of the seven symbols labels
the balanced words. Counting the lists yields their multinomial size. -/
theorem exact_type_size (l : ℕ) : (words (7*l) l).card*l.factorial^7=(7*l).factorial := by
  classical
  let W := {w : Fin (7*l) → Fin 7 // w ∈ words (7*l) l}
  let code (w : W) := ∀ s : Fin 7, {i : Fin (7*l) // w.val i=s} ≃ Fin l
  let assemble (z : Σ w : W,code w) : Fin (7*l) ≃ Fin 7 × Fin l :=
    (Equiv.sigmaFiberEquiv z.1.val).symm.trans ((Equiv.sigmaCongrRight z.2).trans (Equiv.sigmaEquivProd _ _))
  have app (w : W) (f : code w) (i : Fin (7*l)) :
      assemble ⟨w,f⟩ i=(w.val i,f (w.val i) ⟨i,rfl⟩) := rfl
  have inj : Function.Injective assemble := by
    rintro ⟨w,f⟩ ⟨v,g⟩ eq
    have same : w=v := Subtype.ext (funext (fun i => congrArg (fun e => (e i).1) eq))
    subst v
    have samef : f=g := by
      funext s
      apply Equiv.ext
      rintro ⟨i,hi⟩
      subst s
      exact congrArg (fun e => (e i).2) eq
    rw [samef]
  have surj : Function.Surjective assemble := by
    intro e
    let w (i : Fin (7*l)) := (e i).1
    let fib (s : Fin 7) : {i // w i=s} ≃ Fin l :=
      { toFun := fun i => (e i.val).2
        invFun := fun k => ⟨e.symm (s,k),by simp [w]⟩
        left_inv := fun i => Subtype.ext (e.injective (by
          rw [e.apply_symm_apply]; exact Prod.ext i.property.symm rfl))
        right_inv := fun k => by simp }
    have hw : w ∈ words (7*l) l := by
      rw [mem_words]
      intro s
      rw [← Fintype.card_subtype,Fintype.card_congr (fib s),Fintype.card_fin]
    refine ⟨⟨⟨w,hw⟩,fib⟩,?_⟩
    ext i <;> rfl
  have fiber (w : W) : Fintype.card (code w)=l.factorial^7 := by
    unfold code
    rw [Fintype.card_pi]
    have term (s : Fin 7) : Fintype.card ({i // w.val i=s} ≃ Fin l)=l.factorial := by
      have hc := fiber_card (mem_words.mp w.property) s
      let e := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin l).symm)
      rw [Fintype.card_equiv e,hc]
    simp [term]
  have eq := Fintype.card_congr (Equiv.ofBijective assemble ⟨inj,surj⟩)
  rw [Fintype.card_sigma,Fintype.card_equiv finProdFinEquiv.symm,Fintype.card_fin] at eq
  simpa [fiber,W,Fintype.card_coe] using eq

/-- The largest-type bound of the parent reduction and cyclic relabeling
give a polynomial-loss lower bound without an asymptotic factorial formula. -/
theorem type_lower (l : ℕ) : 7^(7*l) ≤ (l+1)^49*(words (7*l) l).card := by
  classical
  obtain ⟨A,_,same,big⟩ := OMA.R_itp_shannon_capacity_c7_R2.largest_type
    (univ : Finset (Fin l → Fin 7))
  have bound : 7^l ≤ (l+1)^7*A.card := by simpa using big
  let F (u : Fin 7 → Fin l → Fin 7) (i : Fin (7*l)) :=
    u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 + (finProdFinEquiv.symm i).1
  have inj : Function.Injective F := by
    intro u v he
    funext j i
    have h := congrFun he (finProdFinEquiv (j,i))
    exact add_right_cancel (show u j i + j=v j i + j by simpa only [F,Equiv.symm_apply_apply] using h)
  let B := (Fintype.piFinset fun _ : Fin 7 => A).image F
  have card : B.card = A.card^7 := by
    rw [show B=(Fintype.piFinset fun _ : Fin 7 => A).image F from rfl,card_image_of_injective _ inj]
    simp
  have sub : B ⊆ words (7*l) l := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [mem_words]
    intro s
    have members := Fintype.mem_piFinset.mp hu
    have sum_count : (univ.filter (fun i => F u i=s)).card =
        ∑ j : Fin 7,(univ.filter (fun i => u j i=s-j)).card := by
      simp only [card_eq_sum_ones,sum_filter]
      rw [←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by simp only [F,Equiv.symm_apply_apply,eq_sub_iff_add_eq]))
    rw [sum_count]
    calc ∑ j : Fin 7,(univ.filter (fun i => u j i=s-j)).card =
           ∑ j : Fin 7,(univ.filter (fun i => u 0 i=s-j)).card :=
             sum_congr rfl (fun j _ => same _ (members j) _ (members 0) _)
      _ = ∑ k : Fin 7,(univ.filter (fun i => u 0 i=k)).card := by
        let e : Fin 7 ≃ Fin 7 := ⟨fun j => s-j,fun j => s-j,fun j => sub_sub_cancel s j,fun j => sub_sub_cancel s j⟩
        exact Equiv.sum_comp e (fun k => (univ.filter (fun i => u 0 i=k)).card)
      _ = l := by
        have h := @card_eq_sum_card_fiberwise _ _ _ (u 0) (univ : Finset (Fin l)) univ (by simp)
        simpa using h.symm
  have lower := card_le_card sub
  rw [card] at lower
  calc 7^(7*l) = (7^l)^7 := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ ((l+1)^7*A.card)^7 := Nat.pow_le_pow_left bound _
    _ = (l+1)^49 * A.card^7 := by rw [mul_pow,←pow_mul]
    _ ≤ (l+1)^49 * (words (7*l) l).card := Nat.mul_le_mul_left _ lower

private theorem theta_pos : 0 < lovaszThetaOddCycle 7 := by
  have h : 0 < Real.cos (Real.pi / 7) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  unfold lovaszThetaOddCycle
  norm_num
  positivity

private theorem absorb_degree {b a : ℝ} (hb : 0 < b) (hba : b < a) (k : ℕ) :
    ∃ N : ℕ, ∀ d ≥ N, ((d:ℝ)+1)^k*b^d ≤ a^d := by
  have r : 1 < a/b := (one_lt_div hb).mpr hba
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt k r).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(2:ℝ)^k))
  obtain ⟨N,cut⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max 1 N,fun d hd => ?_⟩
  have h := cut d ((le_max_right _ _).trans hd)
  change (d:ℝ)^k/(a/b)^d < 1/(2:ℝ)^k at h
  have cross := (div_lt_div_iff₀ (pow_pos (by linarith : 0 < a/b) _) (by positivity)).mp h
  have big : (1:ℝ) ≤ d := by exact_mod_cast ((le_max_left 1 N).trans hd)
  have powbound : ((d:ℝ)+1)^k ≤ (a/b)^d := by
    calc _ ≤ ((d:ℝ)*2)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ = (d:ℝ)^k*2^k := mul_pow ..
         _ ≤ _ := by linarith only [cross]
  rwa [div_pow,le_div_iff₀ (pow_pos hb _)] at powbound

/-- At arbitrarily large factorial frequencies every proper coloring uses
at least q^d colors, with a single base q strictly above 7/theta(C7). -/
private def chromaticCovers : Prop := ∃ q : ℝ, 7/lovaszThetaOddCycle 7 < q ∧
  ∀ J : ℕ, ∃ j ≥ J, ∀ D : Finset (Finset (Fin (7*j.factorial) → Fin 7)), isCover j.factorial D →
    q^(7*j.factorial) ≤ (D.card:ℝ)

private theorem shifted_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (k : ℕ) :
    (x+1)^k ≤ (y+1)^k :=
  pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [h]) k

private theorem normalized_iff_chromatic : normalizedLower ↔ chromaticCovers := by
  constructor
  · rintro ⟨b,hb,ht,colors⟩
    let a := (b+lovaszThetaOddCycle 7)/2
    have hba : b < a := by dsimp [a]; linarith
    have hp := hb.trans hba
    have athet : a < lovaszThetaOddCycle 7 := by dsimp [a]; linarith
    obtain ⟨N,cut⟩ := absorb_degree hb hba 49
    refine ⟨7/a,(div_lt_div_iff₀ theta_pos hp).mpr (by linarith),?_⟩
    intro J
    obtain ⟨j,hj,cl⟩ := colors (max N J)
    refine ⟨j,(le_max_right _ _).trans hj,?_⟩
    intro D cv
    let l := j.factorial
    let d := 7*l
    have ld : l ≤ d := by dsimp [d]; omega
    have nd : N ≤ d := ((le_max_left _ _).trans hj).trans ((Nat.self_le_factorial j).trans ld)
    have count : (7:ℝ)^d ≤ ((l:ℝ)+1)^49*(words d l).card := by exact_mod_cast type_lower l
    have nc := cl D cv
    have ld' : (l:ℝ) ≤ (d:ℝ) := by exact_mod_cast ld
    have absorption : ((l:ℝ)+1)^49*b^d ≤ a^d := by
      apply le_trans _ (cut d nd)
      apply mul_le_mul_of_nonneg_right _ (pow_pos hb _).le
      exact shifted_mono (Nat.cast_nonneg l) ld' 49
    rw [div_pow,div_le_iff₀ (pow_pos hp _)]
    calc (7:ℝ)^d ≤ ((l:ℝ)+1)^49*(words d l).card := count
      _ ≤ ((l:ℝ)+1)^49*((D.card:ℝ)*b^d) := mul_le_mul_of_nonneg_left nc (by positivity)
      _ = (D.card:ℝ)*(((l:ℝ)+1)^49*b^d) := by ring
      _ ≤ (D.card:ℝ)*a^d := mul_le_mul_of_nonneg_left absorption (by positivity)
  · rintro ⟨q,hq,colors⟩
    have qp : 0 < q := (div_pos (by norm_num) theta_pos).trans hq
    have gt := (div_lt_iff₀ theta_pos).mp hq
    refine ⟨7/q,div_pos (by norm_num) qp,(div_lt_iff₀ qp).mpr (by linarith),?_⟩
    intro J
    obtain ⟨j,hj,colors⟩ := colors J
    refine ⟨j,hj,?_⟩
    intro D cv
    let d := 7*j.factorial
    have cardinal : (words d j.factorial).card ≤ 7^d := by simpa using card_le_univ (words d j.factorial)
    have col := colors D cv
    calc ((words d j.factorial).card:ℝ) ≤ (7:ℝ)^d := by exact_mod_cast cardinal
      _ = q^d*(7/q)^d := by rw [←mul_pow]; field_simp
      _ ≤ (D.card:ℝ)*(7/q)^d := mul_le_mul_of_nonneg_right col (by positivity)

private theorem from_covers : H1 → chromaticCovers → OMA.R_itp_shannon_capacity_c7_R2.H1 :=
  fun cover color => of_normalized cover (normalized_iff_chromatic.mpr color)

theorem cover_equivalent : chromaticCovers ↔ OMA.R_itp_shannon_capacity_c7_R2.H1 :=
  normalized_iff_chromatic.symm.trans normalized_equivalent

private noncomputable def typeGraph (d l : ℕ) :=
  (strongPow (cycleGraph 7) d).induce (words d l : Set (Fin d → Fin 7))

/-- Independent set covers and Mathlib proper colorings give the same
minimum number of colors, including the empty vertex set. -/
theorem colorable_iff_cover (d l k : ℕ) : (typeGraph d l).Colorable k ↔
    ∃ D : Finset (Finset (Fin d → Fin 7)), isCover l D ∧ D.card ≤ k := by
  classical
  constructor
  · rintro ⟨χ⟩
    let A (i : Fin k) := (words d l).filter fun w => ∃ hw : w ∈ words d l, χ ⟨w,hw⟩=i
    refine ⟨univ.image A,⟨?_,?_⟩,by simpa using (card_image_le (s:=univ) (f:=A))⟩
    · intro B hB
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      refine ⟨filter_subset _ _,?_⟩
      intro u hu v hv _ adj
      obtain ⟨_,hou,cu⟩ := mem_filter.mp hu
      obtain ⟨_,hov,cv⟩ := mem_filter.mp hv
      exact χ.valid (show (typeGraph d l).Adj ⟨u,hou⟩ ⟨v,hov⟩ from adj) (cu.trans cv.symm)
    · intro w hw
      refine ⟨A (χ ⟨w,hw⟩),mem_image_of_mem _ (mem_univ _),?_⟩
      exact mem_filter.mpr ⟨hw,hw,rfl⟩
  · rintro ⟨D,cover,sz⟩
    let select (w : (words d l : Set (Fin d → Fin 7))) := Classical.choose (cover.2 w.val w.property)
    have sel (w : (words d l : Set (Fin d → Fin 7))) : select w ∈ D ∧ w.val ∈ select w :=
      Classical.choose_spec (cover.2 w.val w.property)
    let e : D ≃ Fin D.card := Fintype.equivFinOfCardEq (Fintype.card_coe D)
    let f (w : (words d l : Set (Fin d → Fin 7))) : Fin k :=
      Fin.castLE sz (e ⟨select w,(sel w).1⟩)
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v adj eq
    have ec : e ⟨select u,(sel u).1⟩ = e ⟨select v,(sel v).1⟩ := Fin.ext (congrArg (fun z : Fin k => z.val) eq)
    have same : select u=select v := congrArg Subtype.val (e.injective ec)
    have diff : u.val≠v.val := fun he => adj.ne (Subtype.ext he)
    exact (cover.1 _ (sel v).1).2 (same ▸ (sel u).2) (sel v).2 diff adj

/-- A formulation directly in terms of proper colorings of the induced graph. -/
def H2 : Prop := ∃ q : ℝ, 7/lovaszThetaOddCycle 7 < q ∧ ∀ J : ℕ, ∃ j ≥ J,
      ∀ k : ℕ, (typeGraph (7*j.factorial) j.factorial).Colorable k → q^(7*j.factorial) ≤ (k:ℝ)

theorem colors_iff_covers : H2 ↔ chromaticCovers := by
  constructor
  · rintro ⟨q,hq,colors⟩
    refine ⟨q,hq,?_⟩
    intro J
    obtain ⟨j,hj,lim⟩ := colors J
    exact ⟨j,hj,fun D cv => lim D.card ((colorable_iff_cover ..).mpr ⟨D,cv,le_rfl⟩)⟩
  · rintro ⟨q,hq,colors⟩
    refine ⟨q,hq,?_⟩
    intro J
    obtain ⟨j,hj,lim⟩ := colors J
    refine ⟨j,hj,?_⟩
    intro k hk
    obtain ⟨D,cv,sz⟩ := (colorable_iff_cover ..).mp hk
    exact (lim D cv).trans (by exact_mod_cast sz)

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2.H1 :=
  fun construct color => from_covers construct (colors_iff_covers.mp color)

theorem equivalent : H2 ↔ OMA.R_itp_shannon_capacity_c7_R2.H1 :=
  colors_iff_covers.trans cover_equivalent

end OMA.R_itp_shannon_capacity_c7_R2_H1_R3
