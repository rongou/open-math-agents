import OMAStatements.S_mo_405269
namespace OMA.S_mo_405269.Proof
private abbrev RH {M : Type u} := @RelHolds M
private abbrev IP {M : Type u} := @IsPair M
private abbrev IS {M : Type u} := @IsSubset M
private abbrev IPO {M : Type u} := @IsPartialOrder M
private abbrev ICL {M : Type u} := @IsCompleteLattice M
private abbrev fs {n : ℕ} := @Fin.succ n
private abbrev f2 {n : ℕ} (i : Fin n) : Fin (n + 2) := i.succ.succ
private abbrev f3 {n : ℕ} (i : Fin n) : Fin (n + 3) := i.succ.succ.succ
private abbrev f4 {n : ℕ} (i : Fin n) : Fin (n + 4) := i.succ.succ.succ.succ
private abbrev f5 {n : ℕ} (i : Fin n) : Fin (n + 5) := i.succ.succ.succ.succ.succ
private abbrev f6 {n : ℕ} (i : Fin n) : Fin (n + 6) := i.succ.succ.succ.succ.succ.succ
private abbrev o1 {a b : Prop} := @Or.inl a b
private abbrev o2 {a b : Prop} := @Or.inr a b
private lemma cz {n : ℕ} {α : Fin (n + 1) → Sort _} (x : α 0) (f : ∀ i : Fin n, α i.succ) : Fin.cons x f 0 = x := rfl
private lemma cs {n : ℕ} {α : Fin (n + 1) → Sort _} (x : α 0) (f : ∀ i : Fin n, α i.succ) (i : Fin n) : Fin.cons x f i.succ = f i := rfl
open OMA.S_mo_405269
universe u
inductive SE (W : Type u) where
 | bot : SE W
 | pure : Fin 3->W->SE W
 | box : W->(Fin 3->Bool)->SE W
 deriving DecidableEq
def sLe {W : Type u} (leW : W->W->Prop) : SE W->SE W->Prop
 | .bot,_=>True
 | _,.bot=>False
 | .pure c_1 w_1,.pure c_2 w_2=>c_1 = c_2/\leW w_2 w_1
 | .pure c w_1,.box w_2 s=>(leW w_2 w_1/\w_2 ≠ w_1)\/(w_2 = w_1/\s c = true)
 | .box _ _,.pure _ _=>False
 | .box w_1 s_1,.box w_2 s_2 =>
  (leW w_2 w_1/\w_2 ≠ w_1)\/(w_2 = w_1/\∀ c : Fin 3,s_1 c = true->s_2 c = true)
def sLv {W : Type u} : SE W->Option W
 | .bot=>none
 | .pure _ w=>some w
 | .box w _=>some w
section SpiralLattice
variable {W : Type u} {leW : W->W->Prop}
lemma spiralLe_refl (hrefl : ∀ w,leW w w) (x : SE W) : sLe leW x x := by
 cases x with
 | bot=>trivial
 | pure c w=>exact ⟨rfl,hrefl w⟩
 | box w s=>exact o2 ⟨rfl,fun _ h=>h⟩
lemma spiralLe_antisymm (hanti : ∀ a b,leW a b->leW b a->a = b)
 {x y : SE W} (hxy : sLe leW x y) (hyx : sLe leW y x) : x = y := by
 cases x with
 | bot =>
  cases y with
  | bot=>rfl
  | pure _ _=>simp [sLe] at hyx
  | box _ _=>simp [sLe] at hyx
 | pure c_1 w_1 =>
  cases y with
  | bot=>simp [sLe] at hxy
  | pure c_2 w_2 =>
   rcases hxy with ⟨rfl,h1⟩; rcases hyx with ⟨_,h2⟩; rw [hanti _ _ h2 h1]
  | box _ _=>simp [sLe] at hyx
 | box w_1 s_1 =>
  cases y with
  | bot=>simp [sLe] at hxy
  | pure _ _=>simp [sLe] at hxy
  | box w_2 s_2 =>
   rcases hxy with ⟨h1,hne1⟩ | ⟨rfl,hs1⟩
   · rcases hyx with ⟨h2,_⟩ | ⟨rfl,_⟩
     · exact absurd (hanti _ _ h1 h2) hne1
     · exact absurd rfl hne1
   · rcases hyx with ⟨_,hne2⟩ | ⟨_,hs2⟩
     · exact absurd rfl hne2
     · congr 1; funext c
       cases h1 : s_1 c <;> cases h2 : s_2 c
       · rfl
       · exact (Bool.false_ne_true (h1 ▸ hs2 c h2)).elim
       · exact (Bool.false_ne_true (h2 ▸ hs1 c h1)).elim
       · rfl
lemma spiralLe_trans (hanti : ∀ a b,leW a b->leW b a->a = b)
 (htrans : ∀ a b c,leW a b->leW b c->leW a c)
 {x y z : SE W} (hxy : sLe leW x y) (hyz : sLe leW y z) :
 sLe leW x z := by
 cases x with
 | bot=>trivial
 | pure c_1 w_1 =>
  cases y with
  | bot=>simp [sLe] at hxy
  | pure c_2 w_2 =>
   rcases hxy with ⟨rfl,h1⟩
   cases z with
   | bot=>simp [sLe] at hyz
   | pure c3 w_3 =>
    rcases hyz with ⟨rfl,h2⟩; exact ⟨rfl,htrans _ _ _ h2 h1⟩
   | box w_3 s3 =>
    rcases hyz with ⟨h2,hne2⟩ | ⟨rfl,hs⟩
    · left; refine ⟨htrans _ _ _ h2 h1,fun heq=>hne2 (hanti _ _ h2 (heq ▸ h1))⟩
    · by_cases heq : w_3 = w_1
      · right; exact ⟨heq,hs⟩
      · left; exact ⟨h1,heq⟩
  | box w_2 s_2 =>
   cases z with
   | bot=>simp [sLe] at hyz
   | pure _ _=>simp [sLe] at hyz
   | box w_3 s3 =>
    rcases hxy with ⟨h1,hne1⟩ | ⟨rfl,hs1⟩
    · rcases hyz with ⟨h2,_⟩ | ⟨rfl,_⟩
      · left; refine ⟨htrans _ _ _ h2 h1,fun heq=>hne1 (hanti _ _ h1 (heq ▸ h2))⟩
      · left; exact ⟨h1,hne1⟩
    · rcases hyz with ⟨h2,hne2⟩ | ⟨rfl,hs2⟩
      · left; exact ⟨h2,hne2⟩
      · right; exact ⟨rfl,hs2 _ hs1⟩
 | box w_1 s_1 =>
  cases y with
  | bot=>simp [sLe] at hxy
  | pure _ _=>simp [sLe] at hxy
  | box w_2 s_2 =>
   cases z with
   | bot=>simp [sLe] at hyz
   | pure _ _=>simp [sLe] at hyz
   | box w_3 s3 =>
    rcases hxy with ⟨h1,hne1⟩ | ⟨rfl,hs1⟩
    · rcases hyz with ⟨h2,_⟩ | ⟨rfl,_⟩
      · left; refine ⟨htrans _ _ _ h2 h1,fun heq=>hne1 (hanti _ _ h1 (heq ▸ h2))⟩
      · left; exact ⟨h1,hne1⟩
    · rcases hyz with ⟨h2,hne2⟩ | ⟨rfl,hs2⟩
      · left; exact ⟨h2,hne2⟩
      · right; exact ⟨rfl,fun c hc=>hs2 c (hs1 c hc)⟩
lemma spiral_exists_lub
 (hrefl : ∀ w,leW w w)
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (htrans : ∀ a b c,leW a b->leW b c->leW a c)
 (htotal : ∀ a b,leW a b\/leW b a)
 (A : Set (SE W))
 (hmin : (∀ x ∈ A,x = .bot) ∨ ∃ w_0 : W,(∃ x ∈ A,sLv x = some w_0) ∧ ∀ x ∈ A,∀ w : W,sLv x = some w->leW w_0 w) :
 ∃ u : SE W,
  (∀ x ∈ A,sLe leW x u) ∧
  (∀ v : SE W,(∀ x ∈ A,sLe leW x v)->sLe leW u v) := by
 classical
 rcases hmin with hbot | ⟨w_0,⟨x_0,hx_0A,hlev0⟩,hleast⟩
 · refine ⟨.bot,fun x hx=>by rw [hbot x hx]; trivial,fun v _=>trivial⟩
 ·
  by_cases hpure : ∃ c : Fin 3,∀ x ∈ A,x = .bot\/∃ w : W,x = .pure c w
  · rcases hpure with ⟨c,hc⟩; refine ⟨.pure c w_0,?_,?_⟩
    · intro x hx; rcases hc x hx with rfl | ⟨w,rfl⟩
      · trivial
      · exact ⟨rfl,hleast (.pure c w) hx w rfl⟩
    · intro v hv; rcases hc x_0 hx_0A with rfl | ⟨w,rfl⟩
      · simp [sLv] at hlev0
      · simp [sLv] at hlev0; rw [← hlev0]; exact hv (.pure c w) hx_0A
  ·
   let s0 : Fin 3->Bool := fun c =>
    decide (SE.pure c w_0 ∈ A\/∃ s : Fin 3->Bool,SE.box w_0 s ∈ A/\s c = true)
   refine ⟨.box w_0 s0,?_,?_⟩
   · intro x hx
     cases x with
     | bot=>trivial
     | pure c w =>
      have hle : leW w_0 w := hleast (.pure c w) hx w rfl
      by_cases heq : w_0 = w
      · subst heq; right; refine ⟨rfl,?_⟩; simp only [s0,decide_eq_true_eq]; exact o1 hx
      · left; exact ⟨hle,heq⟩
     | box w s =>
      have hle : leW w_0 w := hleast (.box w s) hx w rfl
      by_cases heq : w_0 = w
      · subst heq; right; refine ⟨rfl,fun c hc=>?_⟩; simp only [s0,decide_eq_true_eq]; exact o2 ⟨s,hx,hc⟩
      · left; exact ⟨hle,heq⟩
   · intro v hv
     cases v with
     | bot =>
      have h0 := hv x_0 hx_0A
      cases x_0 <;> simp [sLe,sLv] at h0 hlev0
     | pure c w =>
      exfalso; apply hpure; refine ⟨c,fun x hx=>?_⟩; have hxv := hv x hx
      cases x with
      | bot=>exact o1 rfl
      | pure c' w' =>
       simp only [sLe] at hxv; exact o2 ⟨w',by rw [hxv.1]⟩
      | box _ _=>simp [sLe] at hxv
     | box w s =>
      have hw : leW w w_0 := by
       have h0 := hv x_0 hx_0A
       cases x_0 with
       | bot=>simp [sLv] at hlev0
       | pure c' w' =>
        simp [sLv] at hlev0; rw [← hlev0]; rcases h0 with ⟨h1,_⟩ | ⟨rfl,_⟩
        · exact h1
        · exact hrefl _
       | box w' s' =>
        simp [sLv] at hlev0; rw [← hlev0]; rcases h0 with ⟨h1,_⟩ | ⟨rfl,_⟩
        · exact h1
        · exact hrefl _
      by_cases heq : w = w_0
      · subst heq; right; refine ⟨rfl,fun c hc=>?_⟩; simp only [s0,decide_eq_true_eq] at hc; rcases hc with hmem | ⟨s',hmem,hsc⟩
        · have h1 := hv (.pure c w) hmem; rcases h1 with ⟨_,hne⟩ | ⟨_,hres⟩
          · exact (hne rfl).elim
          · exact hres
        · have h1 := hv (.box w s') hmem; rcases h1 with ⟨_,hne⟩ | ⟨_,hres⟩
          · exact (hne rfl).elim
          · exact hres c hsc
      · left; exact ⟨hw,heq⟩
lemma spiral_join_pure_ne
 (hrefl : ∀ w,leW w w)
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (c_1 c_2 : Fin 3) (hne : c_1 ≠ c_2) (w : W) :
 let s : Fin 3->Bool := fun c=>decide (c = c_1\/c = c_2)
 sLe leW (.pure c_1 w) (.box w s) ∧
 sLe leW (.pure c_2 w) (.box w s) ∧
 ∀ v : SE W,sLe leW (.pure c_1 w) v->sLe leW (.pure c_2 w) v →
  sLe leW (.box w s) v := by
 intro s; refine ⟨o2 ⟨rfl,by simp [s]⟩,o2 ⟨rfl,by simp [s]⟩,?_⟩; intro v h1 h2
 cases v with
 | bot=>simp [sLe] at h1
 | pure c w' =>
  simp only [sLe] at h1 h2; exact (hne (h1.1.trans h2.1.symm)).elim
 | box w' s' =>
  rcases h1 with ⟨hle1,hne1⟩ | ⟨rfl,hs1⟩
  · left; exact ⟨hle1,hne1⟩
  · rcases h2 with ⟨_,hne2⟩ | ⟨_,hs2⟩
    · exact (hne2 rfl).elim
    · right; refine ⟨rfl,fun c hc=>?_⟩; simp only [s,decide_eq_true_eq] at hc; rcases hc with rfl | rfl
      · exact hs1
      · exact hs2
lemma spiral_meet_pure_box_succ
 (hrefl : ∀ w,leW w w)
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (htrans : ∀ a b c,leW a b->leW b c->leW a c)
 (htotal : ∀ a b,leW a b\/leW b a)
 (c : Fin 3) (w w' : W) (hww' : leW w w') (hne : w ≠ w')
 (himm : ∀ u : W,leW w u->u ≠ w->leW w' u)
 (s : Fin 3->Bool) (hsc : s c = false) :
 sLe leW (.pure c w') (.pure c w) ∧
 sLe leW (.pure c w') (.box w s) ∧
 ∀ v : SE W,sLe leW v (.pure c w)->sLe leW v (.box w s) →
  sLe leW v (.pure c w') := by
 refine ⟨⟨rfl,hww'⟩,o1 ⟨hww',hne⟩,?_⟩; intro v h1 h2
 cases v with
 | bot=>trivial
 | box _ _=>simp [sLe] at h1
 | pure c' u =>
  simp only [sLe] at h1 h2; rcases h1 with ⟨rfl,hwu⟩; rcases h2 with ⟨_,hne2⟩ | ⟨rfl,htrue⟩
  · exact ⟨rfl,himm u hwu hne2.symm⟩
  · rw [hsc] at htrue; exact (Bool.false_ne_true htrue).elim
lemma spiral_meet_pure_box_max
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (c : Fin 3) (w : W) (hmax : ∀ u : W,leW u w)
 (s : Fin 3->Bool) (hsc : s c = false) :
 sLe leW .bot (.pure c w) ∧
 sLe leW .bot (.box w s) ∧
 ∀ v : SE W,sLe leW v (.pure c w)->sLe leW v (.box w s) →
  sLe leW v .bot := by
 refine ⟨trivial,trivial,?_⟩; intro v h1 h2
 cases v with
 | bot=>trivial
 | box _ _=>simp [sLe] at h1
 | pure c' u =>
  simp only [sLe] at h1 h2; rcases h1 with ⟨rfl,hwu⟩; have heq : u = w := hanti u w (hmax u) hwu; subst heq; rcases h2 with ⟨_,hne⟩ | ⟨_,htrue⟩
  · exact (hne rfl).elim
  · rw [hsc] at htrue; exact (Bool.false_ne_true htrue).elim
lemma spiral_meet_pure_min_box_succ
 (hrefl : ∀ w,leW w w)
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (htrans : ∀ a b c,leW a b->leW b c->leW a c)
 (c : Fin 3) (w_0 w w' : W) (hmin : ∀ u : W,leW w_0 u)
 (hww' : leW w w') (hne : w ≠ w')
 (himm : ∀ u : W,leW w u->u ≠ w->leW w' u)
 (s : Fin 3->Bool) (hsc : s c = false) :
 sLe leW (.pure c w') (.pure c w_0) ∧
 sLe leW (.pure c w') (.box w s) ∧
 ∀ v : SE W,sLe leW v (.pure c w_0)->sLe leW v (.box w s) →
  sLe leW v (.pure c w') := by
 refine ⟨⟨rfl,hmin w'⟩,o1 ⟨hww',hne⟩,?_⟩; intro v h1 h2
 cases v with
 | bot=>trivial
 | box _ _=>simp [sLe] at h1
 | pure c' u =>
  simp only [sLe] at h1 h2; rcases h1 with ⟨rfl,_⟩; rcases h2 with ⟨hwu,hne2⟩ | ⟨rfl,htrue⟩
  · exact ⟨rfl,himm u hwu hne2.symm⟩
  · rw [hsc] at htrue; exact (Bool.false_ne_true htrue).elim
lemma spiral_meet_pure_min_box_max
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (c : Fin 3) (w_0 w : W) (hmax : ∀ u : W,leW u w)
 (s : Fin 3->Bool) (hsc : s c = false) :
 sLe leW .bot (.pure c w_0) ∧
 sLe leW .bot (.box w s) ∧
 ∀ v : SE W,sLe leW v (.pure c w_0)->sLe leW v (.box w s) →
  sLe leW v .bot := by
 refine ⟨trivial,trivial,?_⟩; intro v h1 h2
 cases v with
 | bot=>trivial
 | box _ _=>simp [sLe] at h1
 | pure c' u =>
  simp only [sLe] at h1 h2; rcases h1 with ⟨rfl,_⟩; rcases h2 with ⟨hwu,hne⟩ | ⟨rfl,htrue⟩
  · exact (hne (hanti w u hwu (hmax u))).elim
  · rw [hsc] at htrue; exact (Bool.false_ne_true htrue).elim
lemma spiral_meet_pure_ne (c_1 c_2 : Fin 3) (hne : c_1 ≠ c_2) (w_1 w_2 : W) :
 sLe leW .bot (.pure c_1 w_1) ∧
 sLe leW .bot (.pure c_2 w_2) ∧
 ∀ v : SE W,sLe leW v (.pure c_1 w_1)->sLe leW v (.pure c_2 w_2) →
  sLe leW v .bot := by
 refine ⟨trivial,trivial,?_⟩; intro v h1 h2
 cases v with
 | bot=>trivial
 | box _ _=>simp [sLe] at h1
 | pure c u =>
  simp only [sLe] at h1 h2; exact (hne (h1.1.symm.trans h2.1)).elim
lemma spiral_glb_pure_limit
 (hrefl : ∀ w,leW w w)
 (hanti : ∀ a b,leW a b->leW b a->a = b)
 (htotal : ∀ a b,leW a b\/leW b a)
 (c : Fin 3) (w : W)
 (hnonempty : ∃ v : W,leW v w/\v ≠ w)
 (hlim : ∀ v : W,leW v w->v ≠ w->∃ u : W,leW v u/\v ≠ u/\leW u w/\u ≠ w) :
 (∀ v : W,leW v w->v ≠ w->sLe leW (.pure c w) (.pure c v)) ∧
 (∀ x : SE W,(∀ v : W,leW v w->v ≠ w->sLe leW x (.pure c v)) →
  sLe leW x (.pure c w)) := by
 refine ⟨fun v hvw _=>⟨rfl,hvw⟩,fun x hx=>?_⟩
 cases x with
 | bot=>trivial
 | box _ _ =>
  rcases hnonempty with ⟨v,hvw,hne⟩; have := hx v hvw hne; simp [sLe] at this
 | pure c' u =>
  rcases hnonempty with ⟨v0,hv_0,hne_0⟩; have hc : c' = c := (hx v0 hv_0 hne_0).1; subst hc; refine ⟨rfl,?_⟩; rcases htotal w u with hwu | huw
  · exact hwu
  · by_cases heq : u = w
    · rw [heq]; exact hrefl w
    · rcases hlim u huw heq with ⟨u',huu',hne1,hu'w,hne2⟩; have hle := (hx u' hu'w hne2).2; exact (hne1 (hanti u u' huu' hle)).elim
end SpiralLattice
def renF {m n : ℕ} (f : Fin m->Fin n) : SetFormula m->SetFormula n
 | .eq i j=>.eq (f i) (f j)
 | .mem i j=>.mem (f i) (f j)
 | .bot=>.bot
 | .top=>.top
 | .and φ ψ=>.and (renF f φ) (renF f ψ)
 | .or φ ψ=>.or (renF f φ) (renF f ψ)
 | .imp φ ψ=>.imp (renF f φ) (renF f ψ)
 | .all φ=>.all (renF (Fin.cons 0 (fun i=>(f i).succ)) φ)
 | .ex φ=>.ex (renF (Fin.cons 0 (fun i=>(f i).succ)) φ)
lemma r_renF {M : Type u} (E : M->M->Prop)
 {m n : ℕ} (f : Fin m->Fin n) (φ : SetFormula m) (ρ : Fin n->M) :
 (renF f φ).Realize E ρ↔φ.Realize E (ρ ∘ f) := by
 induction φ generalizing n with
 | eq i j=>rfl
 | mem i j=>rfl
 | bot=>rfl
 | top=>rfl
 | and φ ψ ihφ ihψ=>exact and_congr (ihφ f ρ) (ihψ f ρ)
 | or φ ψ ihφ ihψ=>exact or_congr (ihφ f ρ) (ihψ f ρ)
 | imp φ ψ ihφ ihψ=>exact imp_congr (ihφ f ρ) (ihψ f ρ)
 | all φ ih =>
  refine forall_congr' fun x=>?_; rw [ih]
  have hcomp : (Fin.cons x ρ ∘ Fin.cons 0 (fun i=>(f i).succ)) = Fin.cons x (ρ ∘ f) := by
   funext i; refine Fin.cases rfl (fun j=>rfl) i
  rw [hcomp]
 | ex φ ih =>
  refine exists_congr fun x=>?_; rw [ih]
  have hcomp : (Fin.cons x ρ ∘ Fin.cons 0 (fun i=>(f i).succ)) = Fin.cons x (ρ ∘ f) := by
   funext i; refine Fin.cases rfl (fun j=>rfl) i
  rw [hcomp]
lemma hasStratification_renameFormula {m n : ℕ} (f : Fin m->Fin n)
 (φ : SetFormula m) (τ : Fin n->ℤ) :
 (renF f φ).HasStratification τ↔φ.HasStratification (τ ∘ f) := by
 induction φ generalizing n with
 | eq i j=>rfl
 | mem i j=>rfl
 | bot=>rfl
 | top=>rfl
 | and φ ψ ihφ ihψ=>exact and_congr (ihφ f τ) (ihψ f τ)
 | or φ ψ ihφ ihψ=>exact and_congr (ihφ f τ) (ihψ f τ)
 | imp φ ψ ihφ ihψ=>exact and_congr (ihφ f τ) (ihψ f τ)
 | all φ ih =>
  refine exists_congr fun t=>?_; rw [ih]
  have hcomp : (Fin.cons t τ ∘ Fin.cons 0 (fun i=>(f i).succ)) = Fin.cons t (τ ∘ f) := by
   funext i; refine Fin.cases rfl (fun j=>rfl) i
  rw [hcomp]
 | ex φ ih =>
  refine exists_congr fun t=>?_; rw [ih]
  have hcomp : (Fin.cons t τ ∘ Fin.cons 0 (fun i=>(f i).succ)) = Fin.cons t (τ ∘ f) := by
   funext i; refine Fin.cases rfl (fun j=>rfl) i
  rw [hcomp]
lemma isGPF_renameFormula {m n : ℕ} (f : Fin m->Fin n) {φ : SetFormula m}
 (h : φ.IsGPF) : (renF f φ).IsGPF := by
 induction h generalizing n with
 | eq i j=>exact .eq _ _
 | mem i j=>exact .mem _ _
 | bot=>exact .bot
 | top=>exact .top
 | and _ _ ih1 ih2=>exact .and (ih1 f) (ih2 f)
 | or _ _ ih1 ih2=>exact .or (ih1 f) (ih2 f)
 | ex _ ih=>exact .ex (ih _)
 | all _ ih=>exact .all (ih _)
 | ball j _ ih =>
  change SetFormula.IsGPF (.all (.imp (.mem 0 (f j).succ) _))
  exact .ball (f j) (ih _)
def SP {M : Type u} (E : M->M->Prop) {n : ℕ} (τ : Fin n->ℤ)
 (P : (Fin n->M)->Prop) : Prop :=
 ∃ φ : SetFormula n,φ.HasStratification τ/\∀ ρ,φ.Realize E ρ↔P ρ
def DP {M : Type u} (E : M->M->Prop) {n : ℕ} (P : (Fin n->M)->Prop) : Prop := ∃ φ : SetFormula n,∀ ρ,φ.Realize E ρ↔P ρ
def GP {M : Type u} (E : M->M->Prop) {n : ℕ} (P : (Fin n->M)->Prop) : Prop := ∃ φ : SetFormula n,φ.IsGPF/\∀ ρ,φ.Realize E ρ↔P ρ
section PredCombinators
variable {M : Type u} {E : M->M->Prop}
lemma SP.congr {n : ℕ} {τ : Fin n->ℤ} {P Q : (Fin n->M)->Prop}
 (h : ∀ ρ,P ρ↔Q ρ) (hP : SP E τ P) : SP E τ Q := by
 rcases hP with ⟨φ,hst,hreal⟩; exact ⟨φ,hst,fun ρ=>(hreal ρ).trans (h ρ)⟩
lemma SP.eq {n : ℕ} {τ : Fin n->ℤ} (i j : Fin n) (h : τ i = τ j) :
 SP E τ (fun ρ=>ρ i = ρ j) :=
 ⟨.eq i j,h,fun _=>Iff.rfl⟩
lemma SP.ma {n : ℕ} {τ : Fin n->ℤ} (i j : Fin n) (h : τ i + 1 = τ j) :
 SP E τ (fun ρ=>E (ρ i) (ρ j)) :=
 ⟨.mem i j,h,fun _=>Iff.rfl⟩
lemma SP.bot {n : ℕ} {τ : Fin n->ℤ} : SP E τ (fun _=>False) := ⟨.bot,trivial,fun _=>Iff.rfl⟩
lemma SP.top {n : ℕ} {τ : Fin n->ℤ} : SP E τ (fun _=>True) := ⟨.top,trivial,fun _=>Iff.rfl⟩
lemma SP.and {n : ℕ} {τ : Fin n->ℤ} {P Q : (Fin n->M)->Prop}
 (hP : SP E τ P) (hQ : SP E τ Q) :
 SP E τ (fun ρ=>P ρ/\Q ρ) := by
 rcases hP with ⟨φ,h1,r1⟩; rcases hQ with ⟨ψ,h2,r2⟩; exact ⟨.and φ ψ,⟨h1,h2⟩,fun ρ=>and_congr (r1 ρ) (r2 ρ)⟩
lemma SP.or {n : ℕ} {τ : Fin n->ℤ} {P Q : (Fin n->M)->Prop}
 (hP : SP E τ P) (hQ : SP E τ Q) :
 SP E τ (fun ρ=>P ρ\/Q ρ) := by
 rcases hP with ⟨φ,h1,r1⟩; rcases hQ with ⟨ψ,h2,r2⟩; exact ⟨.or φ ψ,⟨h1,h2⟩,fun ρ=>or_congr (r1 ρ) (r2 ρ)⟩
lemma SP.imp {n : ℕ} {τ : Fin n->ℤ} {P Q : (Fin n->M)->Prop}
 (hP : SP E τ P) (hQ : SP E τ Q) :
 SP E τ (fun ρ=>P ρ->Q ρ) := by
 rcases hP with ⟨φ,h1,r1⟩; rcases hQ with ⟨ψ,h2,r2⟩; exact ⟨.imp φ ψ,⟨h1,h2⟩,fun ρ=>imp_congr (r1 ρ) (r2 ρ)⟩
lemma SP.not {n : ℕ} {τ : Fin n->ℤ} {P : (Fin n->M)->Prop}
 (hP : SP E τ P) : SP E τ (fun ρ=>¬ P ρ) :=
 hP.imp .bot
lemma SP.iff {n : ℕ} {τ : Fin n->ℤ} {P Q : (Fin n->M)->Prop}
 (hP : SP E τ P) (hQ : SP E τ Q) :
 SP E τ (fun ρ=>P ρ↔Q ρ) :=
 (hP.imp hQ).and (hQ.imp hP) |>.congr (fun _=>iff_iff_implies_and_implies.symm)
lemma SP.all {n : ℕ} {τ : Fin n->ℤ} (t : ℤ) {P : (Fin (n + 1)->M)->Prop}
 (hP : SP E (Fin.cons t τ) P) :
 SP E τ (fun ρ=>∀ x : M,P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,hst,hreal⟩; exact ⟨.all φ,⟨t,hst⟩,fun ρ=>forall_congr' fun x=>hreal (Fin.cons x ρ)⟩
lemma SP.ex {n : ℕ} {τ : Fin n->ℤ} (t : ℤ) {P : (Fin (n + 1)->M)->Prop}
 (hP : SP E (Fin.cons t τ) P) :
 SP E τ (fun ρ=>∃ x : M,P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,hst,hreal⟩; exact ⟨.ex φ,⟨t,hst⟩,fun ρ=>exists_congr fun x=>hreal (Fin.cons x ρ)⟩
lemma SP.rename {m n : ℕ} (f : Fin m->Fin n) {τ : Fin n->ℤ}
 {P : (Fin m->M)->Prop} (hP : SP E (τ ∘ f) P) :
 SP E τ (fun ρ=>P (ρ ∘ f)) := by
 rcases hP with ⟨φ,hst,hreal⟩; exact ⟨renF f φ,(hasStratification_renameFormula f φ τ).mpr hst, fun ρ=>(r_renF E f φ ρ).trans (hreal (ρ ∘ f))⟩
lemma SP.cp (hN : IsNFUModel M E) {n : ℕ} {t : ℤ} {τ : Fin n->ℤ}
 {P : (Fin (n + 1)->M)->Prop} (hP : SP E (Fin.cons t τ) P) (p : Fin n->M) :
 ∃ s : M,∀ x : M,E x s↔P (Fin.cons x p) := by
 rcases hP with ⟨φ,hst,hreal⟩; rcases hN.2 φ ⟨Fin.cons t τ,hst⟩ p with ⟨s,hs⟩; exact ⟨s,fun x=>(hs x).trans (hreal (Fin.cons x p))⟩
lemma SP.isSubset {n : ℕ} {τ : Fin n->ℤ} (i j : Fin n) (h : τ i = τ j) :
 SP E τ (fun ρ=>IS E (ρ i) (ρ j)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.all (τ i - 1) (SP.imp
   (SP.ma 0 i.succ (by simp))
   (SP.ma 0 j.succ (by simp [h]))))
lemma SP.ip {n : ℕ} {τ : Fin n->ℤ} (i j k : Fin n)
 (hij : τ i = τ j) (hik : τ i + 2 = τ k) :
 SP E τ (fun ρ=>IP E (ρ i) (ρ j) (ρ k)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.ex (τ i + 1) (SP.ex (τ i + 1) (SP.and (SP.all (τ i) (SP.iff
   (SP.ma 0 (f2 0) (by simp only [cz,cs]))
   (SP.eq 0 i.succ.succ.succ (by simp only [cz,cs]))))
   (SP.and (SP.all (τ i) (SP.iff
    (SP.ma 0 (fs 0) (by simp only [cz,cs]))
    (SP.or
     (SP.eq 0 i.succ.succ.succ (by simp only [cz,cs]))
     (SP.eq 0 j.succ.succ.succ (by simp only [cz,cs,hij])))))
    (SP.all (τ i + 1) (SP.iff
     (SP.ma 0 k.succ.succ.succ (by simp only [cz,cs]; omega))
     (SP.or
      (SP.eq 0 (f2 0) (by simp only [cz,cs]))
      (SP.eq 0 (fs 0) (by simp only [cz,cs])))))))))
lemma SP.rh {n : ℕ} {τ : Fin n->ℤ} (r i j : Fin n)
 (hij : τ i = τ j) (hir : τ i + 3 = τ r) :
 SP E τ (fun ρ=>RH E (ρ r) (ρ i) (ρ j)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.ex (τ i + 2) (SP.and
   (SP.ip i.succ j.succ 0 (by simp only [cs,hij]) (by simp only [cz,cs]))
   (SP.ma 0 r.succ (by simp only [cz,cs]; omega))))
lemma SP.isFunction {n : ℕ} {τ : Fin n->ℤ} (a b f : Fin n)
 (hab : τ a = τ b) (haf : τ a + 2 = τ f) :
 SP E τ (fun ρ=>IsFunction E (ρ a) (ρ b) (ρ f)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.all (τ a + 1)
   (SP.imp (SP.ma 0 f.succ (by simp only [cz,cs]; omega))
    (SP.ex (τ a - 1) (SP.ex (τ a - 1) (SP.and
     (SP.ma (fs 0) a.succ.succ.succ (by simp only [cz,cs]; omega))
     (SP.and
      (SP.ma 0 b.succ.succ.succ (by simp only [cz,cs,hab]; omega))
      (SP.ip (fs 0) 0 (f2 0)
       (by simp only [cz,cs])
       (by simp only [cz,cs]; omega))))))))
   (SP.all (τ a - 1)
    (SP.imp (SP.ma 0 a.succ (by simp only [cz,cs]; omega))
     (SP.ex (τ a - 1) (SP.and (SP.and
      (SP.ma 0 b.succ.succ (by simp only [cz,cs,hab]; omega))
      (SP.rh f.succ.succ (fs 0) 0
       (by simp only [cz,cs])
       (by simp only [cz,cs]; omega)))
      (SP.all (τ a - 1) (SP.imp (SP.and
       (SP.ma 0 b.succ.succ.succ (by simp only [cz,cs,hab]; omega))
       (SP.rh f.succ.succ.succ (f2 0) 0
        (by simp only [cz,cs])
        (by simp only [cz,cs]; omega)))
       (SP.eq 0 (fs 0) (by simp only [cz,cs])))))))))
lemma DP.congr {n : ℕ} {P Q : (Fin n->M)->Prop}
 (h : ∀ ρ,P ρ↔Q ρ) (hP : DP E P) : DP E Q := by
 rcases hP with ⟨φ,hreal⟩; exact ⟨φ,fun ρ=>(hreal ρ).trans (h ρ)⟩
lemma DP.eq {n : ℕ} (i j : Fin n) : DP E (fun ρ : Fin n->M=>ρ i = ρ j) := ⟨.eq i j,fun _=>Iff.rfl⟩
lemma DP.ma {n : ℕ} (i j : Fin n) : DP E (fun ρ : Fin n->M=>E (ρ i) (ρ j)) := ⟨.mem i j,fun _=>Iff.rfl⟩
lemma DP.bot {n : ℕ} : DP E (fun _ : Fin n->M=>False) := ⟨.bot,fun _=>Iff.rfl⟩
lemma DP.top {n : ℕ} : DP E (fun _ : Fin n->M=>True) := ⟨.top,fun _=>Iff.rfl⟩
lemma DP.and {n : ℕ} {P Q : (Fin n->M)->Prop} (hP : DP E P) (hQ : DP E Q) :
 DP E (fun ρ=>P ρ/\Q ρ) := by
 rcases hP with ⟨φ,r1⟩; rcases hQ with ⟨ψ,r2⟩; exact ⟨.and φ ψ,fun ρ=>and_congr (r1 ρ) (r2 ρ)⟩
lemma DP.or {n : ℕ} {P Q : (Fin n->M)->Prop} (hP : DP E P) (hQ : DP E Q) :
 DP E (fun ρ=>P ρ\/Q ρ) := by
 rcases hP with ⟨φ,r1⟩; rcases hQ with ⟨ψ,r2⟩; exact ⟨.or φ ψ,fun ρ=>or_congr (r1 ρ) (r2 ρ)⟩
lemma DP.imp {n : ℕ} {P Q : (Fin n->M)->Prop} (hP : DP E P) (hQ : DP E Q) :
 DP E (fun ρ=>P ρ->Q ρ) := by
 rcases hP with ⟨φ,r1⟩; rcases hQ with ⟨ψ,r2⟩; exact ⟨.imp φ ψ,fun ρ=>imp_congr (r1 ρ) (r2 ρ)⟩
lemma DP.not {n : ℕ} {P : (Fin n->M)->Prop} (hP : DP E P) :
 DP E (fun ρ=>¬ P ρ) := hP.imp .bot
lemma DP.iff {n : ℕ} {P Q : (Fin n->M)->Prop} (hP : DP E P) (hQ : DP E Q) :
 DP E (fun ρ=>P ρ↔Q ρ) :=
 (hP.imp hQ).and (hQ.imp hP) |>.congr (fun _=>iff_iff_implies_and_implies.symm)
lemma DP.all {n : ℕ} {P : (Fin (n + 1)->M)->Prop} (hP : DP E P) :
 DP E (fun ρ=>∀ x : M,P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,r⟩; exact ⟨.all φ,fun ρ=>forall_congr' fun x=>r (Fin.cons x ρ)⟩
lemma DP.ex {n : ℕ} {P : (Fin (n + 1)->M)->Prop} (hP : DP E P) :
 DP E (fun ρ=>∃ x : M,P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,r⟩; exact ⟨.ex φ,fun ρ=>exists_congr fun x=>r (Fin.cons x ρ)⟩
lemma DP.closure (hGPK : IsGPKInftyPlusModel M E) {n : ℕ}
 {P : (Fin (n + 1)->M)->Prop} (hP : DP E P) (p : Fin n->M) :
 ∃ c : M,∀ x : M,E x c ↔
  ∀ y : M,(∀ z : M,P (Fin.cons z p)->E z y)->E x y := by
 rcases hP with ⟨φ,hreal⟩; rcases hGPK.2.2.1 φ p with ⟨c,hc⟩; refine ⟨c,fun x=>(hc x).trans ?_⟩; refine forall_congr' fun y=>imp_congr ?_ Iff.rfl; exact forall_congr' fun z=>imp_congr (hreal (Fin.cons z p)) Iff.rfl
lemma GP.congr {n : ℕ} {P Q : (Fin n->M)->Prop}
 (h : ∀ ρ,P ρ↔Q ρ) (hP : GP E P) : GP E Q := by
 rcases hP with ⟨φ,hgpf,hreal⟩; exact ⟨φ,hgpf,fun ρ=>(hreal ρ).trans (h ρ)⟩
lemma GP.td {n : ℕ} {P : (Fin n->M)->Prop} (hP : GP E P) : DP E P := by
 rcases hP with ⟨φ,_,hreal⟩; exact ⟨φ,hreal⟩
lemma GP.eq {n : ℕ} (i j : Fin n) : GP E (fun ρ : Fin n->M=>ρ i = ρ j) := ⟨.eq i j,.eq i j,fun _=>Iff.rfl⟩
lemma GP.ma {n : ℕ} (i j : Fin n) : GP E (fun ρ : Fin n->M=>E (ρ i) (ρ j)) := ⟨.mem i j,.mem i j,fun _=>Iff.rfl⟩
lemma GP.bot {n : ℕ} : GP E (fun _ : Fin n->M=>False) := ⟨.bot,.bot,fun _=>Iff.rfl⟩
lemma GP.top {n : ℕ} : GP E (fun _ : Fin n->M=>True) := ⟨.top,.top,fun _=>Iff.rfl⟩
lemma GP.and {n : ℕ} {P Q : (Fin n->M)->Prop} (hP : GP E P) (hQ : GP E Q) :
 GP E (fun ρ=>P ρ/\Q ρ) := by
 rcases hP with ⟨φ,g1,r1⟩; rcases hQ with ⟨ψ,g2,r2⟩; exact ⟨.and φ ψ,.and g1 g2,fun ρ=>and_congr (r1 ρ) (r2 ρ)⟩
lemma GP.or {n : ℕ} {P Q : (Fin n->M)->Prop} (hP : GP E P) (hQ : GP E Q) :
 GP E (fun ρ=>P ρ\/Q ρ) := by
 rcases hP with ⟨φ,g1,r1⟩; rcases hQ with ⟨ψ,g2,r2⟩; exact ⟨.or φ ψ,.or g1 g2,fun ρ=>or_congr (r1 ρ) (r2 ρ)⟩
lemma GP.ex {n : ℕ} {P : (Fin (n + 1)->M)->Prop} (hP : GP E P) :
 GP E (fun ρ=>∃ x : M,P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,g,r⟩; exact ⟨.ex φ,.ex g,fun ρ=>exists_congr fun x=>r (Fin.cons x ρ)⟩
lemma GP.all {n : ℕ} {P : (Fin (n + 1)->M)->Prop} (hP : GP E P) :
 GP E (fun ρ=>∀ x : M,P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,g,r⟩; exact ⟨.all φ,.all g,fun ρ=>forall_congr' fun x=>r (Fin.cons x ρ)⟩
lemma GP.ball {n : ℕ} (j : Fin n) {P : (Fin (n + 1)->M)->Prop} (hP : GP E P) :
 GP E (fun ρ=>∀ x : M,E x (ρ j)->P (Fin.cons x ρ)) := by
 rcases hP with ⟨φ,g,r⟩; exact ⟨.all (.imp (.mem 0 j.succ) φ),.ball j g, fun ρ=>forall_congr' fun x=>imp_congr Iff.rfl (r (Fin.cons x ρ))⟩
lemma GP.cp (hGPK : IsGPKInftyPlusModel M E) {n : ℕ}
 {P : (Fin (n + 1)->M)->Prop} (hP : GP E P) (p : Fin n->M) :
 ∃ s : M,∀ x : M,E x s↔P (Fin.cons x p) := by
 rcases hP with ⟨φ,hgpf,hreal⟩; rcases hGPK.2.1 φ hgpf p with ⟨s,hs⟩; exact ⟨s,fun x=>(hs x).trans (hreal (Fin.cons x p))⟩
lemma GP.isSubset {n : ℕ} (i j : Fin n) :
 GP E (fun ρ=>IS E (ρ i) (ρ j)) :=
 (GP.ball i (GP.ma 0 j.succ)).congr (fun _=>Iff.rfl)
lemma GP.isSingleton {n : ℕ} (i s : Fin n) :
 GP E (fun ρ=>∀ z : M,E z (ρ s)↔z = ρ i) := by
 refine (GP.and (GP.ball s (GP.eq 0 i.succ)) (GP.ma i s)).congr ?_; intro ρ; constructor
 · rintro ⟨h1,h2⟩ z; exact ⟨fun hz=>h1 z hz,fun h=>h ▸ h2⟩
 · intro h; exact ⟨fun z hz=>(h z).mp hz,(h (ρ i)).mpr rfl⟩
lemma GP.isUnorderedPair {n : ℕ} (i j t : Fin n) :
 GP E (fun ρ=>∀ z : M,E z (ρ t)↔z = ρ i\/z = ρ j) := by
 refine (GP.and (GP.ball t (GP.or (GP.eq 0 i.succ) (GP.eq 0 j.succ))) (GP.and (GP.ma i t) (GP.ma j t))).congr ?_; intro ρ; constructor
 · rintro ⟨h1,hi,hj⟩ z; exact ⟨fun hz=>h1 z hz,fun h=>h.elim (fun e=>e ▸ hi) (fun e=>e ▸ hj)⟩
 · intro h; exact ⟨fun z hz=>(h z).mp hz,(h (ρ i)).mpr (o1 rfl),(h (ρ j)).mpr (o2 rfl)⟩
lemma GP.ip {n : ℕ} (i j k : Fin n) :
 GP E (fun ρ=>IP E (ρ i) (ρ j) (ρ k)) :=
 GP.congr (fun _=>Iff.rfl)
  (GP.ex (GP.ex (GP.and (GP.isSingleton i.succ.succ 1) (GP.and (GP.isUnorderedPair i.succ.succ j.succ.succ 0) (GP.isUnorderedPair 1 0 k.succ.succ)))))
lemma GP.rh {n : ℕ} (r i j : Fin n) :
 GP E (fun ρ=>RH E (ρ r) (ρ i) (ρ j)) :=
 (GP.ex (GP.and (GP.ip i.succ j.succ 0) (GP.ma 0 r.succ))).congr
  (fun _=>Iff.rfl)
end PredCombinators
section CommonSetTheory
variable {M : Type u} {E : M->M->Prop}
lemma ip_inj (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {x_1 y_1 x_2 y_2 p : M} (h1 : IP E x_1 y_1 p) (h2 : IP E x_2 y_2 p) :
 x_1 = x_2/\y_1 = y_2 := by
 rcases h1 with ⟨s_1,t_1,hs_1,ht_1,hp_1⟩; rcases h2 with ⟨s_2,t_2,hs_2,ht_2,hp_2⟩; have hs1_in : E s_1 p := (hp_1 s_1).mpr (o1 rfl); have ht1_in : E t_1 p := (hp_1 t_1).mpr (o2 rfl); have hs2_in : E s_2 p := (hp_2 s_2).mpr (o1 rfl); have ht2_in : E t_2 p := (hp_2 t_2).mpr (o2 rfl)
 have hx1 : x_1 = x_2 := by
  rcases (hp_2 s_1).mp hs1_in with rfl | rfl
  · exact (hs_2 x_1).mp ((hs_1 x_1).mpr rfl)
  · have h12 : x_1 = x_2\/x_1 = y_2 := (ht_2 x_1).mp ((hs_1 x_1).mpr rfl); have h21 : x_2 = x_1 := (hs_1 x_2).mp ((ht_2 x_2).mpr (o1 rfl)); exact h21.symm
 subst hx1; have hs_eq : s_1 = s_2 := hwe s_1 s_2 ⟨x_1,(hs_1 x_1).mpr rfl⟩ (fun z=>(hs_1 z).trans (hs_2 z).symm); subst hs_eq; refine ⟨rfl,?_⟩
 by_cases hy1 : y_1 = x_1
 · have ht1_eq_s : t_1 = s_1 :=
    hwe t_1 s_1 ⟨x_1,(ht_1 x_1).mpr (o1 rfl)⟩ (fun z=>by rw [ht_1,hs_1,hy1,or_self])
   have ht2_eq_s : t_2 = s_1 := by
    rcases (hp_1 t_2).mp ht2_in with h | h
    · exact h
    · exact h.trans ht1_eq_s
   rw [hy1]; exact ((hs_1 y_2).mp ((ht2_eq_s ▸ ht_2 y_2).mpr (o2 rfl))).symm
 · have ht1_ne_s : t_1 ≠ s_1 := by
    intro h; subst h; exact hy1 ((hs_1 y_1).mp ((ht_1 y_1).mpr (o2 rfl)))
   have ht1_eq_t2 : t_1 = t_2 := by
    rcases (hp_2 t_1).mp ht1_in with h | h
    · exact (ht1_ne_s h).elim
    · exact h
   subst ht1_eq_t2; rcases (ht_2 y_1).mp ((ht_1 y_1).mpr (o2 rfl)) with h | h
   · exact (hy1 h).elim
   · exact h
lemma ip_uq (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {x y p_1 p_2 : M} (h1 : IP E x y p_1) (h2 : IP E x y p_2) : p_1 = p_2 := by
 rcases h1 with ⟨s_1,t_1,hs_1,ht_1,hp_1⟩; rcases h2 with ⟨s_2,t_2,hs_2,ht_2,hp_2⟩; have hs : s_1 = s_2 := hwe s_1 s_2 ⟨x,(hs_1 x).mpr rfl⟩ (fun z=>(hs_1 z).trans (hs_2 z).symm); have ht : t_1 = t_2 := hwe t_1 t_2 ⟨x,(ht_1 x).mpr (o1 rfl)⟩ (fun z=>(ht_1 z).trans (ht_2 z).symm); subst hs; subst ht; exact hwe p_1 p_2 ⟨s_1,(hp_1 s_1).mpr (o1 rfl)⟩ (fun z=>(hp_1 z).trans (hp_2 z).symm)
lemma isLub_unique {L R S u_1 u_2 : M} (hpo : IPO E L R)
 (h1 : IsLub E L R S u_1) (h2 : IsLub E L R S u_2) : u_1 = u_2 :=
 hpo.2.2.1 u_1 u_2 h1.1 h2.1 (h1.2.2 u_2 h2.1 h2.2.1) (h2.2.2 u_1 h1.1 h1.2.1)
lemma isGlb_unique {L R S u_1 u_2 : M} (hpo : IPO E L R)
 (h1 : IsGlb E L R S u_1) (h2 : IsGlb E L R S u_2) : u_1 = u_2 :=
 hpo.2.2.1 u_1 u_2 h1.1 h2.1 (h2.2.2 u_1 h1.1 h1.2.1) (h1.2.2 u_2 h2.1 h2.2.1)
lemma isCompleteLattice_dual {K R K_op : M}
 (hcl : ICL E K R)
 (hpair : ∀ x y : M,∃ p : M,IP E x y p)
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 (hop : ∀ p : M,E p K_op↔∃ x y : M,E x K/\E y K/\IP E x y p/\RH E R y x) :
 ICL E K K_op := by
 have hrel : ∀ x y,E x K->E y K->(RH E K_op x y↔RH E R y x) := by
  intro x y hx hy; constructor
  · rintro ⟨p,hp,hpm⟩; rcases (hop p).mp hpm with ⟨x',y',_,_,hp',hr⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hr
  · intro hr; rcases hpair x y with ⟨p,hp⟩; exact ⟨p,hp,(hop p).mpr ⟨x,y,hx,hy,hp,hr⟩⟩
 refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
 · intro p hp; rcases (hop p).mp hp with ⟨x,y,hx,hy,hp',_⟩; exact ⟨x,y,hx,hy,hp'⟩
 · intro x hx; exact (hrel x x hx hx).mpr (hcl.1.2.1 x hx)
 · intro x y hx hy h1 h2; exact hcl.1.2.2.1 x y hx hy ((hrel y x hy hx).mp h2) ((hrel x y hx hy).mp h1)
 · intro x y z hx hy hz h1 h2; exact (hrel x z hx hz).mpr (hcl.1.2.2.2 z y x hz hy hx ((hrel y z hy hz).mp h2) ((hrel x y hx hy).mp h1))
 · intro S hS; rcases hcl.2.2 S hS with ⟨u,huL,hulb,huglb⟩; refine ⟨u,huL,fun x hx=>(hrel x u (hS x hx) huL).mpr (hulb x hx), fun v hv hvb=>(hrel u v huL hv).mpr (huglb v hv fun x hx=>(hrel x v (hS x hx) hv).mp (hvb x hx))⟩
 · intro S hS; rcases hcl.2.1 S hS with ⟨u,huL,huub,hulub⟩; refine ⟨u,huL,fun x hx=>(hrel u x huL (hS x hx)).mpr (huub x hx), fun v hv hvb=>(hrel v u hv huL).mpr (hulub v hv fun x hx=>(hrel v x hv (hS x hx)).mp (hvb x hx))⟩
lemma rh_cod
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {A B F x y : M} (hf : IsFunction E A B F) (hxy : RH E F x y) :
 E x A/\E y B := by
 rcases hxy with ⟨p,hp,hpm⟩; rcases hf.1 p hpm with ⟨x',y',hx',hy',hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy'⟩
lemma rh_uq
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {A B F x y_1 y_2 : M} (hf : IsFunction E A B F)
 (h1 : RH E F x y_1) (h2 : RH E F x y_2) : y_1 = y_2 := by
 have ⟨hx,hy1⟩ := rh_cod hwe hf h1; have ⟨_,hy2⟩ := rh_cod hwe hf h2; rcases hf.2 x hx with ⟨y0,_,huniq⟩; exact (huniq y_1 ⟨hy1,h1⟩).trans (huniq y_2 ⟨hy2,h2⟩).symm
lemma hom_j
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {L rL K rK F x y u fx fy fu : M}
 (hhom : IsCompleteLatticeHom E L rL K rK F)
 (hpair_set : ∃ s : M,∀ z : M,E z s↔z = x\/z = y)
 (hx : E x L) (hy : E y L)
 (hu : E u L/\RH E rL x u/\RH E rL y u ∧ ∀ v,E v L->RH E rL x v->RH E rL y v->RH E rL u v)
 (hfx : RH E F x fx) (hfy : RH E F y fy) (hfu : RH E F u fu) :
 RH E rK fx fu/\RH E rK fy fu ∧
 ∀ v,E v K->RH E rK fx v->RH E rK fy v->RH E rK fu v := by
 rcases hpair_set with ⟨s,hs⟩
 have hsL : IS E s L := fun z hz=>by
  rcases (hs z).mp hz with rfl | rfl <;> assumption
 have hlub : IsLub E L rL s u := by
  refine ⟨hu.1,fun z hz=>?_,fun v hv hvb=>?_⟩
  · rcases (hs z).mp hz with rfl | rfl
    · exact hu.2.1
    · exact hu.2.2.1
  · exact hu.2.2.2 v hv (hvb x ((hs x).mpr (o1 rfl))) (hvb y ((hs y).mpr (o2 rfl)))
 rcases hhom.2.1 s u hsL hlub fu hfu with ⟨hub,hleast⟩; refine ⟨hub x ((hs x).mpr (o1 rfl)) fx hfx,hub y ((hs y).mpr (o2 rfl)) fy hfy,?_⟩; intro v hv h1 h2; refine hleast v hv fun z hz fz hfz=>?_; rcases (hs z).mp hz with rfl | rfl
 · rw [rh_uq hwe hhom.1 hfz hfx]; exact h1
 · rw [rh_uq hwe hhom.1 hfz hfy]; exact h2
lemma hom_m
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {L rL K rK F x y u fx fy fu : M}
 (hhom : IsCompleteLatticeHom E L rL K rK F)
 (hpair_set : ∃ s : M,∀ z : M,E z s↔z = x\/z = y)
 (hx : E x L) (hy : E y L)
 (hu : E u L/\RH E rL u x/\RH E rL u y ∧ ∀ v,E v L->RH E rL v x->RH E rL v y->RH E rL v u)
 (hfx : RH E F x fx) (hfy : RH E F y fy) (hfu : RH E F u fu) :
 RH E rK fu fx/\RH E rK fu fy ∧
 ∀ v,E v K->RH E rK v fx->RH E rK v fy->RH E rK v fu := by
 rcases hpair_set with ⟨s,hs⟩
 have hsL : IS E s L := fun z hz=>by
  rcases (hs z).mp hz with rfl | rfl <;> assumption
 have hglb : IsGlb E L rL s u := by
  refine ⟨hu.1,fun z hz=>?_,fun v hv hvb=>?_⟩
  · rcases (hs z).mp hz with rfl | rfl
    · exact hu.2.1
    · exact hu.2.2.1
  · exact hu.2.2.2 v hv (hvb x ((hs x).mpr (o1 rfl))) (hvb y ((hs y).mpr (o2 rfl)))
 rcases hhom.2.2 s u hsL hglb fu hfu with ⟨hlb,hgreatest⟩; refine ⟨hlb x ((hs x).mpr (o1 rfl)) fx hfx,hlb y ((hs y).mpr (o2 rfl)) fy hfy,?_⟩; intro v hv h1 h2; refine hgreatest v hv fun z hz fz hfz=>?_; rcases (hs z).mp hz with rfl | rfl
 · rw [rh_uq hwe hhom.1 hfz hfx]; exact h1
 · rw [rh_uq hwe hhom.1 hfz hfy]; exact h2
lemma cl2_m
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 (hpair : ∀ x y : M,∃ p : M,IP E x y p)
 {e0 e1 K R : M} (hne : e0 ≠ e1)
 (hK : ∀ x : M,E x K↔x = e0\/x = e1)
 (hR : ∀ p : M,E p R ↔ IP E e0 e0 p\/IP E e0 e1 p\/IP E e1 e1 p) :
 ICL E K R ∧
 RH E R e0 e1/\¬ RH E R e1 e0 := by
 have hrel : ∀ x y,RelHolds E R x y↔(x = e0/\y = e0)\/(x = e0/\y = e1)\/(x = e1/\y = e1) := by
  intro x y; constructor
  · rintro ⟨p,hp,hpm⟩; rcases (hR p).mp hpm with h | h | h
    · exact o1 (ip_inj hwe hp h)
    · exact o2 (o1 (ip_inj hwe hp h))
    · exact o2 (o2 (ip_inj hwe hp h))
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩) <;> rw [hx,hy]
    · rcases hpair e0 e0 with ⟨p,hp⟩; exact ⟨p,hp,(hR p).mpr (o1 hp)⟩
    · rcases hpair e0 e1 with ⟨p,hp⟩; exact ⟨p,hp,(hR p).mpr (o2 (o1 hp))⟩
    · rcases hpair e1 e1 with ⟨p,hp⟩; exact ⟨p,hp,(hR p).mpr (o2 (o2 hp))⟩
 have h0K : E e0 K := (hK e0).mpr (o1 rfl); have h1K : E e1 K := (hK e1).mpr (o2 rfl); refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,(hrel e0 e1).mpr (o2 (o1 ⟨rfl,rfl⟩)),?_⟩
 · intro p hp; rcases (hR p).mp hp with h | h | h
   · exact ⟨e0,e0,h0K,h0K,h⟩
   · exact ⟨e0,e1,h0K,h1K,h⟩
   · exact ⟨e1,e1,h1K,h1K,h⟩
 · intro x hx; rcases (hK x).mp hx with hx0 | hx1
   · rw [hx0]; exact (hrel e0 e0).mpr (o1 ⟨rfl,rfl⟩)
   · rw [hx1]; exact (hrel e1 e1).mpr (o2 (o2 ⟨rfl,rfl⟩))
 · intro x y _ _ h1 h2; rw [hrel] at h1 h2; rcases h1 with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
   · rw [hx,hy]
   · rw [hx,hy] at h2; rcases h2 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩
     · exact (hne h.symm).elim
     · exact (hne h.symm).elim
     · exact (hne h).elim
   · rw [hx,hy]
 · intro x y z _ _ _ h1 h2
   rw [hrel] at h1 h2 ⊢
   rcases h1 with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
   · rw [hy] at h2; rw [hx]; exact h2
   · rw [hy] at h2; rw [hx]; rcases h2 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hz⟩
     · exact (hne h.symm).elim
     · exact (hne h.symm).elim
     · exact o2 (o1 ⟨rfl,hz⟩)
   · rw [hy] at h2; rw [hx]; exact h2
 · intro S hS
   by_cases h1S : E e1 S
   · refine ⟨e1,h1K,fun x hx=>?_,fun v hv hvb=>hvb e1 h1S⟩; rcases (hK x).mp (hS x hx) with hx0 | hx1
     · rw [hx0]; exact (hrel e0 e1).mpr (o2 (o1 ⟨rfl,rfl⟩))
     · rw [hx1]; exact (hrel e1 e1).mpr (o2 (o2 ⟨rfl,rfl⟩))
   · refine ⟨e0,h0K,fun x hx=>?_,fun v hv _=>?_⟩
     · rcases (hK x).mp (hS x hx) with hx0 | hx1
       · rw [hx0]; exact (hrel e0 e0).mpr (o1 ⟨rfl,rfl⟩)
       · exact (h1S (hx1 ▸ hx)).elim
     · rcases (hK v).mp hv with hv0 | hv1
       · rw [hv0]; exact (hrel e0 e0).mpr (o1 ⟨rfl,rfl⟩)
       · rw [hv1]; exact (hrel e0 e1).mpr (o2 (o1 ⟨rfl,rfl⟩))
 · intro S hS
   by_cases h0S : E e0 S
   · refine ⟨e0,h0K,fun x hx=>?_,fun v hv hvb=>hvb e0 h0S⟩; rcases (hK x).mp (hS x hx) with hx0 | hx1
     · rw [hx0]; exact (hrel e0 e0).mpr (o1 ⟨rfl,rfl⟩)
     · rw [hx1]; exact (hrel e0 e1).mpr (o2 (o1 ⟨rfl,rfl⟩))
   · refine ⟨e1,h1K,fun x hx=>?_,fun v hv _=>?_⟩
     · rcases (hK x).mp (hS x hx) with hx0 | hx1
       · exact (h0S (hx0 ▸ hx)).elim
       · rw [hx1]; exact (hrel e1 e1).mpr (o2 (o2 ⟨rfl,rfl⟩))
     · rcases (hK v).mp hv with hv0 | hv1
       · rw [hv0]; exact (hrel e0 e1).mpr (o2 (o1 ⟨rfl,rfl⟩))
       · rw [hv1]; exact (hrel e1 e1).mpr (o2 (o2 ⟨rfl,rfl⟩))
 · intro h; rcases (hrel e1 e0).mp h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩
   · exact hne h.symm
   · exact hne h.symm
   · exact hne h
lemma sp_cl
 {W rW K rK : M}
 (hpoW : IPO E W rW)
 (htotW : ∀ x y : M,E x W->E y W->RH E rW x y\/RH E rW y x)
 (hRK_dom : ∀ p : M,E p rK->∃ x y : M,E x K/\E y K/\IP E x y p)
 (e : SE {w : M // E w W} ≃ {x : M // E x K})
 (hord : ∀ x y : SE {w : M // E w W}, RH E rK (e x).1 (e y).1 ↔ sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1) x y)
 (hmin : ∀ A : M,IS E A K → (∀ x : M,E x A->∃ hx : E x K,e.symm ⟨x,hx⟩ = .bot) ∨ ∃ w_0 : {w : M // E w W}, (∃ x : M,∃ hx : E x K,E x A/\sLv (e.symm ⟨x,hx⟩) = some w_0) ∧ ∀ x : M,∀ hx : E x K,E x A->∀ w : {w : M // E w W}, sLv (e.symm ⟨x,hx⟩) = some w->RH E rW w_0.1 w.1)
 (hlb_set : ∀ A : M,IS E A K → ∃ L_A : M,∀ x : M,E x L_A↔E x K/\∀ y : M,E y A->RH E rK x y) :
 ICL E K rK := by
 let leW : {w : M // E w W}->{w : M // E w W}->Prop := fun a b=>RH E rW a.1 b.1; have hrefl : ∀ w,leW w w := fun w=>hpoW.2.1 w.1 w.2
 have hanti : ∀ a b,leW a b->leW b a->a = b := fun a b h1 h2 =>
  Subtype.ext (hpoW.2.2.1 a.1 b.1 a.2 b.2 h1 h2)
 have htrans : ∀ a b c,leW a b->leW b c->leW a c := fun a b c h1 h2 =>
  hpoW.2.2.2 a.1 b.1 c.1 a.2 b.2 c.2 h1 h2
 have htotal : ∀ a b,leW a b\/leW b a := fun a b=>htotW a.1 b.1 a.2 b.2
 have hrel_symm : ∀ (x y : M) (hx : E x K) (hy : E y K),
  RelHolds E rK x y↔sLe leW (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩) := by
  intro x y hx hy; have := hord (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩)
  simpa only [Equiv.apply_symm_apply] using this
 have hlub_all : ∀ A : M,IS E A K->∃ u : M,IsLub E K rK A u := by
  intro A hA; let S : Set (SE {w : M // E w W}) := {s | E (e s).1 A}
  have hminS : (∀ s ∈ S,s = .bot) ∨
   ∃ w_0 : {w : M // E w W},(∃ s ∈ S,sLv s = some w_0) ∧
    ∀ s ∈ S,∀ w : {w : M // E w W},sLv s = some w->leW w_0 w := by
   rcases hmin A hA with hbot | ⟨w_0,⟨x,hxK,hxA,hlev⟩,hleast⟩
   · left; intro s hs; rcases hbot (e s).1 hs with ⟨hxK,hEq⟩
     simpa using hEq
   · right; refine ⟨w_0,⟨e.symm ⟨x,hxK⟩,by simpa [S] using hxA,hlev⟩,?_⟩; intro s hs w hw
     have hEq : e.symm ⟨(e s).1,(e s).2⟩ = s := by simp
     exact hleast (e s).1 (e s).2 hs w (by rw [hEq]; exact hw)
  rcases spiral_exists_lub hrefl hanti htrans htotal S hminS with ⟨u,hub,hleast⟩; refine ⟨(e u).1,(e u).2,?_,?_⟩
  · intro x hxA; have hxK : E x K := hA x hxA; rw [hrel_symm x (e u).1 hxK (e u).2]
    have : e.symm ⟨(e u).1,(e u).2⟩ = u := by simp
    rw [this]; exact hub (e.symm ⟨x,hxK⟩) (by simpa [S] using hxA)
  · intro v hvK hvb; rw [hrel_symm (e u).1 v (e u).2 hvK]
    have : e.symm ⟨(e u).1,(e u).2⟩ = u := by simp
    rw [this]; refine hleast (e.symm ⟨v,hvK⟩) fun s hs=>?_; have h1 := hvb (e s).1 hs; rw [hrel_symm (e s).1 v (e s).2 hvK] at h1
    simpa using h1
 refine ⟨⟨hRK_dom,?_,?_,?_⟩,hlub_all,?_⟩
 · intro x hxK; rw [hrel_symm x x hxK hxK]; exact spiralLe_refl hrefl _
 · intro x y hxK hyK h1 h2; rw [hrel_symm x y hxK hyK] at h1; rw [hrel_symm y x hyK hxK] at h2; have hEq := spiralLe_antisymm hanti h1 h2; exact congrArg Subtype.val (e.symm.injective hEq)
 · intro x y z hxK hyK hzK h1 h2; rw [hrel_symm x y hxK hyK] at h1; rw [hrel_symm y z hyK hzK] at h2; rw [hrel_symm x z hxK hzK]; exact spiralLe_trans hanti htrans h1 h2
 · intro A hA; rcases hlb_set A hA with ⟨L_A,hLA⟩; have hLA_sub : IS E L_A K := fun x hx=>((hLA x).mp hx).1; rcases hlub_all L_A hLA_sub with ⟨u,huK,huub,hulub⟩; refine ⟨u,huK,fun y hyA=>?_,fun v hvK hvb=>huub v ((hLA v).mpr ⟨hvK,hvb⟩)⟩; exact hulub y (hA y hyA) fun x hxLA=>((hLA x).mp hxLA).2 y hyA
def RS {M : Type u} (E : M->M->Prop) (R x y : M) : Prop := RH E R x y/\x ≠ y
def IM {M : Type u} (E : M->M->Prop) (W R w w' : M) : Prop := E w W/\E w' W/\RS E R w w' ∧
 ∀ u : M,E u W->RS E R w u->RH E R w' u
def ILe {M : Type u} (E : M->M->Prop) (W R w : M) : Prop := E w W/\∀ u : M,E u W->RH E R w u
def IL {M : Type u} (E : M->M->Prop) (W R w : M) : Prop := E w W/\(∃ v : M,E v W/\RS E R v w) ∧
 ∀ v : M,E v W->RS E R v w->¬ IM E W R v w
def IWO {M : Type u} (E : M->M->Prop) (W rW : M) : Prop := IPO E W rW ∧
 (∀ x y : M,E x W->E y W->RH E rW x y\/RH E rW y x) ∧
 (∀ A : M,IS E A W->(∃ x : M,E x A) → ∃ m : M,E m A/\∀ x : M,E x A->RH E rW m x)
def IJ {M : Type u} (E : M->M->Prop) (L R x y u : M) : Prop := E u L/\RH E R x u/\RH E R y u ∧
 ∀ v : M,E v L->RH E R x v->RH E R y v->RH E R u v
def IMe {M : Type u} (E : M->M->Prop) (L R x y u : M) : Prop := E u L/\RH E R u x/\RH E R u y ∧
 ∀ v : M,E v L->RH E R v x->RH E R v y->RH E R v u
def SS {M : Type u} (E : M->M->Prop) (L R x y z x' y' z' : M) : Prop := (∃ u : M,IJ E L R y z u/\IMe E L R x u x') ∧
 (∃ u : M,IJ E L R z x u/\IMe E L R y u y') ∧
 (∃ u : M,IJ E L R x y u/\IMe E L R z u z')
lemma cl_jm
 {L R x y : M} (hcl : ICL E L R)
 (hpair_set : ∃ s : M,∀ z : M,E z s↔z = x\/z = y)
 (hx : E x L) (hy : E y L) :
 (∃ u : M,IJ E L R x y u)/\(∃ u : M,IMe E L R x y u) := by
 rcases hpair_set with ⟨s,hs⟩
 have hsL : IS E s L := fun z hz=>by
  rcases (hs z).mp hz with rfl | rfl <;> assumption
 constructor
 · rcases hcl.2.1 s hsL with ⟨u,huL,huub,hulub⟩
   exact ⟨u,huL,huub x ((hs x).mpr (o1 rfl)),huub y ((hs y).mpr (o2 rfl)),
    fun v hv h1 h2=>hulub v hv fun z hz=>by rcases (hs z).mp hz with rfl | rfl <;> assumption⟩
 · rcases hcl.2.2 s hsL with ⟨u,huL,hulb,huglb⟩
   exact ⟨u,huL,hulb x ((hs x).mpr (o1 rfl)),hulb y ((hs y).mpr (o2 rfl)),
    fun v hv h1 h2=>huglb v hv fun z hz=>by rcases (hs z).mp hz with rfl | rfl <;> assumption⟩
lemma isJoin_unique {L R x y u_1 u_2 : M} (hpo : IPO E L R)
 (h1 : IJ E L R x y u_1) (h2 : IJ E L R x y u_2) : u_1 = u_2 :=
 hpo.2.2.1 u_1 u_2 h1.1 h2.1 (h1.2.2.2 u_2 h2.1 h2.2.1 h2.2.2.1) (h2.2.2.2 u_1 h1.1 h1.2.1 h1.2.2.1)
lemma isMeet_unique {L R x y u_1 u_2 : M} (hpo : IPO E L R)
 (h1 : IMe E L R x y u_1) (h2 : IMe E L R x y u_2) : u_1 = u_2 :=
 hpo.2.2.1 u_1 u_2 h1.1 h2.1 (h2.2.2.2 u_1 h1.1 h1.2.1 h1.2.2.1) (h1.2.2.2 u_2 h2.1 h2.2.1 h2.2.2.1)
lemma ss_uq {L R x y z x_1 y_1 z_1 x_2 y_2 z_2 : M} (hpo : IPO E L R)
 (h1 : SS E L R x y z x_1 y_1 z_1) (h2 : SS E L R x y z x_2 y_2 z_2) :
 x_1 = x_2/\y_1 = y_2/\z_1 = z_2 := by
 rcases h1 with ⟨⟨u1,hu1,hm1⟩,⟨v1,hv1,hn1⟩,⟨w1,hw1,hk1⟩⟩; rcases h2 with ⟨⟨u2,hu2,hm2⟩,⟨v2,hv2,hn2⟩,⟨w2,hw2,hk2⟩⟩; have hu : u1 = u2 := isJoin_unique hpo hu1 hu2; have hv : v1 = v2 := isJoin_unique hpo hv1 hv2; have hw : w1 = w2 := isJoin_unique hpo hw1 hw2; subst hu; subst hv; subst hw; exact ⟨isMeet_unique hpo hm1 hm2,isMeet_unique hpo hn1 hn2,isMeet_unique hpo hk1 hk2⟩
def DSU {M : Type u} (E : M->M->Prop)
 (L rL a b c W rW w gx gy gz : M) : Prop :=
 E w W ∧
 (∀ f : M,(f = gx\/f = gy\/f = gz) → (∀ p : M,E p f->∃ u t : M,E u W/\RH E rW u w/\E t L/\IP E u t p) ∧ (∀ u : M,E u W->RH E rW u w->∃! t : M,E t L/\RH E f u t)) ∧
 (∀ w_0 : M,ILe E W rW w_0 → RH E gx w_0 a/\RH E gy w_0 b/\RH E gz w_0 c) ∧
 (∀ u u' : M,E u W->E u' W->RH E rW u' w->IM E W rW u u' → ∀ x y z x' y' z' : M, RH E gx u x->RH E gy u y->RH E gz u z → RH E gx u' x'->RH E gy u' y'->RH E gz u' z' → SS E L rL x y z x' y' z') ∧
 (∀ u : M,E u W->RH E rW u w->IL E W rW u → (∀ t : M,RH E gx u t → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gx v tv->RH E rL t tv) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gx v tv->RH E rL s tv) → RH E rL s t)) ∧ (∀ t : M,RH E gy u t → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gy v tv->RH E rL t tv) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gy v tv->RH E rL s tv) → RH E rL s t)) ∧ (∀ t : M,RH E gz u t → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gz v tv->RH E rL t tv) ∧ (∀ s : M,E s L →
  (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gz v tv->RH E rL s tv) →
  RH E rL s t)))
def DS {M : Type u} (E : M->M->Prop)
 (L rL a b c W rW gx gy gz : M) : Prop :=
 IsFunction E W L gx/\IsFunction E W L gy/\IsFunction E W L gz ∧
 (∀ w_0 : M,ILe E W rW w_0 → RH E gx w_0 a/\RH E gy w_0 b/\RH E gz w_0 c) ∧
 (∀ u u' : M,E u W->E u' W->IM E W rW u u' → ∀ x y z x' y' z' : M, RH E gx u x->RH E gy u y->RH E gz u z → RH E gx u' x'->RH E gy u' y'->RH E gz u' z' → SS E L rL x y z x' y' z') ∧
 (∀ u : M,E u W->IL E W rW u → (∀ t : M,RH E gx u t → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gx v tv->RH E rL t tv) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gx v tv->RH E rL s tv) → RH E rL s t)) ∧ (∀ t : M,RH E gy u t → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gy v tv->RH E rL t tv) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gy v tv->RH E rL s tv) → RH E rL s t)) ∧ (∀ t : M,RH E gz u t → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gz v tv->RH E rL t tv) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E gz v tv->RH E rL s tv) →
  RH E rL s t)))
lemma wellOrder_exists_least {W rW : M} (hwo : IWO E W rW)
 (hne : ∃ w : M,E w W) : ∃ w_0 : M,ILe E W rW w_0 :=
 hwo.2.2 W (fun _ h=>h) hne
lemma il_uq {W rW w_1 w_2 : M} (hpo : IPO E W rW)
 (h1 : ILe E W rW w_1) (h2 : ILe E W rW w_2) : w_1 = w_2 :=
 hpo.2.2.1 w_1 w_2 h1.1 h2.1 (h1.2 w_2 h2.1) (h2.2 w_1 h1.1)
lemma isImmSucc_unique {W rW w u_1 u_2 : M} (hpo : IPO E W rW)
 (h1 : IM E W rW w u_1) (h2 : IM E W rW w u_2) : u_1 = u_2 :=
 hpo.2.2.1 u_1 u_2 h1.2.1 h2.2.1 (h1.2.2.2 u_2 h2.2.1 h2.2.2.1) (h2.2.2.2 u_1 h1.2.1 h1.2.2.1)
lemma o_tri {W rW u : M}
 (hpo : IPO E W rW)
 (htot : ∀ x y : M,E x W->E y W->RH E rW x y\/RH E rW y x)
 (hu : E u W) :
 ILe E W rW u ∨
 (∃ v : M,E v W/\IM E W rW v u) ∨
 IL E W rW u := by
 by_cases hleast : ∀ x : M,E x W->RH E rW u x
 · exact o1 ⟨hu,hleast⟩
 · push_neg at hleast
   rcases hleast with ⟨v0,hv0W,hnot⟩
   have hv0_lt : RS E rW v0 u := by
    rcases htot u v0 hu hv0W with h | h
    · exact (hnot h).elim
    · exact ⟨h,fun heq=>hnot (heq ▸ hpo.2.1 u hu)⟩
   by_cases hpred : ∃ v : M,E v W/\IM E W rW v u
   · exact o2 (o1 hpred)
   · refine o2 (o2 ⟨hu,⟨v0,hv0W,hv0_lt⟩,fun v hvW _ his=>hpred ⟨v,hvW,his⟩⟩)
lemma dsu_ag
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {L rL a b c W rW w_1 w_2 gx_1 gy_1 gz_1 gx_2 gy_2 gz_2 : M}
 (hcl : ICL E L rL)
 (hpoW : IPO E W rW)
 (htotW : ∀ x y : M,E x W->E y W->RH E rW x y\/RH E rW y x)
 (hs1 : DSU E L rL a b c W rW w_1 gx_1 gy_1 gz_1)
 (hs2 : DSU E L rL a b c W rW w_2 gx_2 gy_2 gz_2)
 (hw12 : RH E rW w_1 w_2)
 (hmin_diff : (∃ u : M,E u W/\RH E rW u w_1 ∧ ∃ t_1 t_2 : M,((RH E gx_1 u t_1/\RH E gx_2 u t_2) ∨ (RH E gy_1 u t_1/\RH E gy_2 u t_2) ∨ (RH E gz_1 u t_1/\RH E gz_2 u t_2))/\t_1 ≠ t_2) → ∃ u : M,(E u W/\RH E rW u w_1 ∧ ∃ t_1 t_2 : M,((RH E gx_1 u t_1/\RH E gx_2 u t_2) ∨ (RH E gy_1 u t_1/\RH E gy_2 u t_2) ∨ (RH E gz_1 u t_1/\RH E gz_2 u t_2))/\t_1 ≠ t_2) ∧ ∀ v : M,E v W->RH E rW v w_1 → (∃ t_1 t_2 : M,((RH E gx_1 v t_1/\RH E gx_2 v t_2) ∨ (RH E gy_1 v t_1/\RH E gy_2 v t_2) ∨ (RH E gz_1 v t_1/\RH E gz_2 v t_2))/\t_1 ≠ t_2) → RH E rW u v) :
 ∀ u : M,E u W->RH E rW u w_1 →
  (∀ t_1 t_2 : M,RH E gx_1 u t_1->RH E gx_2 u t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gy_1 u t_1->RH E gy_2 u t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gz_1 u t_1->RH E gz_2 u t_2->t_1 = t_2) := by
 have hval_uniq : ∀ (w f u t_1 t_2 : M),
  (∀ p,E p f->∃ u' t',E u' W/\RH E rW u' w/\E t' L/\IP E u' t' p) →
  (∀ u',E u' W->RH E rW u' w->∃! t',E t' L/\RH E f u' t') →
  RH E f u t_1->RH E f u t_2->t_1 = t_2 := by
  intro w f u t_1 t_2 hdom htot ⟨p1,hp1,hm1⟩ ⟨p2,hp2,hm2⟩; rcases hdom p1 hm1 with ⟨u1,t1',hu1,hle1,ht1',hp1'⟩; rcases ip_inj hwe hp1 hp1' with ⟨rfl,rfl⟩; rcases hdom p2 hm2 with ⟨u2,t2',hu2,hle2,ht2',hp2'⟩; rcases ip_inj hwe hp2 hp2' with ⟨rfl,rfl⟩; rcases htot u hu1 hle1 with ⟨t0,_,huniq⟩; exact (huniq t_1 ⟨ht1',p1,hp1,hm1⟩).trans (huniq t_2 ⟨ht2',p2,hp2,hm2⟩).symm
 have hmemL : ∀ (w f u t : M),
  (∀ p,E p f->∃ u' t',E u' W/\RH E rW u' w/\E t' L/\IP E u' t' p) →
  RH E f u t->E t L := by
  intro w f u t hdom ⟨p,hp,hm⟩; rcases hdom p hm with ⟨u',t',_,_,ht',hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ht'
 by_contra h
 have hex : ∃ u : M,E u W/\RH E rW u w_1 ∧
  ∃ t_1 t_2 : M,((RH E gx_1 u t_1/\RH E gx_2 u t_2) ∨ (RH E gy_1 u t_1/\RH E gy_2 u t_2) ∨
   (RH E gz_1 u t_1/\RH E gz_2 u t_2))/\t_1 ≠ t_2 := by
  by_contra hno; apply h
  intro u huW huw1; refine ⟨fun t_1 t_2 h1 h2=>by_contra fun hne=>hno ⟨u,huW,huw1,t_1,t_2,o1 ⟨h1,h2⟩,hne⟩, fun t_1 t_2 h1 h2=>by_contra fun hne=>hno ⟨u,huW,huw1,t_1,t_2,o2 (o1 ⟨h1,h2⟩),hne⟩, fun t_1 t_2 h1 h2=>by_contra fun hne=>hno ⟨u,huW,huw1,t_1,t_2,o2 (o2 ⟨h1,h2⟩),hne⟩⟩
 rcases hmin_diff hex with ⟨u,⟨huW,huw1,t_1,t_2,hcases,hne⟩,hleast⟩; have huw2 : RH E rW u w_2 := hpoW.2.2.2 u w_1 w_2 huW hs1.1 hs2.1 huw1 hw12
 have hprev : ∀ v : M,E v W->RS E rW v u →
  (∀ s_1 s_2,RH E gx_1 v s_1->RH E gx_2 v s_2->s_1 = s_2) ∧
  (∀ s_1 s_2,RH E gy_1 v s_1->RH E gy_2 v s_2->s_1 = s_2) ∧
  (∀ s_1 s_2,RH E gz_1 v s_1->RH E gz_2 v s_2->s_1 = s_2) := by
  intro v hvW hvu; have hvw1 : RH E rW v w_1 := hpoW.2.2.2 v u w_1 hvW huW hs1.1 hvu.1 huw1
  have hnot : ¬ ∃ s_1 s_2,((RH E gx_1 v s_1/\RH E gx_2 v s_2) ∨ (RH E gy_1 v s_1/\RH E gy_2 v s_2) ∨
   (RH E gz_1 v s_1/\RH E gz_2 v s_2))/\s_1 ≠ s_2 := by
   intro hbad; have huv := hleast v hvW hvw1 hbad; exact hvu.2 (hpoW.2.2.1 v u hvW huW hvu.1 huv)
  refine ⟨fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨s_1,s_2,o1 ⟨h1,h2⟩,hn⟩, fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨s_1,s_2,o2 (o1 ⟨h1,h2⟩),hn⟩, fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨s_1,s_2,o2 (o2 ⟨h1,h2⟩),hn⟩⟩
 rcases o_tri hpoW htotW huW with h0 | ⟨v,hvW,his⟩ | hlim
 · rcases hs1.2.2.1 u h0 with ⟨ha1,hb1,hc1⟩; rcases hs2.2.2.1 u h0 with ⟨ha2,hb2,hc2⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hne ((hval_uniq w_1 gx_1 u t_1 a (hs1.2.1 gx_1 (o1 rfl)).1 (hs1.2.1 gx_1 (o1 rfl)).2 h1 ha1).trans (hval_uniq w_2 gx_2 u t_2 a (hs2.2.1 gx_2 (o1 rfl)).1 (hs2.2.1 gx_2 (o1 rfl)).2 h2 ha2).symm)
   · exact hne ((hval_uniq w_1 gy_1 u t_1 b (hs1.2.1 gy_1 (o2 (o1 rfl))).1 (hs1.2.1 gy_1 (o2 (o1 rfl))).2 h1 hb1).trans (hval_uniq w_2 gy_2 u t_2 b (hs2.2.1 gy_2 (o2 (o1 rfl))).1 (hs2.2.1 gy_2 (o2 (o1 rfl))).2 h2 hb2).symm)
   · exact hne ((hval_uniq w_1 gz_1 u t_1 c (hs1.2.1 gz_1 (o2 (o2 rfl))).1 (hs1.2.1 gz_1 (o2 (o2 rfl))).2 h1 hc1).trans (hval_uniq w_2 gz_2 u t_2 c (hs2.2.1 gz_2 (o2 (o2 rfl))).1 (hs2.2.1 gz_2 (o2 (o2 rfl))).2 h2 hc2).symm)
 · have hvw1 : RH E rW v w_1 := hpoW.2.2.2 v u w_1 hvW huW hs1.1 his.2.2.1.1 huw1; have hvw2 : RH E rW v w_2 := hpoW.2.2.2 v u w_2 hvW huW hs2.1 his.2.2.1.1 huw2; rcases (hs1.2.1 gx_1 (o1 rfl)).2 v hvW hvw1 with ⟨x1,⟨_,hx1⟩,_⟩; rcases (hs1.2.1 gy_1 (o2 (o1 rfl))).2 v hvW hvw1 with ⟨y1,⟨_,hy1⟩,_⟩; rcases (hs1.2.1 gz_1 (o2 (o2 rfl))).2 v hvW hvw1 with ⟨z1,⟨_,hz1⟩,_⟩; rcases (hs2.2.1 gx_2 (o1 rfl)).2 v hvW hvw2 with ⟨x2,⟨_,hx2⟩,_⟩; rcases (hs2.2.1 gy_2 (o2 (o1 rfl))).2 v hvW hvw2 with ⟨y2,⟨_,hy2⟩,_⟩; rcases (hs2.2.1 gz_2 (o2 (o2 rfl))).2 v hvW hvw2 with ⟨z2,⟨_,hz2⟩,_⟩; rcases hprev v hvW his.2.2.1 with ⟨hpx,hpy,hpz⟩; have hxe : x1 = x2 := hpx x1 x2 hx1 hx2; have hye : y1 = y2 := hpy y1 y2 hy1 hy2; have hze : z1 = z2 := hpz z1 z2 hz1 hz2; subst hxe; subst hye; subst hze
   rcases (hs1.2.1 gx_1 (o1 rfl)).2 u huW huw1 with ⟨x1',⟨_,hx1'⟩,_⟩; rcases (hs1.2.1 gy_1 (o2 (o1 rfl))).2 u huW huw1 with ⟨y1',⟨_,hy1'⟩,_⟩; rcases (hs1.2.1 gz_1 (o2 (o2 rfl))).2 u huW huw1 with ⟨z1',⟨_,hz1'⟩,_⟩; rcases (hs2.2.1 gx_2 (o1 rfl)).2 u huW huw2 with ⟨x2',⟨_,hx2'⟩,_⟩; rcases (hs2.2.1 gy_2 (o2 (o1 rfl))).2 u huW huw2 with ⟨y2',⟨_,hy2'⟩,_⟩; rcases (hs2.2.1 gz_2 (o2 (o2 rfl))).2 u huW huw2 with ⟨z2',⟨_,hz2'⟩,_⟩; have hst1 := hs1.2.2.2.1 v u hvW huW huw1 his x1 y1 z1 x1' y1' z1' hx1 hy1 hz1 hx1' hy1' hz1'; have hst2 := hs2.2.2.2.1 v u hvW huW huw2 his x1 y1 z1 x2' y2' z2' hx2 hy2 hz2 hx2' hy2' hz2'; rcases ss_uq hcl.1 hst1 hst2 with ⟨rfl,rfl,rfl⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hne ((hval_uniq w_1 gx_1 u t_1 x1' (hs1.2.1 gx_1 (o1 rfl)).1 (hs1.2.1 gx_1 (o1 rfl)).2 h1 hx1').trans (hval_uniq w_2 gx_2 u t_2 x1' (hs2.2.1 gx_2 (o1 rfl)).1 (hs2.2.1 gx_2 (o1 rfl)).2 h2 hx2').symm)
   · exact hne ((hval_uniq w_1 gy_1 u t_1 y1' (hs1.2.1 gy_1 (o2 (o1 rfl))).1 (hs1.2.1 gy_1 (o2 (o1 rfl))).2 h1 hy1').trans (hval_uniq w_2 gy_2 u t_2 y1' (hs2.2.1 gy_2 (o2 (o1 rfl))).1 (hs2.2.1 gy_2 (o2 (o1 rfl))).2 h2 hy2').symm)
   · exact hne ((hval_uniq w_1 gz_1 u t_1 z1' (hs1.2.1 gz_1 (o2 (o2 rfl))).1 (hs1.2.1 gz_1 (o2 (o2 rfl))).2 h1 hz1').trans (hval_uniq w_2 gz_2 u t_2 z1' (hs2.2.1 gz_2 (o2 (o2 rfl))).1 (hs2.2.1 gz_2 (o2 (o2 rfl))).2 h2 hz2').symm)
 · rcases hs1.2.2.2.2 u huW huw1 hlim with ⟨hlx1,hly1,hlz1⟩; rcases hs2.2.2.2.2 u huW huw2 hlim with ⟨hlx2,hly2,hlz2⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · have ht1L := hmemL w_1 gx_1 u t_1 (hs1.2.1 gx_1 (o1 rfl)).1 h1; have ht2L := hmemL w_2 gx_2 u t_2 (hs2.2.1 gx_2 (o1 rfl)).1 h2
     have h12 : RH E rL t_1 t_2 := (hlx2 t_2 h2).2 t_1 ht1L fun v hvW hvu tv htv2=>by
      have hvw1 := hpoW.2.2.2 v u w_1 hvW huW hs1.1 hvu.1 huw1; rcases (hs1.2.1 gx_1 (o1 rfl)).2 v hvW hvw1 with ⟨tv1,⟨_,htv1⟩,_⟩; rw [← (hprev v hvW hvu).1 tv1 tv htv1 htv2]; exact (hlx1 t_1 h1).1 v hvW hvu tv1 htv1
     have h21 : RH E rL t_2 t_1 := (hlx1 t_1 h1).2 t_2 ht2L fun v hvW hvu tv htv1=>by
      have hvw2 := hpoW.2.2.2 v u w_2 hvW huW hs2.1 hvu.1 huw2; rcases (hs2.2.1 gx_2 (o1 rfl)).2 v hvW hvw2 with ⟨tv2,⟨_,htv2⟩,_⟩; rw [(hprev v hvW hvu).1 tv tv2 htv1 htv2]; exact (hlx2 t_2 h2).1 v hvW hvu tv2 htv2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L h12 h21)
   · have ht1L := hmemL w_1 gy_1 u t_1 (hs1.2.1 gy_1 (o2 (o1 rfl))).1 h1; have ht2L := hmemL w_2 gy_2 u t_2 (hs2.2.1 gy_2 (o2 (o1 rfl))).1 h2
     have h12 : RH E rL t_1 t_2 := (hly2 t_2 h2).2 t_1 ht1L fun v hvW hvu tv htv2=>by
      have hvw1 := hpoW.2.2.2 v u w_1 hvW huW hs1.1 hvu.1 huw1; rcases (hs1.2.1 gy_1 (o2 (o1 rfl))).2 v hvW hvw1 with ⟨tv1,⟨_,htv1⟩,_⟩; rw [← (hprev v hvW hvu).2.1 tv1 tv htv1 htv2]; exact (hly1 t_1 h1).1 v hvW hvu tv1 htv1
     have h21 : RH E rL t_2 t_1 := (hly1 t_1 h1).2 t_2 ht2L fun v hvW hvu tv htv1=>by
      have hvw2 := hpoW.2.2.2 v u w_2 hvW huW hs2.1 hvu.1 huw2; rcases (hs2.2.1 gy_2 (o2 (o1 rfl))).2 v hvW hvw2 with ⟨tv2,⟨_,htv2⟩,_⟩; rw [(hprev v hvW hvu).2.1 tv tv2 htv1 htv2]; exact (hly2 t_2 h2).1 v hvW hvu tv2 htv2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L h12 h21)
   · have ht1L := hmemL w_1 gz_1 u t_1 (hs1.2.1 gz_1 (o2 (o2 rfl))).1 h1; have ht2L := hmemL w_2 gz_2 u t_2 (hs2.2.1 gz_2 (o2 (o2 rfl))).1 h2
     have h12 : RH E rL t_1 t_2 := (hlz2 t_2 h2).2 t_1 ht1L fun v hvW hvu tv htv2=>by
      have hvw1 := hpoW.2.2.2 v u w_1 hvW huW hs1.1 hvu.1 huw1; rcases (hs1.2.1 gz_1 (o2 (o2 rfl))).2 v hvW hvw1 with ⟨tv1,⟨_,htv1⟩,_⟩; rw [← (hprev v hvW hvu).2.2 tv1 tv htv1 htv2]; exact (hlz1 t_1 h1).1 v hvW hvu tv1 htv1
     have h21 : RH E rL t_2 t_1 := (hlz1 t_1 h1).2 t_2 ht2L fun v hvW hvu tv htv1=>by
      have hvw2 := hpoW.2.2.2 v u w_2 hvW huW hs2.1 hvu.1 huw2; rcases (hs2.2.1 gz_2 (o2 (o2 rfl))).2 v hvW hvw2 with ⟨tv2,⟨_,htv2⟩,_⟩; rw [(hprev v hvW hvu).2.2 tv tv2 htv1 htv2]; exact (hlz2 t_2 h2).1 v hvW hvu tv2 htv2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L h12 h21)
lemma ds_an
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {L rL a b c W rW gx gy gz : M}
 (hcl : ICL E L rL)
 (hpoW : IPO E W rW)
 (htotW : ∀ x y : M,E x W->E y W->RH E rW x y\/RH E rW y x)
 (hsp : DS E L rL a b c W rW gx gy gz)
 (hmin_bad : ∀ v : M,E v W → (∃ u : M,E u W/\RH E rW v u ∧ ∃ tv tu : M,((RH E gx v tv/\RH E gx u tu) ∨ (RH E gy v tv/\RH E gy u tu) ∨ (RH E gz v tv/\RH E gz u tu))/\¬ RH E rL tu tv) → ∃ u : M,(E u W/\RH E rW v u ∧ ∃ tv tu : M,((RH E gx v tv/\RH E gx u tu) ∨ (RH E gy v tv/\RH E gy u tu) ∨ (RH E gz v tv/\RH E gz u tu))/\¬ RH E rL tu tv) ∧ ∀ w : M,E w W->RH E rW v w → (∃ tv tw : M,((RH E gx v tv/\RH E gx w tw) ∨ (RH E gy v tv/\RH E gy w tw) ∨ (RH E gz v tv/\RH E gz w tw))/\¬ RH E rL tw tv) → RH E rW u w) :
 ∀ v u : M,E v W->E u W->RH E rW v u →
  (∀ tv tu : M,RH E gx v tv->RH E gx u tu->RH E rL tu tv) ∧
  (∀ tv tu : M,RH E gy v tv->RH E gy u tu->RH E rL tu tv) ∧
  (∀ tv tu : M,RH E gz v tv->RH E gz u tu->RH E rL tu tv) := by
 intro v u hvW huW hvu; by_contra hbad
 have hex : ∃ u' : M,E u' W/\RH E rW v u' ∧
  ∃ tv tu : M,((RH E gx v tv/\RH E gx u' tu) ∨ (RH E gy v tv/\RH E gy u' tu) ∨
   (RH E gz v tv/\RH E gz u' tu))/\¬ RH E rL tu tv := by
  by_cases hx : ∃ tv tu,RH E gx v tv/\RH E gx u tu/\¬ RH E rL tu tv
  · rcases hx with ⟨tv,tu,h1,h2,hn⟩; exact ⟨u,huW,hvu,tv,tu,o1 ⟨h1,h2⟩,hn⟩
  · by_cases hy : ∃ tv tu,RH E gy v tv/\RH E gy u tu/\¬ RH E rL tu tv
    · rcases hy with ⟨tv,tu,h1,h2,hn⟩; exact ⟨u,huW,hvu,tv,tu,o2 (o1 ⟨h1,h2⟩),hn⟩
    · by_cases hz : ∃ tv tu,RH E gz v tv/\RH E gz u tu/\¬ RH E rL tu tv
      · rcases hz with ⟨tv,tu,h1,h2,hn⟩; exact ⟨u,huW,hvu,tv,tu,o2 (o2 ⟨h1,h2⟩),hn⟩
      · push Not at hx hy hz; exact (hbad ⟨hx,hy,hz⟩).elim
 rcases hmin_bad v hvW hex with ⟨w,⟨hwW,hvw,tv,tw,hcases,hnot⟩,hleast⟩
 by_cases heq : w = v
 · subst heq; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · have := rh_uq hwe hsp.1 h1 h2; subst this; exact hnot (hcl.1.2.1 tv (rh_cod hwe hsp.1 h1).2)
   · have := rh_uq hwe hsp.2.1 h1 h2; subst this; exact hnot (hcl.1.2.1 tv (rh_cod hwe hsp.2.1 h1).2)
   · have := rh_uq hwe hsp.2.2.1 h1 h2; subst this; exact hnot (hcl.1.2.1 tv (rh_cod hwe hsp.2.2.1 h1).2)
 · have hvw_st : RS E rW v w := ⟨hvw,fun h=>heq h.symm⟩; rcases o_tri hpoW htotW hwW with h0 | ⟨p,hpW,his⟩ | hlim
   · exact heq (hpoW.2.2.1 w v hwW hvW (h0.2 v hvW) hvw)
   · have hvp : RH E rW v p := by
      rcases htotW v p hvW hpW with h | h
      · exact h
      · by_cases hpv : p = v
        · rw [hpv]; exact hpoW.2.1 v hvW
        · have hwp := his.2.2.2 v hvW ⟨h,hpv⟩; exact (heq (hpoW.2.2.1 w v hwW hvW hwp hvw)).elim
     have hok : ∀ s_1 s_2,
      (RH E gx v s_1->RH E gx p s_2->RH E rL s_2 s_1) ∧
      (RH E gy v s_1->RH E gy p s_2->RH E rL s_2 s_1) ∧
      (RH E gz v s_1->RH E gz p s_2->RH E rL s_2 s_1) := by
      intro s_1 s_2
      have hnotp : ¬ ∃ a_1 a_2,((RH E gx v a_1/\RH E gx p a_2) ∨ (RH E gy v a_1/\RH E gy p a_2) ∨
       (RH E gz v a_1/\RH E gz p a_2))/\¬ RH E rL a_2 a_1 := by
       intro hbp; exact his.2.2.1.2 (hpoW.2.2.1 p w hpW hwW his.2.2.1.1 (hleast p hpW hvp hbp))
      exact ⟨fun h1 h2=>by_contra fun hn=>hnotp ⟨s_1,s_2,o1 ⟨h1,h2⟩,hn⟩, fun h1 h2=>by_contra fun hn=>hnotp ⟨s_1,s_2,o2 (o1 ⟨h1,h2⟩),hn⟩, fun h1 h2=>by_contra fun hn=>hnotp ⟨s_1,s_2,o2 (o2 ⟨h1,h2⟩),hn⟩⟩
     rcases hsp.1.2 p hpW with ⟨xp,⟨hxpL,hxp⟩,_⟩; rcases hsp.2.1.2 p hpW with ⟨yp,⟨hypL,hyp⟩,_⟩; rcases hsp.2.2.1.2 p hpW with ⟨zp,⟨hzpL,hzp⟩,_⟩; rcases hsp.1.2 w hwW with ⟨xw,⟨hxwL,hxw⟩,_⟩; rcases hsp.2.1.2 w hwW with ⟨yw,⟨hywL,hyw⟩,_⟩; rcases hsp.2.2.1.2 w hwW with ⟨zw,⟨hzwL,hzw⟩,_⟩; have hst := hsp.2.2.2.2.1 p w hpW hwW his xp yp zp xw yw zw hxp hyp hzp hxw hyw hzw; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
     · have htw : tw = xw := rh_uq hwe hsp.1 h2 hxw; subst htw; have h1' := (hok tv xp).1 h1 hxp; rcases hst.1 with ⟨_,_,hm⟩; exact hnot (hcl.1.2.2.2 tw xp tv hxwL hxpL (rh_cod hwe hsp.1 h1).2 hm.2.1 h1')
     · have htw : tw = yw := rh_uq hwe hsp.2.1 h2 hyw; subst htw; have h1' := (hok tv yp).2.1 h1 hyp; rcases hst.2.1 with ⟨_,_,hm⟩; exact hnot (hcl.1.2.2.2 tw yp tv hywL hypL (rh_cod hwe hsp.2.1 h1).2 hm.2.1 h1')
     · have htw : tw = zw := rh_uq hwe hsp.2.2.1 h2 hzw; subst htw; have h1' := (hok tv zp).2.2 h1 hzp; rcases hst.2.2 with ⟨_,_,hm⟩; exact hnot (hcl.1.2.2.2 tw zp tv hzwL hzpL (rh_cod hwe hsp.2.2.1 h1).2 hm.2.1 h1')
   · rcases hsp.2.2.2.2.2 w hwW hlim with ⟨hlx,hly,hlz⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact hnot ((hlx tw h2).1 v hvW hvw_st tv h1)
     · exact hnot ((hly tw h2).1 v hvW hvw_st tv h1)
     · exact hnot ((hlz tw h2).1 v hvW hvw_st tv h1)
lemma hom_se
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 (hupair : ∀ x y : M,∃ s : M,∀ z : M,E z s↔z = x\/z = y)
 {L rL a b c W rW K rK F gx gy gz : M}
 (hclL : ICL E L rL)
 (hclK : ICL E K rK)
 (hpoW : IPO E W rW)
 (htotW : ∀ x y : M,E x W->E y W->RH E rW x y\/RH E rW y x)
 (e : SE {w : M // E w W} ≃ {x : M // E x K})
 (hord : ∀ x y : SE {w : M // E w W}, RH E rK (e x).1 (e y).1 ↔ sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1) x y)
 (hhom : IsCompleteLatticeHom E L rL K rK F)
 (hsp : DS E L rL a b c W rW gx gy gz)
 (hinit : ∀ w_0 : M,∀ hw_0 : E w_0 W,ILe E W rW w_0 → RH E F a (e (.pure 0 ⟨w_0,hw_0⟩)).1 ∧ RH E F b (e (.pure 1 ⟨w_0,hw_0⟩)).1 ∧ RH E F c (e (.pure 2 ⟨w_0,hw_0⟩)).1)
 (hlim_set : ∀ (u : M) (hu : E u W),IL E W rW u → ∀ (f : M) (cIdx : Fin 3), (f = gx/\cIdx = 0\/f = gy/\cIdx = 1\/f = gz/\cIdx = 2) → (∀ v : M,∀ hv : E v W,RS E rW v u → ∀ tv : M,RH E f v tv->RH E F tv (e (.pure cIdx ⟨v,hv⟩)).1) → ∃ A : M,IS E A L ∧ (∀ v : M,E v W->RS E rW v u → ∀ tv : M,RH E f v tv->E tv A) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u → ∀ tv : M,RH E f v tv->RH E rL s tv) → ∀ z : M,E z A->RH E rL s z) ∧ (∀ z : M,E z A->∀ fz : M,RH E F z fz → RH E rK (e (.pure cIdx ⟨u,hu⟩)).1 fz))
 (hmin_bad : (∃ w : M,∃ hw : E w W, (∃ tx : M,RH E gx w tx/\¬ RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∨ (∃ ty : M,RH E gy w ty/\¬ RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∨ (∃ tz : M,RH E gz w tz/\¬ RH E F tz (e (.pure 2 ⟨w,hw⟩)).1)) → ∃ w : M,∃ hw : E w W, ((∃ tx : M,RH E gx w tx/\¬ RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∨ (∃ ty : M,RH E gy w ty/\¬ RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∨ (∃ tz : M,RH E gz w tz/\¬ RH E F tz (e (.pure 2 ⟨w,hw⟩)).1)) ∧ ∀ v : M,∀ hv : E v W, ((∃ tx : M,RH E gx v tx/\¬ RH E F tx (e (.pure 0 ⟨v,hv⟩)).1) ∨ (∃ ty : M,RH E gy v ty/\¬ RH E F ty (e (.pure 1 ⟨v,hv⟩)).1) ∨
  (∃ tz : M,RH E gz v tz/\¬ RH E F tz (e (.pure 2 ⟨v,hv⟩)).1)) →
  RH E rW w v) :
 ∀ (w : M) (hw : E w W),
  (∀ tx : M,RH E gx w tx->RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∧
  (∀ ty : M,RH E gy w ty->RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∧
  (∀ tz : M,RH E gz w tz->RH E F tz (e (.pure 2 ⟨w,hw⟩)).1) := by
 let leW : {w : M // E w W}->{w : M // E w W}->Prop := fun a b=>RH E rW a.1 b.1; have hrefl : ∀ w,leW w w := fun w=>hpoW.2.1 w.1 w.2
 have hanti : ∀ a b,leW a b->leW b a->a = b := fun a b h1 h2 =>
  Subtype.ext (hpoW.2.2.1 a.1 b.1 a.2 b.2 h1 h2)
 have htrans : ∀ a b c,leW a b->leW b c->leW a c := fun a b c h1 h2 =>
  hpoW.2.2.2 a.1 b.1 c.1 a.2 b.2 c.2 h1 h2
 have htotal : ∀ a b,leW a b\/leW b a := fun a b=>htotW a.1 b.1 a.2 b.2; by_contra hbad
 have hex : ∃ w : M,∃ hw : E w W,
  (∃ tx : M,RH E gx w tx/\¬ RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∨
  (∃ ty : M,RH E gy w ty/\¬ RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∨
  (∃ tz : M,RH E gz w tz/\¬ RH E F tz (e (.pure 2 ⟨w,hw⟩)).1) := by
  by_contra hno; apply hbad
  intro w hw; exact ⟨fun tx htx=>by_contra fun hn=>hno ⟨w,hw,o1 ⟨tx,htx,hn⟩⟩, fun ty hty=>by_contra fun hn=>hno ⟨w,hw,o2 (o1 ⟨ty,hty,hn⟩)⟩, fun tz htz=>by_contra fun hn=>hno ⟨w,hw,o2 (o2 ⟨tz,htz,hn⟩)⟩⟩
 rcases hmin_bad hex with ⟨u,huW,hcases,hleast⟩
 have hprev : ∀ (v : M) (hv : E v W),RS E rW v u →
  (∀ tx,RH E gx v tx->RH E F tx (e (.pure 0 ⟨v,hv⟩)).1) ∧
  (∀ ty,RH E gy v ty->RH E F ty (e (.pure 1 ⟨v,hv⟩)).1) ∧
  (∀ tz,RH E gz v tz->RH E F tz (e (.pure 2 ⟨v,hv⟩)).1) := by
  intro v hv hvu
  have hnot : ¬ ((∃ tx,RH E gx v tx/\¬ RH E F tx (e (.pure 0 ⟨v,hv⟩)).1) ∨ (∃ ty,RH E gy v ty/\¬ RH E F ty (e (.pure 1 ⟨v,hv⟩)).1) ∨
   (∃ tz,RH E gz v tz/\¬ RH E F tz (e (.pure 2 ⟨v,hv⟩)).1)) := by
   intro hb; exact hvu.2 (hpoW.2.2.1 v u hv huW hvu.1 (hleast v hv hb))
  exact ⟨fun tx htx=>by_contra fun hn=>hnot (o1 ⟨tx,htx,hn⟩), fun ty hty=>by_contra fun hn=>hnot (o2 (o1 ⟨ty,hty,hn⟩)), fun tz htz=>by_contra fun hn=>hnot (o2 (o2 ⟨tz,htz,hn⟩))⟩
 have hstep_ok : ∀ (v : M) (hv : E v W),IM E W rW v u →
  ∀ (c0 c1 c2 : Fin 3),c1 ≠ c2->c0 ≠ c1->c0 ≠ c2 →
  ∀ (x y z x' : M),E x L->E y L->E z L →
  RH E F x (e (.pure c0 ⟨v,hv⟩)).1 →
  RH E F y (e (.pure c1 ⟨v,hv⟩)).1 →
  RH E F z (e (.pure c2 ⟨v,hv⟩)).1 →
  (∃ j : M,IJ E L rL y z j/\IMe E L rL x j x') →
  RH E F x' (e (.pure c0 ⟨u,huW⟩)).1 := by
  intro v hv his c0 c1 c2 h12 h01 h02 x y z x' hxL hyL hzL hFx hFy hFz ⟨j,hj,hm⟩; rcases hhom.1.2 j hj.1 with ⟨fj,⟨hfjK,hFj⟩,_⟩; rcases hhom.1.2 x' hm.1 with ⟨fx',⟨hfx'K,hFx'⟩,_⟩; have hFj_join := hom_j hwe hhom (hupair y z) hyL hzL hj hFy hFz hFj; let s : Fin 3->Bool := fun c=>decide (c = c1\/c = c2); have hbox_join := spiral_join_pure_ne hrefl hanti c1 c2 h12 ⟨v,hv⟩
  have hfj_eq : fj = (e (.box ⟨v,hv⟩ s)).1 := by
   have h1 : RH E rK (e (.box ⟨v,hv⟩ s)).1 fj := by
    have hle1 : sLe leW (.pure c1 ⟨v,hv⟩) (e.symm ⟨fj,hfjK⟩) := by
     have := (hord (.pure c1 ⟨v,hv⟩) (e.symm ⟨fj,hfjK⟩)).mp (by simpa using hFj_join.1); exact this
    have hle2 : sLe leW (.pure c2 ⟨v,hv⟩) (e.symm ⟨fj,hfjK⟩) := by
     have := (hord (.pure c2 ⟨v,hv⟩) (e.symm ⟨fj,hfjK⟩)).mp (by simpa using hFj_join.2.1); exact this
    have := hbox_join.2.2 (e.symm ⟨fj,hfjK⟩) hle1 hle2; have h := (hord (.box ⟨v,hv⟩ s) (e.symm ⟨fj,hfjK⟩)).mpr this
    simpa using h
   have h2 : RH E rK fj (e (.box ⟨v,hv⟩ s)).1 := hFj_join.2.2 (e (.box ⟨v,hv⟩ s)).1 (e (.box ⟨v,hv⟩ s)).2
    ((hord _ _).mpr hbox_join.1) ((hord _ _).mpr hbox_join.2.1)
   exact hclK.1.2.2.1 fj (e (.box ⟨v,hv⟩ s)).1 hfjK (e (.box ⟨v,hv⟩ s)).2 h2 h1
  rw [hfj_eq] at hFj; have hFx'_meet := hom_m hwe hhom (hupair x j) hxL hj.1 hm hFx hFj hFx'
  have hsc0 : s c0 = false := by simp [s,h01,h02]
  have hmeet_sp := spiral_meet_pure_box_succ hrefl hanti htrans htotal c0 ⟨v,hv⟩ ⟨u,huW⟩
   his.2.2.1.1 (fun h=>his.2.2.1.2 (congrArg Subtype.val h))
   (fun w' hle hne=>his.2.2.2 w'.1 w'.2 ⟨hle,fun h=>hne (Subtype.ext h.symm)⟩) s hsc0
  have hfx'_eq : fx' = (e (.pure c0 ⟨u,huW⟩)).1 := by
   have h1 : RH E rK fx' (e (.pure c0 ⟨u,huW⟩)).1 := by
    have hle1 : sLe leW (e.symm ⟨fx',hfx'K⟩) (.pure c0 ⟨v,hv⟩) :=
     (hord (e.symm ⟨fx',hfx'K⟩) (.pure c0 ⟨v,hv⟩)).mp (by simpa using hFx'_meet.1)
    have hle2 : sLe leW (e.symm ⟨fx',hfx'K⟩) (.box ⟨v,hv⟩ s) :=
     (hord (e.symm ⟨fx',hfx'K⟩) (.box ⟨v,hv⟩ s)).mp (by simpa using hFx'_meet.2.1)
    have := hmeet_sp.2.2 (e.symm ⟨fx',hfx'K⟩) hle1 hle2
    simpa using (hord (e.symm ⟨fx',hfx'K⟩) (.pure c0 ⟨u,huW⟩)).mpr this
   have h2 : RH E rK (e (.pure c0 ⟨u,huW⟩)).1 fx' := hFx'_meet.2.2 (e (.pure c0 ⟨u,huW⟩)).1 (e (.pure c0 ⟨u,huW⟩)).2
    ((hord _ _).mpr hmeet_sp.1) ((hord _ _).mpr hmeet_sp.2.1)
   exact hclK.1.2.2.1 fx' (e (.pure c0 ⟨u,huW⟩)).1 hfx'K (e (.pure c0 ⟨u,huW⟩)).2 h1 h2
  rw [← hfx'_eq]; exact hFx'
 rcases o_tri hpoW htotW huW with h0 | ⟨v,hvW,his⟩ | hlim
 · rcases hsp.2.2.2.1 u h0 with ⟨ha,hb,hc⟩; rcases hinit u huW h0 with ⟨hFa,hFb,hFc⟩; rcases hcases with ⟨tx,htx,hn⟩ | ⟨ty,hty,hn⟩ | ⟨tz,htz,hn⟩
   · rw [rh_uq hwe hsp.1 htx ha] at hn; exact hn hFa
   · rw [rh_uq hwe hsp.2.1 hty hb] at hn; exact hn hFb
   · rw [rh_uq hwe hsp.2.2.1 htz hc] at hn; exact hn hFc
 · rcases hsp.1.2 v hvW with ⟨xv,⟨hxvL,hxv⟩,_⟩; rcases hsp.2.1.2 v hvW with ⟨yv,⟨hyvL,hyv⟩,_⟩; rcases hsp.2.2.1.2 v hvW with ⟨zv,⟨hzvL,hzv⟩,_⟩; rcases hsp.1.2 u huW with ⟨xu,⟨_,hxu⟩,_⟩; rcases hsp.2.1.2 u huW with ⟨yu,⟨_,hyu⟩,_⟩; rcases hsp.2.2.1.2 u huW with ⟨zu,⟨_,hzu⟩,_⟩; rcases hprev v hvW his.2.2.1 with ⟨hFx,hFy,hFz⟩; have hst := hsp.2.2.2.2.1 v u hvW huW his xv yv zv xu yu zu hxv hyv hzv hxu hyu hzu; rcases hcases with ⟨tx,htx,hn⟩ | ⟨ty,hty,hn⟩ | ⟨tz,htz,hn⟩
   · rw [rh_uq hwe hsp.1 htx hxu] at hn
     exact hn (hstep_ok v hvW his 0 1 2 (by decide) (by decide) (by decide) xv yv zv xu
      hxvL hyvL hzvL (hFx xv hxv) (hFy yv hyv) (hFz zv hzv) hst.1)
   · rw [rh_uq hwe hsp.2.1 hty hyu] at hn
     exact hn (hstep_ok v hvW his 1 2 0 (by decide) (by decide) (by decide) yv zv xv yu
      hyvL hzvL hxvL (hFy yv hyv) (hFz zv hzv) (hFx xv hxv) hst.2.1)
   · rw [rh_uq hwe hsp.2.2.1 htz hzu] at hn
     exact hn (hstep_ok v hvW his 2 0 1 (by decide) (by decide) (by decide) zv xv yv zu
      hzvL hxvL hyvL (hFz zv hzv) (hFx xv hxv) (hFy yv hyv) hst.2.2)
 ·
  have hlim_ok : ∀ (f : M) (cIdx : Fin 3),
   (f = gx/\cIdx = 0\/f = gy/\cIdx = 1\/f = gz/\cIdx = 2) →
   IsFunction E W L f →
   (∀ v : M,∀ hv : E v W,RS E rW v u → ∀ tv : M,RH E f v tv->RH E F tv (e (.pure cIdx ⟨v,hv⟩)).1) →
   ∀ tu : M,RH E f u tu →
   ((∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E f v tv->RH E rL tu tv) ∧ (∀ s : M,E s L → (∀ v : M,E v W->RS E rW v u->∀ tv : M,RH E f v tv->RH E rL s tv) → RH E rL s tu)) →
   RH E F tu (e (.pure cIdx ⟨u,huW⟩)).1 := by
   intro f cIdx hfc hf hprev_f tu htu hglb_u; have htuL : E tu L := (rh_cod hwe hf htu).2; rcases hhom.1.2 tu htuL with ⟨ftu,⟨hftuK,hFtu⟩,_⟩; rcases hlim_set u huW hlim f cIdx hfc hprev_f with ⟨A,hAL,hAin,hAlb,hAF⟩
   have hglbA : IsGlb E L rL A tu :=
    ⟨htuL,hAlb tu htuL hglb_u.1,fun s hsL hsb =>
     hglb_u.2 s hsL fun v hvW hvu tv htv=>hsb tv (hAin v hvW hvu tv htv)⟩
   rcases hhom.2.2 A tu hAL hglbA ftu hFtu with ⟨hlbK,hgrK⟩; have h1 : RH E rK (e (.pure cIdx ⟨u,huW⟩)).1 ftu := hgrK (e (.pure cIdx ⟨u,huW⟩)).1 (e (.pure cIdx ⟨u,huW⟩)).2 fun z hzA fz hFz=>hAF z hzA fz hFz
   have h2 : RH E rK ftu (e (.pure cIdx ⟨u,huW⟩)).1 := by
    have hlim_sp := spiral_glb_pure_limit hrefl hanti htotal cIdx ⟨u,huW⟩
     (let ⟨v,hvW,hvu⟩ := hlim.2.1; ⟨⟨v,hvW⟩,hvu.1,fun h=>hvu.2 (congrArg Subtype.val h)⟩)
     (fun v hvu hne=>by
      have hst : RS E rW v.1 u := ⟨hvu,fun h=>hne (Subtype.ext h)⟩; have hnot_imm := hlim.2.2 v.1 v.2 hst
      unfold IM at hnot_imm
      push_neg at hnot_imm
      rcases hnot_imm v.2 huW hst with ⟨w',hw'W,hvw',hnot_uw'⟩
      have hw'u : RS E rW w' u := by
       rcases htotW w' u hw'W huW with h | h
       · exact ⟨h,fun heq=>hnot_uw' (heq ▸ hpoW.2.1 u huW)⟩
       · exact (hnot_uw' h).elim
      exact ⟨⟨w',hw'W⟩,hvw'.1,fun h=>hvw'.2 (congrArg Subtype.val h), hw'u.1,fun h=>hw'u.2 (congrArg Subtype.val h)⟩)
    have hle_sp : sLe leW (e.symm ⟨ftu,hftuK⟩) (.pure cIdx ⟨u,huW⟩) := by
     refine hlim_sp.2 (e.symm ⟨ftu,hftuK⟩) fun v hvu hne=>?_; have hst : RS E rW v.1 u := ⟨hvu,fun h=>hne (Subtype.ext h)⟩; rcases hf.2 v.1 v.2 with ⟨tv,⟨_,htv⟩,_⟩; have h1' := hlbK tv (hAin v.1 v.2 hst tv htv) (e (.pure cIdx v)).1 (hprev_f v.1 v.2 hst tv htv); exact (hord (e.symm ⟨ftu,hftuK⟩) (.pure cIdx v)).mp (by simpa using h1')
    simpa using (hord (e.symm ⟨ftu,hftuK⟩) (.pure cIdx ⟨u,huW⟩)).mpr hle_sp
   have hEq : ftu = (e (.pure cIdx ⟨u,huW⟩)).1 := hclK.1.2.2.1 ftu (e (.pure cIdx ⟨u,huW⟩)).1 hftuK (e (.pure cIdx ⟨u,huW⟩)).2 h2 h1; rw [← hEq]; exact hFtu
  rcases hsp.2.2.2.2.2 u huW hlim with ⟨hlx,hly,hlz⟩; rcases hcases with ⟨tx,htx,hn⟩ | ⟨ty,hty,hn⟩ | ⟨tz,htz,hn⟩
  · exact hn (hlim_ok gx 0 (o1 ⟨rfl,rfl⟩) hsp.1 (fun v hv hvu=>(hprev v hv hvu).1) tx htx (hlx tx htx))
  · exact hn (hlim_ok gy 1 (o2 (o1 ⟨rfl,rfl⟩)) hsp.2.1 (fun v hv hvu=>(hprev v hv hvu).2.1) ty hty (hly ty hty))
  · exact hn (hlim_ok gz 2 (o2 (o2 ⟨rfl,rfl⟩)) hsp.2.2.1 (fun v hv hvu=>(hprev v hv hvu).2.2) tz htz (hlz tz htz))
end CommonSetTheory
section NFUProof
variable {M : Type u} {E : M->M->Prop}
lemma SP.rs {n : ℕ} {τ : Fin n->ℤ} (r i j : Fin n)
 (hij : τ i = τ j) (hir : τ i + 3 = τ r) :
 SP E τ (fun ρ=>RS E (ρ r) (ρ i) (ρ j)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.rh r i j hij hir) (SP.not (SP.eq i j hij)))
lemma SP.ile {n : ℕ} {τ : Fin n->ℤ} (w r x : Fin n)
 (hxw : τ x + 1 = τ w) (hxr : τ x + 3 = τ r) :
 SP E τ (fun ρ=>ILe E (ρ w) (ρ r) (ρ x)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.ma x w hxw) (SP.all (τ x)
   (SP.imp (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
    (SP.rh r.succ x.succ 0
     (by simp only [cz,cs])
     (by simp only [cz,cs]; omega)))))
lemma SP.iim {n : ℕ} {τ : Fin n->ℤ} (w r x y : Fin n)
 (hxy : τ x = τ y) (hxw : τ x + 1 = τ w) (hxr : τ x + 3 = τ r) :
 SP E τ (fun ρ=>IM E (ρ w) (ρ r) (ρ x) (ρ y)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.ma x w hxw)
   (SP.and (SP.ma y w (by omega))
    (SP.and (SP.rs r x y hxy hxr) (SP.all (τ x)
     (SP.imp (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
      (SP.imp (SP.rs r.succ x.succ 0
       (by simp only [cz,cs])
       (by simp only [cz,cs]; omega))
       (SP.rh r.succ y.succ 0
        (by simp only [cz,cs]; omega)
        (by simp only [cz,cs]; omega))))))))
lemma SP.il {n : ℕ} {τ : Fin n->ℤ} (w r x : Fin n)
 (hxw : τ x + 1 = τ w) (hxr : τ x + 3 = τ r) :
 SP E τ (fun ρ=>IL E (ρ w) (ρ r) (ρ x)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.ma x w hxw) (SP.and (SP.ex (τ x) (SP.and
   (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
   (SP.rs r.succ 0 x.succ
    (by simp only [cz,cs])
    (by simp only [cz,cs]; omega))))
   (SP.all (τ x)
    (SP.imp (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
     (SP.imp (SP.rs r.succ 0 x.succ
      (by simp only [cz,cs])
      (by simp only [cz,cs]; omega))
      (SP.not (SP.iim w.succ r.succ 0 x.succ
       (by simp only [cz,cs])
       (by simp only [cz,cs]; omega)
       (by simp only [cz,cs]; omega))))))))
lemma SP.isPartialOrder {n : ℕ} {τ : Fin n->ℤ} (w r : Fin n)
 (hwr : τ w + 2 = τ r) :
 SP E τ (fun ρ=>IPO E (ρ w) (ρ r)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.all (τ w + 1)
   (SP.imp (SP.ma 0 r.succ (by simp only [cz,cs]; omega))
    (SP.ex (τ w - 1) (SP.ex (τ w - 1) (SP.and
     (SP.ma (fs 0) w.succ.succ.succ (by simp only [cz,cs]; omega))
     (SP.and
      (SP.ma 0 w.succ.succ.succ (by simp only [cz,cs]; omega))
      (SP.ip (fs 0) 0 (f2 0)
       (by simp only [cz,cs])
       (by simp only [cz,cs]; omega))))))))
   (SP.and (SP.all (τ w - 1)
    (SP.imp (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
     (SP.rh r.succ 0 0 (by simp only [cz]) (by simp only [cz,cs]; omega))))
    (SP.and (SP.all (τ w - 1) (SP.all (τ w - 1)
     (SP.imp (SP.ma (fs 0) w.succ.succ (by simp only [cz,cs]; omega))
      (SP.imp (SP.ma 0 w.succ.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.rh r.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
        (SP.imp (SP.rh r.succ.succ 0 (fs 0) (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
         (SP.eq (fs 0) 0 (by simp only [cz,cs]))))))))
     (SP.all (τ w - 1) (SP.all (τ w - 1) (SP.all (τ w - 1)
      (SP.imp (SP.ma (f2 0) w.succ.succ.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.ma (fs 0) w.succ.succ.succ (by simp only [cz,cs]; omega))
        (SP.imp (SP.ma 0 w.succ.succ.succ (by simp only [cz,cs]; omega))
         (SP.imp (SP.rh r.succ.succ.succ (f2 0) (fs 0) (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
          (SP.imp (SP.rh r.succ.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
           (SP.rh r.succ.succ.succ (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))))))))))))
lemma SP.iwo {n : ℕ} {τ : Fin n->ℤ} (w r : Fin n)
 (hwr : τ w + 2 = τ r) :
 SP E τ (fun ρ=>IWO E (ρ w) (ρ r)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.isPartialOrder w r hwr) (SP.and (SP.all (τ w - 1) (SP.all (τ w - 1)
   (SP.imp (SP.ma (fs 0) w.succ.succ (by simp only [cz,cs]; omega))
    (SP.imp (SP.ma 0 w.succ.succ (by simp only [cz,cs]; omega))
     (SP.or
      (SP.rh r.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
      (SP.rh r.succ.succ 0 (fs 0) (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))))))
   (SP.all (τ w)
    (SP.imp (SP.isSubset 0 w.succ (by simp only [cz,cs]))
     (SP.imp
      (SP.ex (τ w - 1) (SP.ma 0 (fs 0) (by simp only [cz,cs]; omega)))
      (SP.ex (τ w - 1) (SP.and
       (SP.ma 0 (fs 0) (by simp only [cz,cs]; omega))
       (SP.all (τ w - 1)
        (SP.imp (SP.ma 0 (f2 0) (by simp only [cz,cs]; omega))
         (SP.rh r.succ.succ.succ (fs 0) 0
          (by simp only [cz,cs])
          (by simp only [cz,cs]; omega)))))))))))
lemma SP.ij {n : ℕ} {τ : Fin n->ℤ} (l r x y u : Fin n)
 (hxy : τ x = τ y) (hxu : τ x = τ u) (hxl : τ x + 1 = τ l) (hxr : τ x + 3 = τ r) :
 SP E τ (fun ρ=>IJ E (ρ l) (ρ r) (ρ x) (ρ y) (ρ u)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.ma u l (by omega))
   (SP.and (SP.rh r x u hxu hxr)
    (SP.and (SP.rh r y u (by omega) (by omega))
     (SP.all (τ x)
      (SP.imp (SP.ma 0 l.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.rh r.succ x.succ 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
        (SP.imp (SP.rh r.succ y.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.rh r.succ u.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega)))))))))
lemma SP.ime {n : ℕ} {τ : Fin n->ℤ} (l r x y u : Fin n)
 (hxy : τ x = τ y) (hxu : τ x = τ u) (hxl : τ x + 1 = τ l) (hxr : τ x + 3 = τ r) :
 SP E τ (fun ρ=>IMe E (ρ l) (ρ r) (ρ x) (ρ y) (ρ u)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.ma u l (by omega))
   (SP.and (SP.rh r u x (by omega) (by omega))
    (SP.and (SP.rh r u y (by omega) (by omega))
     (SP.all (τ x)
      (SP.imp (SP.ma 0 l.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.rh r.succ 0 x.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
        (SP.imp (SP.rh r.succ 0 y.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.rh r.succ 0 u.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega)))))))))
lemma SP.iss {n : ℕ} {τ : Fin n->ℤ} (l r x y z x' y' z' : Fin n)
 (hxy : τ x = τ y) (hxz : τ x = τ z) (hxx' : τ x = τ x') (hxy' : τ x = τ y') (hxz' : τ x = τ z')
 (hxl : τ x + 1 = τ l) (hxr : τ x + 3 = τ r) :
 SP E τ (fun ρ=>SS E (ρ l) (ρ r) (ρ x) (ρ y) (ρ z) (ρ x') (ρ y') (ρ z')) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.and (SP.ex (τ x) (SP.and
   (SP.ij l.succ r.succ y.succ z.succ 0 (by simp only [cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega))
   (SP.ime l.succ r.succ x.succ 0 x'.succ (by simp only [cz,cs]) (by simp only [cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega))))
   (SP.and (SP.ex (τ x) (SP.and
    (SP.ij l.succ r.succ z.succ x.succ 0 (by simp only [cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega))
    (SP.ime l.succ r.succ y.succ 0 y'.succ (by simp only [cz,cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega))))
    (SP.ex (τ x) (SP.and
     (SP.ij l.succ r.succ x.succ y.succ 0 (by simp only [cs]; omega) (by simp only [cz,cs]) (by simp only [cs]; omega) (by simp only [cs]; omega))
     (SP.ime l.succ r.succ z.succ 0 z'.succ (by simp only [cz,cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega) (by simp only [cs]; omega))))))
lemma SP.limitGlbClause {n : ℕ} {τ : Fin n->ℤ} (l rl w rw f u : Fin n)
 (ht : τ u + 1 = τ w) (hl : τ u + 1 = τ l) (hrw : τ u + 3 = τ rw)
 (hrl : τ u + 3 = τ rl) (hf : τ u + 3 = τ f) :
 SP E τ (fun ρ =>
  ∀ t : M,RH E (ρ f) (ρ u) t →
   (∀ v : M,E v (ρ w)->RS E (ρ rw) v (ρ u) → ∀ tv : M,RH E (ρ f) v tv->RH E (ρ rl) t tv) ∧
   (∀ s : M,E s (ρ l) → (∀ v : M,E v (ρ w)->RS E (ρ rw) v (ρ u) → ∀ tv : M,RH E (ρ f) v tv->RH E (ρ rl) s tv) → RH E (ρ rl) s t)) :=
 SP.congr (fun _=>Iff.rfl)
  (SP.all (τ u)
   (SP.imp (SP.rh f.succ u.succ 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
    (SP.and (SP.all (τ u)
     (SP.imp (SP.ma 0 w.succ.succ (by simp only [cz,cs]; omega))
      (SP.imp (SP.rs rw.succ.succ 0 u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
       (SP.all (τ u)
        (SP.imp (SP.rh f.succ.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
         (SP.rh rl.succ.succ.succ (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))))))
     (SP.all (τ u)
      (SP.imp (SP.ma 0 l.succ.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.all (τ u)
        (SP.imp (SP.ma 0 w.succ.succ.succ (by simp only [cz,cs]; omega))
         (SP.imp (SP.rs rw.succ.succ.succ 0 u.succ.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
          (SP.all (τ u)
           (SP.imp (SP.rh f.succ.succ.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
            (SP.rh rl.succ.succ.succ.succ (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))))))
        (SP.rh rl.succ.succ 0 (fs 0) (by simp only [cz,cs]) (by simp only [cz,cs]; omega))))))))
lemma SP.idsu {n : ℕ} {τ : Fin n->ℤ}
 (l rl a b c w rw w0 gx gy gz : Fin n)
 (ht0 : τ a = τ b/\τ a = τ c/\τ a = τ w0)
 (ht1 : τ a + 1 = τ l/\τ a + 1 = τ w)
 (ht3 : τ a + 3 = τ rl/\τ a + 3 = τ rw/\τ a + 3 = τ gx/\τ a + 3 = τ gy/\τ a + 3 = τ gz) :
 SP E τ (fun ρ =>
  DSU E (ρ l) (ρ rl) (ρ a) (ρ b) (ρ c) (ρ w) (ρ rw) (ρ w0) (ρ gx) (ρ gy) (ρ gz)) := by
 unfold DSU
 exact SP.and (SP.ma w0 w (by omega))
  (SP.and (SP.all (τ a + 3) (SP.imp
   (SP.or (SP.eq 0 gx.succ (by simp only [cz,cs]; omega))
    (SP.or (SP.eq 0 gy.succ (by simp only [cz,cs]; omega))
     (SP.eq 0 gz.succ (by simp only [cz,cs]; omega))))
   (SP.and (SP.all (τ a + 2)
    (SP.imp (SP.ma 0 (fs 0) (by simp only [cz,cs]; omega))
     (SP.ex (τ a) (SP.ex (τ a)
      (SP.and (SP.ma (fs 0) w.succ.succ.succ.succ (by simp only [cz,cs]; omega))
       (SP.and (SP.rh rw.succ.succ.succ.succ (fs 0) w0.succ.succ.succ.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.and (SP.ma 0 l.succ.succ.succ.succ (by simp only [cz,cs]; omega))
         (SP.ip (fs 0) 0 (f2 0) (by simp only [cz,cs]) (by simp only [cz,cs])))))))))
    (SP.all (τ a)
     (SP.imp (SP.ma 0 w.succ.succ (by simp only [cz,cs]; omega))
      (SP.imp (SP.rh rw.succ.succ 0 w0.succ.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
       (SP.ex (τ a) (SP.and
        (SP.and (SP.ma 0 l.succ.succ.succ (by simp only [cz,cs]; omega))
         (SP.rh (f2 0) (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs])))
        (SP.all (τ a) (SP.imp
         (SP.and (SP.ma 0 l.succ.succ.succ.succ (by simp only [cz,cs]; omega))
          (SP.rh (f3 0) (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs])))
         (SP.eq 0 (fs 0) (by simp only [cz,cs]))))))))))))
   (SP.and (SP.all (τ a)
    (SP.imp (SP.ile w.succ rw.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
     (SP.and (SP.rh gx.succ 0 a.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
      (SP.and (SP.rh gy.succ 0 b.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
       (SP.rh gz.succ 0 c.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))))))
    (SP.and (let i_z' : Fin (n + 8) := 0
     let i_y' : Fin (n + 8) := fs 0; let i_x' : Fin (n + 8) := f2 0; let i_z  : Fin (n + 8) := f3 0; let i_y  : Fin (n + 8) := f4 0; let i_x  : Fin (n + 8) := f5 0; let i_u' : Fin (n + 8) := f6 0; let i_u  : Fin (n + 8) := fs (f6 0); let sh := fun (k : Fin n)=>k.succ.succ.succ.succ.succ.succ.succ.succ
     SP.all (τ a) (SP.all (τ a)
      (SP.imp (SP.ma (fs 0) w.succ.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.ma 0 w.succ.succ (by simp only [cz,cs]; omega))
        (SP.imp (SP.rh rw.succ.succ 0 w0.succ.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.imp (SP.iim w.succ.succ rw.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.all (τ a) (SP.all (τ a) (SP.all (τ a) (SP.all (τ a) (SP.all (τ a) (SP.all (τ a)
           (SP.imp (SP.rh (sh gx) i_u i_x (by simp only [i_u,i_x,cz,cs]) (by simp only [sh,i_u,cz,cs]; omega))
            (SP.imp (SP.rh (sh gy) i_u i_y (by simp only [i_u,i_y,cz,cs]) (by simp only [sh,i_u,cz,cs]; omega))
             (SP.imp (SP.rh (sh gz) i_u i_z (by simp only [i_u,i_z,cz,cs]) (by simp only [sh,i_u,cz,cs]; omega))
              (SP.imp (SP.rh (sh gx) i_u' i_x' (by simp only [i_u',i_x',cz,cs]) (by simp only [sh,i_u',cz,cs]; omega))
               (SP.imp (SP.rh (sh gy) i_u' i_y' (by simp only [i_u',i_y',cz,cs]) (by simp only [sh,i_u',cz,cs]; omega))
                (SP.imp (SP.rh (sh gz) i_u' i_z' (by simp only [i_u',i_z',cz,cs]) (by simp only [sh,i_u',cz,cs]; omega))
                 (SP.iss (sh l) (sh rl) i_x i_y i_z i_x' i_y' i_z'
                  (by simp only [i_x,i_y,cz,cs])
                  (by simp only [i_x,i_z,cz,cs])
                  (by simp only [i_x,i_x',cz,cs])
                  (by simp only [i_x,i_y',cz,cs])
                  (by simp only [i_x,i_z',cz,cs])
                  (by simp only [sh,i_x,cz,cs]; omega)
                  (by simp only [sh,i_x,cz,cs]; omega))))))))))))))))))))
     (SP.all (τ a)
      (SP.imp (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.rh rw.succ 0 w0.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.imp (SP.il w.succ rw.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.and
          (SP.limitGlbClause l.succ rl.succ w.succ rw.succ gx.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.and
           (SP.limitGlbClause l.succ rl.succ w.succ rw.succ gy.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
           (SP.limitGlbClause l.succ rl.succ w.succ rw.succ gz.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega)))))))))))
lemma SP.ids {n : ℕ} {τ : Fin n->ℤ}
 (l rl a b c w rw gx gy gz : Fin n)
 (ht0 : τ a = τ b/\τ a = τ c)
 (ht1 : τ a + 1 = τ l/\τ a + 1 = τ w)
 (ht3 : τ a + 3 = τ rl/\τ a + 3 = τ rw/\τ a + 3 = τ gx/\τ a + 3 = τ gy/\τ a + 3 = τ gz) :
 SP E τ (fun ρ =>
  DS E (ρ l) (ρ rl) (ρ a) (ρ b) (ρ c) (ρ w) (ρ rw) (ρ gx) (ρ gy) (ρ gz)) := by
 unfold DS
 exact SP.and (SP.isFunction w l gx (by omega) (by omega))
  (SP.and (SP.isFunction w l gy (by omega) (by omega))
   (SP.and (SP.isFunction w l gz (by omega) (by omega))
    (SP.and (SP.all (τ a)
     (SP.imp (SP.ile w.succ rw.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
      (SP.and (SP.rh gx.succ 0 a.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
       (SP.and (SP.rh gy.succ 0 b.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.rh gz.succ 0 c.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))))))
     (SP.and (let i_z' : Fin (n + 8) := 0
      let i_y' : Fin (n + 8) := fs 0; let i_x' : Fin (n + 8) := f2 0; let i_z  : Fin (n + 8) := f3 0; let i_y  : Fin (n + 8) := f4 0; let i_x  : Fin (n + 8) := f5 0; let i_u' : Fin (n + 8) := f6 0; let i_u  : Fin (n + 8) := fs (f6 0); let sh := fun (k : Fin n)=>k.succ.succ.succ.succ.succ.succ.succ.succ
      SP.all (τ a) (SP.all (τ a)
       (SP.imp (SP.ma (fs 0) w.succ.succ (by simp only [cz,cs]; omega))
        (SP.imp (SP.ma 0 w.succ.succ (by simp only [cz,cs]; omega))
         (SP.imp (SP.iim w.succ.succ rw.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.all (τ a) (SP.all (τ a) (SP.all (τ a) (SP.all (τ a) (SP.all (τ a) (SP.all (τ a)
           (SP.imp (SP.rh (sh gx) i_u i_x (by simp only [i_u,i_x,cz,cs]) (by simp only [sh,i_u,cz,cs]; omega))
            (SP.imp (SP.rh (sh gy) i_u i_y (by simp only [i_u,i_y,cz,cs]) (by simp only [sh,i_u,cz,cs]; omega))
             (SP.imp (SP.rh (sh gz) i_u i_z (by simp only [i_u,i_z,cz,cs]) (by simp only [sh,i_u,cz,cs]; omega))
              (SP.imp (SP.rh (sh gx) i_u' i_x' (by simp only [i_u',i_x',cz,cs]) (by simp only [sh,i_u',cz,cs]; omega))
               (SP.imp (SP.rh (sh gy) i_u' i_y' (by simp only [i_u',i_y',cz,cs]) (by simp only [sh,i_u',cz,cs]; omega))
                (SP.imp (SP.rh (sh gz) i_u' i_z' (by simp only [i_u',i_z',cz,cs]) (by simp only [sh,i_u',cz,cs]; omega))
                 (SP.iss (sh l) (sh rl) i_x i_y i_z i_x' i_y' i_z'
                  (by simp only [i_x,i_y,cz,cs])
                  (by simp only [i_x,i_z,cz,cs])
                  (by simp only [i_x,i_x',cz,cs])
                  (by simp only [i_x,i_y',cz,cs])
                  (by simp only [i_x,i_z',cz,cs])
                  (by simp only [sh,i_x,cz,cs]; omega)
                  (by simp only [sh,i_x,cz,cs]; omega)))))))))))))))))))
      (SP.all (τ a)
       (SP.imp (SP.ma 0 w.succ (by simp only [cz,cs]; omega))
        (SP.imp (SP.il w.succ rw.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.and
          (SP.limitGlbClause l.succ rl.succ w.succ rw.succ gx.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.and
           (SP.limitGlbClause l.succ rl.succ w.succ rw.succ gy.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
           (SP.limitGlbClause l.succ rl.succ w.succ rw.succ gz.succ 0 (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega)))))))))))
lemma nfu_empty (hN : IsNFUModel M E) : ∃ e : M,∀ x : M,¬ E x e := by
 have h : SP E (Fin.cons 0 Fin.elim0) (fun _=>False) := SP.bot; rcases h.cp hN Fin.elim0 with ⟨e,he⟩; exact ⟨e,fun x=>by simpa using (he x).mp⟩
lemma nfu_sg (hN : IsNFUModel M E) (a : M) : ∃ s : M,∀ x : M,E x s↔x = a := by
 have h : SP E ![0,0] (fun ρ=>ρ 0 = ρ 1) := SP.eq 0 1 rfl; exact h.cp hN ![a]
lemma nfu_up (hN : IsNFUModel M E) (a b : M) :
 ∃ s : M,∀ x : M,E x s↔x = a\/x = b := by
 have h : SP E ![0,0,0] (fun ρ=>ρ 0 = ρ 1\/ρ 0 = ρ 2) := SP.or (SP.eq 0 1 rfl) (SP.eq 0 2 rfl); exact h.cp hN ![a,b]
lemma nfu_pr (hN : IsNFUModel M E) (a b : M) : ∃ p : M,IP E a b p := by
 rcases nfu_sg hN a with ⟨s,hs⟩; rcases nfu_up hN a b with ⟨t,ht⟩; rcases nfu_up hN s t with ⟨p,hp⟩; exact ⟨p,s,t,hs,ht,hp⟩
lemma nfu_un (hN : IsNFUModel M E) (A B : M) :
 ∃ U : M,∀ x : M,E x U↔E x A\/E x B := by
 have h : SP E ![0,1,1] (fun ρ=>E (ρ 0) (ρ 1)\/E (ρ 0) (ρ 2)) := SP.or (SP.ma 0 1 rfl) (SP.ma 0 2 rfl); exact h.cp hN ![A,B]
lemma nfu_sdiff (hN : IsNFUModel M E) (A B : M) :
 ∃ D : M,∀ x : M,E x D↔E x A/\¬ E x B := by
 have h : SP E ![0,1,1] (fun ρ=>E (ρ 0) (ρ 1)/\¬ E (ρ 0) (ρ 2)) := SP.and (SP.ma 0 1 rfl) (SP.not (SP.ma 0 2 rfl)); exact h.cp hN ![A,B]
lemma nfu_finset (hN : IsNFUModel M E) (S : Finset M) :
 ∃ s : M,∀ x : M,E x s↔x ∈ S := by
 classical
 induction S using Finset.induction with
 | empty =>
  rcases nfu_empty hN with ⟨e,he⟩; exact ⟨e,fun x=>by simp [he x]⟩
 | @insert a S _ ih =>
  rcases ih with ⟨s,hs⟩; rcases nfu_sg hN a with ⟨sa,hsa⟩; rcases nfu_un hN sa s with ⟨u,hu⟩; exact ⟨u,fun x=>by rw [hu,hsa,hs,Finset.mem_insert]⟩
lemma nfu_infinite (hN : IsNFUModel M E) : Infinite M := by
 by_contra hfin
 haveI : Finite M := not_infinite_iff_finite.mp hfin
 haveI : Fintype M := Fintype.ofFinite M
 let k := Fintype.card M; have hne_fin : ∀ S : {S : Finset M // S.Nonempty},∃ s : M,∀ x : M,E x s↔x ∈ S.1 := fun S=>nfu_finset hN S.1
 choose f hf using hne_fin
 have hinj : Function.Injective f := by
  intro S1 S2 heq; apply Subtype.ext
  ext x; rw [← hf S1,← hf S2,heq]
 have hcard : Fintype.card {S : Finset M // S.Nonempty}<=Fintype.card M := Fintype.card_le_of_injective f hinj
 have hpow : Fintype.card {S : Finset M // S.Nonempty} + 1 = 2 ^ k := by
  have h1 : Fintype.card (Finset M) = 2 ^ k := Fintype.card_finset
  have h2 : Fintype.card {S : Finset M // ¬ S.Nonempty} =
   Fintype.card (Finset M) - Fintype.card {S : Finset M // S.Nonempty} :=
   Fintype.card_subtype_compl (fun S : Finset M=>S.Nonempty)
  have hle : Fintype.card {S : Finset M // S.Nonempty}<=Fintype.card (Finset M) := Fintype.card_subtype_le _
  have h3 : Fintype.card {S : Finset M // ¬ S.Nonempty} = 1 := by
   have : Unique {S : Finset M // ¬ S.Nonempty} :=
    { default := ⟨∅,by simp⟩
      uniq := fun ⟨S,hS⟩=>Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp hS) }
   exact Fintype.card_unique
  omega
 have hk_ge1 : 1<=k := by
  rcases nfu_empty hN with ⟨e,_⟩; exact Fintype.card_pos_iff.mpr ⟨e⟩
 have hk_ge2 : 2<=k := by
  rcases nfu_empty hN with ⟨e,he⟩; rcases nfu_sg hN e with ⟨se,hse⟩; have hne : e ≠ se := fun h=>he e (h ▸ (hse e).mpr rfl); have : 2<=Fintype.card M := Fintype.one_lt_card_iff.mpr ⟨e,se,hne⟩; exact this
 have h2pow : k + 1 < 2 ^ k := by
  have : ∀ n : ℕ,2<=n->n + 1 < 2 ^ n := by
   intro n hn
   induction n with
   | zero=>omega
   | succ m ih =>
    by_cases hm : m = 1
    · subst hm; decide
    · have := ih (by omega)
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  exact this k hk_ge2
 omega
lemma nfu_dual_order (hN : IsNFUModel M E) (K R : M) :
 ∃ R_op : M,∀ p : M,E p R_op ↔
  ∃ x y : M,E x K/\E y K/\IP E x y p/\RH E R y x := by
 have h : SP E ![2,1,3] (fun ρ =>
  ∃ x y : M,E x (ρ 1)/\E y (ρ 1)/\IP E x y (ρ 0)/\RH E (ρ 2) y x) :=
  SP.ex 0 (SP.ex 0
   (SP.and (SP.ma (fs 0) (f2 1) (by simp only [cz,cs]; rfl))
    (SP.and (SP.ma 0 (f2 1) (by simp only [cz,cs]; rfl))
     (SP.and (SP.ip (fs 0) 0 (f2 0) (by simp only [cz,cs]) (by simp only [cz,cs]; rfl))
      (SP.rh (f2 2) 0 (fs 0) (by simp only [cz,cs]) (by simp only [cz,cs]; rfl))))))
 exact h.cp hN ![K,R]
lemma nfu_two_elem_completeLattice (hN : IsNFUModel M E) :
 ∃ K R e0 e1 : M,ICL E K R/\E e0 K/\E e1 K/\¬ RH E R e1 e0 := by
 classical
 rcases nfu_empty hN with ⟨e0,he0⟩; rcases nfu_sg hN e0 with ⟨e1,he1⟩; have hne : e0 ≠ e1 := fun h=>he0 e0 (h ▸ (he1 e0).mpr rfl); rcases nfu_up hN e0 e1 with ⟨K,hK⟩; rcases nfu_pr hN e0 e0 with ⟨p00,hp00⟩; rcases nfu_pr hN e0 e1 with ⟨p01,hp01⟩; rcases nfu_pr hN e1 e1 with ⟨p11,hp11⟩; rcases nfu_finset hN ({p00,p01,p11} : Finset M) with ⟨R,hR⟩
 have hR' : ∀ p : M,E p R↔IP E e0 e0 p\/IP E e0 e1 p\/IP E e1 e1 p := by
  intro p; rw [hR]; simp only [Finset.mem_insert,Finset.mem_singleton]; constructor
  · rintro (rfl | rfl | rfl)
    · exact o1 hp00
    · exact o2 (o1 hp01)
    · exact o2 (o2 hp11)
  · rintro (h | h | h)
    · exact o1 (ip_uq hN.1 h hp00)
    · exact o2 (o1 (ip_uq hN.1 h hp01))
    · exact o2 (o2 (ip_uq hN.1 h hp11))
 have ⟨hcl,_,hnot⟩ := cl2_m hN.1 (nfu_pr hN) hne hK hR'; exact ⟨K,R,e0,e1,hcl,(hK e0).mpr (o1 rfl),(hK e1).mpr (o2 rfl),hnot⟩
def ISI {M : Type u} (E : M->M->Prop) (W_1 R_1 W_2 R_2 w_1 w_2 f : M) : Prop := E w_1 W_1/\E w_2 W_2 ∧
 (∀ p : M,E p f->∃ u v : M,E u W_1/\RH E R_1 u w_1/\E v W_2/\RH E R_2 v w_2/\IP E u v p) ∧
 (∀ u : M,E u W_1->RH E R_1 u w_1->∃! v : M,E v W_2/\RH E R_2 v w_2/\RH E f u v) ∧
 (∀ v : M,E v W_2->RH E R_2 v w_2->∃! u : M,E u W_1/\RH E R_1 u w_1/\RH E f u v) ∧
 (∀ u_1 u_2 v_1 v_2 : M,RH E f u_1 v_1->RH E f u_2 v_2 → (RH E R_1 u_1 u_2↔RH E R_2 v_1 v_2))
lemma SP.iisi {n : ℕ} {τ : Fin n->ℤ}
 (w1 r1 w2 r2 x1 x2 f : Fin n)
 (ht0 : τ x1 = τ x2)
 (ht1 : τ x1 + 1 = τ w1/\τ x1 + 1 = τ w2)
 (ht3 : τ x1 + 3 = τ r1/\τ x1 + 3 = τ r2/\τ x1 + 3 = τ f) :
 SP E τ (fun ρ =>
  ISI E (ρ w1) (ρ r1) (ρ w2) (ρ r2) (ρ x1) (ρ x2) (ρ f)) := by
 unfold ISI
 exact SP.and (SP.ma x1 w1 (by omega))
  (SP.and (SP.ma x2 w2 (by omega))
   (SP.and (SP.all (τ x1 + 2)
    (SP.imp (SP.ma 0 f.succ (by simp only [cz,cs]; omega))
     (SP.ex (τ x1) (SP.ex (τ x1)
      (SP.and (SP.ma (fs 0) w1.succ.succ.succ (by simp only [cz,cs]; omega))
       (SP.and (SP.rh r1.succ.succ.succ (fs 0) x1.succ.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
        (SP.and (SP.ma 0 w2.succ.succ.succ (by simp only [cz,cs]; omega))
         (SP.and (SP.rh r2.succ.succ.succ 0 x2.succ.succ.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.ip (fs 0) 0 (f2 0) (by simp only [cz,cs]) (by simp only [cz,cs]))))))))))
    (SP.and (SP.all (τ x1)
     (SP.imp (SP.ma 0 w1.succ (by simp only [cz,cs]; omega))
      (SP.imp (SP.rh r1.succ 0 x1.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
       (SP.ex (τ x1) (SP.and
        (SP.and (SP.ma 0 w2.succ.succ (by simp only [cz,cs]; omega))
         (SP.and (SP.rh r2.succ.succ 0 x2.succ.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.rh f.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))))
        (SP.all (τ x1) (SP.imp
         (SP.and (SP.ma 0 w2.succ.succ.succ (by simp only [cz,cs]; omega))
          (SP.and (SP.rh r2.succ.succ.succ 0 x2.succ.succ.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
           (SP.rh f.succ.succ.succ (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))))
         (SP.eq 0 (fs 0) (by simp only [cz,cs])))))))))
     (SP.and (SP.all (τ x1)
      (SP.imp (SP.ma 0 w2.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.rh r2.succ 0 x2.succ (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.ex (τ x1) (SP.and
         (SP.and (SP.ma 0 w1.succ.succ (by simp only [cz,cs]; omega))
          (SP.and (SP.rh r1.succ.succ 0 x1.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
           (SP.rh f.succ.succ 0 (fs 0) (by simp only [cz,cs]) (by simp only [cz,cs]; omega))))
         (SP.all (τ x1) (SP.imp
          (SP.and (SP.ma 0 w1.succ.succ.succ (by simp only [cz,cs]; omega))
           (SP.and (SP.rh r1.succ.succ.succ 0 x1.succ.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
            (SP.rh f.succ.succ.succ 0 (f2 0) (by simp only [cz,cs]) (by simp only [cz,cs]; omega))))
          (SP.eq 0 (fs 0) (by simp only [cz,cs])))))))))
      (let i_v2 : Fin (n + 4) := 0
       let i_v1 : Fin (n + 4) := fs 0; let i_u2 : Fin (n + 4) := f2 0; let i_u1 : Fin (n + 4) := f3 0; let sh := fun (k : Fin n)=>k.succ.succ.succ.succ
       SP.all (τ x1) (SP.all (τ x1) (SP.all (τ x1) (SP.all (τ x1)
        (SP.imp (SP.rh (sh f) i_u1 i_v1 (by simp only [i_u1,i_v1,cz,cs]) (by simp only [sh,i_u1,cz,cs]; omega))
         (SP.imp (SP.rh (sh f) i_u2 i_v2 (by simp only [i_u2,i_v2,cz,cs]) (by simp only [sh,i_u2,cz,cs]; omega))
          (SP.iff
           (SP.rh (sh r1) i_u1 i_u2 (by simp only [i_u1,i_u2,cz,cs]) (by simp only [sh,i_u1,cz,cs]; omega))
           (SP.rh (sh r2) i_v1 i_v2 (by simp only [i_v1,i_v2,cz,cs]) (by simp only [sh,i_v1,cz,cs]; omega)))))))))))))
lemma nfu_min (hN : IsNFUModel M E) {W rW : M} (hwo : IWO E W rW)
 {n : ℕ} {τ : Fin n->ℤ} {P : (Fin (n + 1)->M)->Prop}
 (hP : SP E (Fin.cons 0 τ) P) (p : Fin n->M)
 (hne : ∃ w : M,E w W/\P (Fin.cons w p)) :
 ∃ m : M,E m W/\P (Fin.cons m p) ∧
  ∀ w : M,E w W->P (Fin.cons w p)->RH E rW m w := by
 have hPW : SP E (Fin.cons 0 (Fin.cons 1 τ))
  (fun ρ=>E (ρ 0) (ρ 1)/\P (Fin.cons (ρ 0) (fun i=>ρ i.succ.succ))) := by
  refine SP.and (SP.ma 0 (fs 0) (by simp only [cz,cs]; rfl)) ?_; let ren : Fin (n + 1)->Fin (n + 2) := Fin.cons 0 (fun i=>i.succ.succ)
  have hcomp : Fin.cons (0 : ℤ) (Fin.cons 1 τ) ∘ ren = Fin.cons 0 τ := by
   funext i; refine Fin.cases rfl (fun j=>rfl) i
  refine SP.congr (fun ρ=>?_) (SP.rename ren (hcomp ▸ hP))
  have : ρ ∘ ren = Fin.cons (ρ 0) (fun i=>ρ i.succ.succ) := by
   funext i; refine Fin.cases rfl (fun j=>rfl) i
  rw [this]
 rcases hPW.cp hN (Fin.cons W p) with ⟨A,hA⟩
 have hA' : ∀ x,E x A↔E x W/\P (Fin.cons x p) := fun x=>by
  simpa [cz,cs] using hA x
 rcases hne with ⟨w0,hw0W,hw0P⟩; rcases hwo.2.2 A (fun x hx=>((hA' x).mp hx).1) ⟨w0,(hA' w0).mpr ⟨hw0W,hw0P⟩⟩ with ⟨m,hmA,hleast⟩; rcases (hA' m).mp hmA with ⟨hmW,hmP⟩; exact ⟨m,hmW,hmP,fun w hwW hwP=>hleast w ((hA' w).mpr ⟨hwW,hwP⟩)⟩
lemma nfu_isa (hN : IsNFUModel M E)
 {W_1 R_1 W_2 R_2 w_1 w_2 w_1' w_2' f_1 f_2 : M}
 (hwo_1 : IWO E W_1 R_1) (hwo_2 : IWO E W_2 R_2)
 (hf_1 : ISI E W_1 R_1 W_2 R_2 w_1 w_2 f_1)
 (hf_2 : ISI E W_1 R_1 W_2 R_2 w_1' w_2' f_2)
 (hle : RH E R_1 w_1 w_1') :
 ∀ u v_1 v_2 : M,RH E f_1 u v_1->RH E f_2 u v_2->v_1 = v_2 := by
 by_contra hbad; push Not at hbad
 have hP : SP E ![0,3,3]
  (fun ρ=>∃ v_1 v_2 : M,RH E (ρ 1) (ρ 0) v_1/\RH E (ρ 2) (ρ 0) v_2/\v_1 ≠ v_2) :=
  SP.ex 0 (SP.ex 0
   (SP.and (SP.rh (f2 1) (f2 0) (fs 0) (by decide) (by decide))
    (SP.and (SP.rh (f2 2) (f2 0) 0 (by decide) (by decide))
     (SP.not (SP.eq (fs 0) 0 (by decide))))))
 have hne : ∃ u,E u W_1/\(∃ v_1 v_2,RH E f_1 u v_1/\RH E f_2 u v_2/\v_1 ≠ v_2) := by
  rcases hbad with ⟨u,v_1,v_2,h1,h2,hne⟩; rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.2.1 p hm with ⟨u',v',hu',_,_,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨u,hu',v_1,v_2,⟨p,hp,hm⟩,h2,hne⟩
 rcases nfu_min hN hwo_1 hP ![f_1,f_2] hne with ⟨u,huW,⟨v_1,v_2,h1,h2,hne⟩,hleast⟩
 have hv1_info : E v_1 W_2/\RH E R_2 v_1 w_2 := by
  rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.2.1 p hm with ⟨u',v',_,_,hv',hle',hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hv',hle'⟩
 have hv2_info : E v_2 W_2/\RH E R_2 v_2 w_2' := by
  rcases h2 with ⟨p,hp,hm⟩; rcases hf_2.2.2.1 p hm with ⟨u',v',_,_,hv',hle',hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hv',hle'⟩
 have hlt_contra : ∀ (v_1 v_2 f_1 f_2 w_1 w_2 w_1' w_2' : M),
  ISI E W_1 R_1 W_2 R_2 w_1 w_2 f_1->ISI E W_1 R_1 W_2 R_2 w_1' w_2' f_2 →
  RH E R_1 w_1 w_1' →
  RH E f_1 u v_1->RH E f_2 u v_2 →
  E v_1 W_2->E v_2 W_2->RH E R_2 v_1 w_2->RH E R_2 v_2 w_2' →
  (∀ u' v_1' v_2',E u' W_1->RS E R_1 u' u → RH E f_1 u' v_1'->RH E f_2 u' v_2'->v_1' = v_2') →
  RS E R_2 v_1 v_2->False := by
  intro v_1 v_2 f_1 f_2 w_1 w_2 w_1' w_2' hf_1 hf_2 hle h1 h2 hv1W hv2W hv1le hv2le hprev hvlt; have hv1le' : RH E R_2 v_1 w_2' := hwo_2.1.2.2.2 v_1 v_2 w_2' hv1W hv2W hf_2.2.1 hvlt.1 hv2le; rcases hf_2.2.2.2.2.1 v_1 hv1W hv1le' with ⟨u',⟨hu'W,hu'le,hu'f2⟩,_⟩
  have hu'_lt_u : RS E R_1 u' u := by
   have hle' : RH E R_1 u' u := (hf_2.2.2.2.2.2 u' u v_1 v_2 hu'f2 h2).mpr hvlt.1; refine ⟨hle',fun heq=>?_⟩; subst heq; have hvv : RH E R_2 v_2 v_1 := (hf_2.2.2.2.2.2 u' u' v_2 v_1 h2 hu'f2).mp (hwo_1.1.2.1 u' hu'W); exact hvlt.2 (hwo_2.1.2.2.1 v_1 v_2 hv1W hv2W hvlt.1 hvv)
  have hu'le1 : RH E R_1 u' w_1 := by
   rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.2.1 p hm with ⟨_,_,_,hule1,_,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hwo_1.1.2.2.2 u' u w_1 hu'W huW hf_1.1 hu'_lt_u.1 hule1
  rcases hf_1.2.2.2.1 u' hu'W hu'le1 with ⟨v_1',⟨_,_,hu'f1⟩,_⟩; have hveq : v_1' = v_1 := hprev u' v_1' v_1 hu'W hu'_lt_u hu'f1 hu'f2; rw [hveq] at hu'f1; have hu_le_u' : RH E R_1 u u' := (hf_1.2.2.2.2.2 u u' v_1 v_1 h1 hu'f1).mpr (hwo_2.1.2.1 v_1 hv1W); exact hu'_lt_u.2 (hwo_1.1.2.2.1 u' u hu'W huW hu'_lt_u.1 hu_le_u')
 have hprev12 : ∀ u' v_1' v_2',E u' W_1->RS E R_1 u' u →
  RH E f_1 u' v_1'->RH E f_2 u' v_2'->v_1' = v_2' := by
  intro u' v_1' v_2' hu'W hu'lt h1' h2'; by_contra hne'; have := hleast u' hu'W ⟨v_1',v_2',h1',h2',hne'⟩; exact hu'lt.2 (hwo_1.1.2.2.1 u' u hu'W huW hu'lt.1 this)
 rcases hwo_2.2.1 v_1 v_2 hv1_info.1 hv2_info.1 with h12 | h21
 · exact hlt_contra v_1 v_2 f_1 f_2 w_1 w_2 w_1' w_2' hf_1 hf_2 hle h1 h2 hv1_info.1 hv2_info.1 hv1_info.2 hv2_info.2 hprev12 ⟨h12,hne⟩
 ·
  have hv2le1 : RH E R_2 v_2 w_2 := hwo_2.1.2.2.2 v_2 v_1 w_2 hv2_info.1 hv1_info.1 hf_1.2.1 h21 hv1_info.2; rcases hf_1.2.2.2.2.1 v_2 hv2_info.1 hv2le1 with ⟨u',⟨hu'W,hu'le1,hu'f1⟩,_⟩
  have hu'_lt_u : RS E R_1 u' u := by
   have hle' : RH E R_1 u' u := (hf_1.2.2.2.2.2 u' u v_2 v_1 hu'f1 h1).mpr h21; refine ⟨hle',fun heq=>?_⟩; subst heq; have hvv : RH E R_2 v_1 v_2 := (hf_1.2.2.2.2.2 u' u' v_1 v_2 h1 hu'f1).mp (hwo_1.1.2.1 u' hu'W); exact hne (hwo_2.1.2.2.1 v_1 v_2 hv1_info.1 hv2_info.1 hvv h21)
  have hu'le2 : RH E R_1 u' w_1' := hwo_1.1.2.2.2 u' w_1 w_1' hu'W hf_1.1 hf_2.1 hu'le1 hle; rcases hf_2.2.2.2.1 u' hu'W hu'le2 with ⟨v_2',⟨_,_,hu'f2⟩,_⟩; have hveq : v_2 = v_2' := hprev12 u' v_2 v_2' hu'W hu'_lt_u hu'f1 hu'f2; subst hveq; have hu_le_u' : RH E R_1 u u' := (hf_2.2.2.2.2.2 u u' v_2 v_2 h2 hu'f2).mpr (hwo_2.1.2.1 v_2 hv2_info.1); exact hu'_lt_u.2 (hwo_1.1.2.2.1 u' u hu'W huW hu'_lt_u.1 hu_le_u')
lemma nfu_woc (hN : IsNFUModel M E)
 {W_1 R_1 W_2 R_2 : M} (hwo_1 : IWO E W_1 R_1) (hwo_2 : IWO E W_2 R_2) :
 ∃ π : M,
  (∀ p : M,E p π->∃ u v : M,E u W_1/\E v W_2/\IP E u v p) ∧
  (∀ u v_1 v_2 : M,RH E π u v_1->RH E π u v_2->v_1 = v_2) ∧
  (∀ u_1 u_2 v : M,RH E π u_1 v->RH E π u_2 v->u_1 = u_2) ∧
  (∀ u_1 u_2 v_1 v_2 : M,RH E π u_1 v_1->RH E π u_2 v_2 → (RH E R_1 u_1 u_2↔RH E R_2 v_1 v_2)) ∧
  (∀ u_1 u_2 v_2 : M,E u_1 W_1->RH E R_1 u_1 u_2->RH E π u_2 v_2 → ∃ v_1 : M,E v_1 W_2/\RH E π u_1 v_1) ∧
  (∀ u_2 v_1 v_2 : M,E v_1 W_2->RH E R_2 v_1 v_2->RH E π u_2 v_2 → ∃ u_1 : M,E u_1 W_1/\RH E π u_1 v_1) ∧
  ((∀ u : M,E u W_1->∃ v : M,E v W_2/\RH E π u v) ∨
   (∀ v : M,E v W_2->∃ u : M,E u W_1/\RH E π u v)) := by
 have hpiP : SP E ![2,1,3,1,3] (fun ρ =>
  ∃ u v : M,IP E u v (ρ 0) ∧
   ∃ f : M,ISI E (ρ 1) (ρ 2) (ρ 3) (ρ 4) u v f) :=
  SP.ex 0 (SP.ex 0 (SP.and
   (SP.ip (fs 0) 0 (f2 0) (by simp only [cz,cs]) (by simp only [cz,cs]; rfl))
   (SP.ex 3 (SP.iisi (f3 1) (f3 2) (f3 3) (f3 4) (f2 0) (fs 0) 0
    (by simp only [cz,cs])
    ⟨by simp only [cz,cs]; rfl,by simp only [cz,cs]; rfl⟩
    ⟨by simp only [cz,cs]; rfl,by simp only [cz,cs]; rfl,by simp only [cz,cs]; rfl⟩))))
 rcases hpiP.cp hN ![W_1,R_1,W_2,R_2] with ⟨π,hπ⟩
 have hπ_rel : ∀ u v,RH E π u v↔∃ f : M,ISI E W_1 R_1 W_2 R_2 u v f := by
  intro u v; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hπ p).mp hm with ⟨u',v',hp',f,hf⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩; rcases nfu_pr hN u v with ⟨p,hp⟩; exact ⟨p,hp,(hπ p).mpr ⟨u,v,hp,f,hf⟩⟩
 have hiso_top : ∀ u v f,ISI E W_1 R_1 W_2 R_2 u v f->RH E f u v := by
  intro u v f hf; rcases hf.2.2.2.1 u hf.1 (hwo_1.1.2.1 u hf.1) with ⟨v',⟨hv'W,hv'le,huv'⟩,_⟩; rcases hf.2.2.2.2.1 v hf.2.1 (hwo_2.1.2.1 v hf.2.1) with ⟨u',⟨hu'W,hu'le,hu'v⟩,_⟩; have hvle : RH E R_2 v v' := (hf.2.2.2.2.2 u' u v v' hu'v huv').mp hu'le; have hveq : v' = v := hwo_2.1.2.2.1 v' v hv'W hf.2.1 hv'le hvle
  rwa [← hveq]
 have hiso_restrict : ∀ u_2 v_2 f u_1 v_1,ISI E W_1 R_1 W_2 R_2 u_2 v_2 f →
  E u_1 W_1->RH E R_1 u_1 u_2->RH E f u_1 v_1 →
  ∃ g : M,ISI E W_1 R_1 W_2 R_2 u_1 v_1 g := by
  intro u_2 v_2 f u_1 v_1 hf hu_1W hu_1le hf1
  have hv1_in : E v_1 W_2/\RH E R_2 v_1 v_2 := by
   rcases hf1 with ⟨p,hp,hm⟩; rcases hf.2.2.1 p hm with ⟨_,_,_,_,hv,hle,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hv,hle⟩
  have hgP : SP E ![2,1,3,0,3] (fun ρ =>
   ∃ x y : M,E x (ρ 1)/\RH E (ρ 2) x (ρ 3)/\IP E x y (ρ 0)/\RH E (ρ 4) x y) :=
   SP.ex 0 (SP.ex 0
    (SP.and (SP.ma (fs 0) (f2 1) (by decide))
     (SP.and (SP.rh (f2 2) (fs 0) (f2 3) (by decide) (by decide))
      (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
       (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide))))))
  rcases hgP.cp hN ![W_1,R_1,u_1,f] with ⟨g,hg⟩
  have hg_rel : ∀ x y,RH E g x y↔E x W_1/\RH E R_1 x u_1/\RH E f x y := by
   intro x y; constructor
   · rintro ⟨p,hp,hm⟩; rcases (hg p).mp hm with ⟨x',y',hx',hle',hp',hfx'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hle',hfx'⟩
   · rintro ⟨hx,hle,hfx⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hg p).mpr ⟨x,y,hx,hle,hp,hfx⟩⟩
  refine ⟨g,hu_1W,hv1_in.1,?_,?_,?_,?_⟩
  · intro p hp; rcases (hg p).mp hp with ⟨x,y,hxW,hxle,hpxy,hfx⟩
    have hy_in : E y W_2 := by
     rcases hfx with ⟨p',hp',hm'⟩; rcases hf.2.2.1 p' hm' with ⟨_,_,_,_,hyW,_,hp''⟩; rcases ip_inj hN.1 hp' hp'' with ⟨rfl,rfl⟩; exact hyW
    exact ⟨x,y,hxW,hxle,hy_in,(hf.2.2.2.2.2 x u_1 y v_1 hfx hf1).mp hxle,hpxy⟩
  · intro x hxW hxle; have hxle2 := hwo_1.1.2.2.2 x u_1 u_2 hxW hu_1W hf.1 hxle hu_1le; rcases hf.2.2.2.1 x hxW hxle2 with ⟨y,⟨hyW,_,hfx⟩,huniq⟩; refine ⟨y,⟨hyW,(hf.2.2.2.2.2 x u_1 y v_1 hfx hf1).mp hxle,(hg_rel x y).mpr ⟨hxW,hxle,hfx⟩⟩,?_⟩; rintro y' ⟨hy'W,hy'le,hgx⟩; have hfx' := ((hg_rel x y').mp hgx).2.2; exact huniq y' ⟨hy'W,hwo_2.1.2.2.2 y' v_1 v_2 hy'W hv1_in.1 hf.2.1 hy'le hv1_in.2,hfx'⟩
  · intro y hyW hyle; have hyle2 := hwo_2.1.2.2.2 y v_1 v_2 hyW hv1_in.1 hf.2.1 hyle hv1_in.2; rcases hf.2.2.2.2.1 y hyW hyle2 with ⟨x,⟨hxW,_,hfx⟩,huniq⟩; have hxle1 : RH E R_1 x u_1 := (hf.2.2.2.2.2 x u_1 y v_1 hfx hf1).mpr hyle; refine ⟨x,⟨hxW,hxle1,(hg_rel x y).mpr ⟨hxW,hxle1,hfx⟩⟩,?_⟩; rintro x' ⟨hx'W,hx'le,hgx⟩; have hfx' := ((hg_rel x' y).mp hgx).2.2; exact huniq x' ⟨hx'W,hwo_1.1.2.2.2 x' u_1 u_2 hx'W hu_1W hf.1 hx'le hu_1le,hfx'⟩
  · intro x_1 x_2 y_1 y_2 h1 h2; exact hf.2.2.2.2.2 x_1 x_2 y_1 y_2 ((hg_rel x_1 y_1).mp h1).2.2 ((hg_rel x_2 y_2).mp h2).2.2
 have hdom : ∀ p,E p π->∃ u v,E u W_1/\E v W_2/\IP E u v p := by
  intro p hp; rcases (hπ p).mp hp with ⟨u,v,hp',f,hf⟩; exact ⟨u,v,hf.1,hf.2.1,hp'⟩
 have hfunc : ∀ u v_1 v_2,RH E π u v_1->RH E π u v_2->v_1 = v_2 := by
  intro u v_1 v_2 h1 h2; rcases (hπ_rel u v_1).mp h1 with ⟨f_1,hf_1⟩; rcases (hπ_rel u v_2).mp h2 with ⟨f_2,hf_2⟩
  exact nfu_isa hN hwo_1 hwo_2 hf_1 hf_2 (hwo_1.1.2.1 u hf_1.1) u v_1 v_2
   (hiso_top u v_1 f_1 hf_1) (hiso_top u v_2 f_2 hf_2)
 have hord : ∀ u_1 u_2 v_1 v_2,RH E π u_1 v_1->RH E π u_2 v_2 →
  (RH E R_1 u_1 u_2↔RH E R_2 v_1 v_2) := by
  intro u_1 u_2 v_1 v_2 h1 h2; rcases (hπ_rel u_1 v_1).mp h1 with ⟨f_1,hf_1⟩; rcases (hπ_rel u_2 v_2).mp h2 with ⟨f_2,hf_2⟩; rcases hwo_1.2.1 u_1 u_2 hf_1.1 hf_2.1 with h12 | h21
  · rcases hf_2.2.2.2.1 u_1 hf_1.1 h12 with ⟨v_1',⟨_,_,hf2_1⟩,_⟩
    have hveq : v_1 = v_1' := nfu_isa hN hwo_1 hwo_2 hf_1 hf_2 h12 u_1 v_1 v_1'
     (hiso_top u_1 v_1 f_1 hf_1) hf2_1
    subst hveq; exact hf_2.2.2.2.2.2 u_1 u_2 v_1 v_2 hf2_1 (hiso_top u_2 v_2 f_2 hf_2)
  · rcases hf_1.2.2.2.1 u_2 hf_2.1 h21 with ⟨v_2',⟨_,_,hf1_2⟩,_⟩
    have hveq : v_2 = v_2' := nfu_isa hN hwo_1 hwo_2 hf_2 hf_1 h21 u_2 v_2 v_2'
     (hiso_top u_2 v_2 f_2 hf_2) hf1_2
    subst hveq; exact hf_1.2.2.2.2.2 u_1 u_2 v_1 v_2 (hiso_top u_1 v_1 f_1 hf_1) hf1_2
 have hinj : ∀ u_1 u_2 v,RH E π u_1 v->RH E π u_2 v->u_1 = u_2 := by
  intro u_1 u_2 v h1 h2; rcases (hπ_rel u_1 v).mp h1 with ⟨_,hf_1⟩; rcases (hπ_rel u_2 v).mp h2 with ⟨_,hf_2⟩; have h12 := (hord u_1 u_2 v v h1 h2).mpr (hwo_2.1.2.1 v hf_1.2.1); have h21 := (hord u_2 u_1 v v h2 h1).mpr (hwo_2.1.2.1 v hf_1.2.1); exact hwo_1.1.2.2.1 u_1 u_2 hf_1.1 hf_2.1 h12 h21
 have hdown1 : ∀ u_1 u_2 v_2,E u_1 W_1->RH E R_1 u_1 u_2->RH E π u_2 v_2 →
  ∃ v_1,E v_1 W_2/\RH E π u_1 v_1 := by
  intro u_1 u_2 v_2 hu_1W hle h2; rcases (hπ_rel u_2 v_2).mp h2 with ⟨f,hf⟩; rcases hf.2.2.2.1 u_1 hu_1W hle with ⟨v_1,⟨hv1W,_,hfx⟩,_⟩; rcases hiso_restrict u_2 v_2 f u_1 v_1 hf hu_1W hle hfx with ⟨g,hg⟩; exact ⟨v_1,hv1W,(hπ_rel u_1 v_1).mpr ⟨g,hg⟩⟩
 have hdown2 : ∀ u_2 v_1 v_2,E v_1 W_2->RH E R_2 v_1 v_2->RH E π u_2 v_2 →
  ∃ u_1,E u_1 W_1/\RH E π u_1 v_1 := by
  intro u_2 v_1 v_2 hv1W hle h2; rcases (hπ_rel u_2 v_2).mp h2 with ⟨f,hf⟩; rcases hf.2.2.2.2.1 v_1 hv1W hle with ⟨u_1,⟨hu_1W,hu_1le,hfx⟩,_⟩; rcases hiso_restrict u_2 v_2 f u_1 v_1 hf hu_1W hu_1le hfx with ⟨g,hg⟩; exact ⟨u_1,hu_1W,(hπ_rel u_1 v_1).mpr ⟨g,hg⟩⟩
 refine ⟨π,hdom,hfunc,hinj,hord,hdown1,hdown2,?_⟩; by_contra hneither; push Not at hneither; rcases hneither with ⟨⟨u_bad,hu_badW,hu_bad_no⟩,⟨v_bad,hv_badW,hv_bad_no⟩⟩
 have hP1 : SP E ![0,1,3] (fun ρ=>¬ ∃ v : M,E v (ρ 1)/\RH E (ρ 2) (ρ 0) v) := SP.not (SP.ex 0 (SP.and
  (SP.ma 0 (fs 1) (by decide))
  (SP.rh (fs 2) (fs 0) 0 (by decide) (by decide))))
 have hP2 : SP E ![0,1,3] (fun ρ=>¬ ∃ u : M,E u (ρ 1)/\RH E (ρ 2) u (ρ 0)) := SP.not (SP.ex 0 (SP.and
  (SP.ma 0 (fs 1) (by decide))
  (SP.rh (fs 2) 0 (fs 0) (by decide) (by decide))))
 rcases nfu_min hN hwo_1 hP1 ![W_2,π] ⟨u_bad,hu_badW,fun ⟨v,hvW,hrel⟩=>hu_bad_no v hvW hrel⟩ with
  ⟨u0,hu0W,hu0_no,hu0_least⟩
 rcases nfu_min hN hwo_2 hP2 ![W_1,π] ⟨v_bad,hv_badW,fun ⟨u,huW,hrel⟩=>hv_bad_no u huW hrel⟩ with
  ⟨v0,hv0W,hv0_no,hv0_least⟩
 have hfP : SP E ![2,3,1,3,0,0] (fun ρ =>
  (∃ x y : M,E x (ρ 2)/\RS E (ρ 3) x (ρ 4)/\IP E x y (ρ 0)/\RH E (ρ 1) x y) ∨
  IP E (ρ 4) (ρ 5) (ρ 0)) :=
  SP.or
   (SP.ex 0 (SP.ex 0
    (SP.and (SP.ma (fs 0) (f2 2) (by decide))
     (SP.and (SP.rs (f2 3) (fs 0) (f2 4) (by decide) (by decide))
      (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
       (SP.rh (f2 1) (fs 0) 0 (by decide) (by decide)))))))
   (SP.ip 4 5 0 (by decide) (by decide))
 rcases hfP.cp hN ![π,W_1,R_1,u0,v0] with ⟨f_star,hf_star⟩
 have hf_rel : ∀ x y,RH E f_star x y ↔
  (E x W_1/\RS E R_1 x u0/\RH E π x y)\/(x = u0/\y = v0) := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hf_star p).mp hm with ⟨x',y',hx',hst',hp',hpi'⟩ | hp'
    · rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact o1 ⟨hx',hst',hpi'⟩
    · exact o2 (ip_inj hN.1 hp hp')
  · rintro (⟨hx,hst,hpi⟩ | ⟨rfl,rfl⟩)
    · rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hf_star p).mpr (o1 ⟨x,y,hx,hst,hp,hpi⟩)⟩
    · rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hf_star p).mpr (o2 hp)⟩
 have hpi_lt_v0 : ∀ x y,E x W_1->RS E R_1 x u0->RH E π x y →
  E y W_2/\RS E R_2 y v0 := by
  intro x y hxW hst hpi
  have hyW : E y W_2 := by
   rcases hpi with ⟨p,hp,hm⟩; rcases hdom p hm with ⟨_,_,_,hyW,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hyW
  refine ⟨hyW,?_,?_⟩
  · rcases hwo_2.2.1 y v0 hyW hv0W with h | h
    · exact h
    · rcases hdown2 x v0 y hv0W h hpi with ⟨u',hu'W,hu'pi⟩; exact (hv0_no ⟨u',hu'W,hu'pi⟩).elim
  · intro heq; subst heq; exact hv0_no ⟨x,hxW,hpi⟩
 have hpi_lt_u0 : ∀ x y,E y W_2->RS E R_2 y v0->RH E π x y →
  E x W_1/\RS E R_1 x u0 := by
  intro x y hyW hst hpi
  have hxW : E x W_1 := by
   rcases hpi with ⟨p,hp,hm⟩; rcases hdom p hm with ⟨_,_,hxW,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hxW
  refine ⟨hxW,?_,?_⟩
  · rcases hwo_1.2.1 x u0 hxW hu0W with h | h
    · exact h
    · rcases hdown1 u0 x y hu0W h hpi with ⟨v',hv'W,hv'pi⟩; exact (hu0_no ⟨v',hv'W,hv'pi⟩).elim
  · intro heq; subst heq; exact hu0_no ⟨y,hyW,hpi⟩
 have hiso_star : ISI E W_1 R_1 W_2 R_2 u0 v0 f_star := by
  refine ⟨hu0W,hv0W,?_,?_,?_,?_⟩
  · intro p hp; rcases (hf_star p).mp hp with ⟨x,y,hxW,hst,hp',hpi⟩ | hp'
    · have ⟨hyW,hyst⟩ := hpi_lt_v0 x y hxW hst hpi; exact ⟨x,y,hxW,hst.1,hyW,hyst.1,hp'⟩
    · exact ⟨u0,v0,hu0W,hwo_1.1.2.1 u0 hu0W,hv0W,hwo_2.1.2.1 v0 hv0W,hp'⟩
  · intro x hxW hxle
    by_cases hxu : x = u0
    · subst hxu; refine ⟨v0,⟨hv0W,hwo_2.1.2.1 v0 hv0W,(hf_rel x v0).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro y ⟨_,_,hfy⟩; rcases (hf_rel x y).mp hfy with ⟨_,hst,_⟩ | ⟨_,rfl⟩
      · exact (hst.2 rfl).elim
      · rfl
    · have hst : RS E R_1 x u0 := ⟨hxle,hxu⟩
      have hex : ∃ y,E y W_2/\RH E π x y := by
       by_contra hno; exact hst.2 (hwo_1.1.2.2.1 x u0 hxW hu0W hxle (hu0_least x hxW hno))
      rcases hex with ⟨y,hyW,hpi⟩; have ⟨_,hyst⟩ := hpi_lt_v0 x y hxW hst hpi; refine ⟨y,⟨hyW,hyst.1,(hf_rel x y).mpr (o1 ⟨hxW,hst,hpi⟩)⟩,?_⟩; rintro y' ⟨_,_,hfy'⟩; rcases (hf_rel x y').mp hfy' with ⟨_,_,hpi'⟩ | ⟨hxu',_⟩
      · exact hfunc x y' y hpi' hpi
      · exact (hxu hxu').elim
  · intro y hyW hyle
    by_cases hyv : y = v0
    · subst hyv; refine ⟨u0,⟨hu0W,hwo_1.1.2.1 u0 hu0W,(hf_rel u0 y).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro x ⟨_,_,hfx⟩; rcases (hf_rel x y).mp hfx with ⟨hxW,hst,hpi⟩ | ⟨rfl,_⟩
      · exact ((hpi_lt_v0 x y hxW hst hpi).2.2 rfl).elim
      · rfl
    · have hst : RS E R_2 y v0 := ⟨hyle,hyv⟩
      have hex : ∃ x,E x W_1/\RH E π x y := by
       by_contra hno; exact hst.2 (hwo_2.1.2.2.1 y v0 hyW hv0W hyle (hv0_least y hyW hno))
      rcases hex with ⟨x,hxW,hpi⟩; have ⟨_,hxst⟩ := hpi_lt_u0 x y hyW hst hpi; refine ⟨x,⟨hxW,hxst.1,(hf_rel x y).mpr (o1 ⟨hxW,hxst,hpi⟩)⟩,?_⟩; rintro x' ⟨_,_,hfx'⟩; rcases (hf_rel x' y).mp hfx' with ⟨_,_,hpi'⟩ | ⟨_,hyv'⟩
      · exact hinj x' x y hpi' hpi
      · exact (hyv hyv').elim
  · intro x_1 x_2 y_1 y_2 h1 h2; rcases (hf_rel x_1 y_1).mp h1 with ⟨hx1W,hst1,hpi1⟩ | ⟨rfl,rfl⟩
    · rcases (hf_rel x_2 y_2).mp h2 with ⟨hx2W,hst2,hpi2⟩ | ⟨rfl,rfl⟩
      · exact hord x_1 x_2 y_1 y_2 hpi1 hpi2
      · have ⟨_,hy1st⟩ := hpi_lt_v0 x_1 y_1 hx1W hst1 hpi1; exact ⟨fun _=>hy1st.1,fun _=>hst1.1⟩
    · rcases (hf_rel x_2 y_2).mp h2 with ⟨hx2W,hst2,hpi2⟩ | ⟨rfl,rfl⟩
      · have ⟨hy2W,hy2st⟩ := hpi_lt_v0 x_2 y_2 hx2W hst2 hpi2; exact ⟨fun h=>(hst2.2 (hwo_1.1.2.2.1 x_2 x_1 hx2W hu0W hst2.1 h)).elim, fun h=>(hy2st.2 (hwo_2.1.2.2.1 y_2 y_1 hy2W hv0W hy2st.1 h)).elim⟩
      · exact ⟨fun _=>hwo_2.1.2.1 _ hv0W,fun _=>hwo_1.1.2.1 _ hu0W⟩
 exact hu0_no ⟨v0,hv0W,(hπ_rel u0 v0).mpr ⟨f_star,hiso_star⟩⟩
lemma SP.fex {n k : ℕ} {τ : Fin n->ℤ} {P : Fin k->(Fin n->M)->Prop}
 (hP : ∀ i : Fin k,SP E τ (P i)) :
 SP E τ (fun ρ=>∃ i : Fin k,P i ρ) := by
 induction k with
 | zero =>
  exact SP.congr (fun _=>by simp) SP.bot
 | succ m ih =>
  have h1 := hP 0; have h2 := ih (fun j=>hP j.succ); refine SP.congr (fun ρ=>?_) (SP.or h1 h2); constructor
  · rintro (h | ⟨j,hj⟩)
    · exact ⟨0,h⟩
    · exact ⟨j.succ,hj⟩
  · rintro ⟨i,hi⟩; exact Fin.cases (o1) (fun j h=>o2 ⟨j,h⟩) i hi
lemma nfu_dua (hN : IsNFUModel M E)
 {L rL a b c W rW w_1 w_2 gx_1 gy_1 gz_1 gx_2 gy_2 gz_2 : M}
 (hcl : ICL E L rL) (hwo : IWO E W rW)
 (hs1 : DSU E L rL a b c W rW w_1 gx_1 gy_1 gz_1)
 (hs2 : DSU E L rL a b c W rW w_2 gx_2 gy_2 gz_2)
 (hw12 : RH E rW w_1 w_2) :
 ∀ u : M,E u W->RH E rW u w_1 →
  (∀ t_1 t_2 : M,RH E gx_1 u t_1->RH E gx_2 u t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gy_1 u t_1->RH E gy_2 u t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gz_1 u t_1->RH E gz_2 u t_2->t_1 = t_2) := by
 refine dsu_ag hN.1 hcl hwo.1 hwo.2.1 hs1 hs2 hw12 ?_; intro hex
 have hP : SP E ![0,3,0,3,3,3,3,3,3] (fun ρ =>
  RH E (ρ 1) (ρ 0) (ρ 2) ∧
  ∃ t_1 t_2 : M,((RH E (ρ 3) (ρ 0) t_1/\RH E (ρ 4) (ρ 0) t_2) ∨ (RH E (ρ 5) (ρ 0) t_1/\RH E (ρ 6) (ρ 0) t_2) ∨ (RH E (ρ 7) (ρ 0) t_1/\RH E (ρ 8) (ρ 0) t_2))/\t_1 ≠ t_2) :=
  SP.and
   (SP.rh 1 0 2 (by decide) (by decide))
   (SP.ex 0 (SP.ex 0 (SP.and (SP.or
    (SP.and (SP.rh (f2 3) (f2 0) (fs 0) (by decide) (by decide))
     (SP.rh (f2 4) (f2 0) 0 (by decide) (by decide)))
    (SP.or
     (SP.and (SP.rh (f2 5) (f2 0) (fs 0) (by decide) (by decide))
      (SP.rh (f2 6) (f2 0) 0 (by decide) (by decide)))
     (SP.and (SP.rh (f2 7) (f2 0) (fs 0) (by decide) (by decide))
      (SP.rh (f2 8) (f2 0) 0 (by decide) (by decide)))))
    (SP.not (SP.eq (fs 0) 0 (by decide))))))
 rcases nfu_min hN hwo hP ![rW,w_1,gx_1,gx_2,gy_1,gy_2,gz_1,gz_2] hex with ⟨m,hmW,⟨hmle,hmd⟩,hleast⟩; exact ⟨m,⟨hmW,hmle,hmd⟩,fun v hvW hvle hvd=>hleast v hvW ⟨hvle,hvd⟩⟩
lemma nfu_dse (hN : IsNFUModel M E)
 {L rL a b c W rW : M}
 (hcl : ICL E L rL) (haL : E a L) (hbL : E b L) (hcL : E c L)
 (hwo : IWO E W rW) :
 ∃ gx gy gz : M,DS E L rL a b c W rW gx gy gz := by
 have hgood : ∀ w : M,E w W →
  ∃ gx gy gz : M,DSU E L rL a b c W rW w gx gy gz := by
  by_contra hbad; push Not at hbad
  have hP : SP E ![0,1,3,0,0,0,1,3] (fun ρ =>
   ¬ ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 0) gx gy gz) :=
   SP.not (SP.ex 3 (SP.ex 3 (SP.ex 3 (SP.idsu (f3 1) (f3 2) (f3 3) (f3 4) (f3 5) (f3 6) (f3 7) (f3 0) (f2 0) (fs 0) 0
    ⟨by decide,by decide,by decide⟩
    ⟨by decide,by decide⟩
    ⟨by decide,by decide,by decide,by decide,by decide⟩))))
  rcases nfu_min hN hwo hP ![L,rL,a,b,c,W,rW] (by simpa using hbad) with ⟨ws,hwW,hw_no,hw_least⟩
  have hprev : ∀ v : M,E v W->RS E rW v ws →
   ∃ gx gy gz : M,DSU E L rL a b c W rW v gx gy gz := by
   intro v hvW hst; by_contra hno; exact hst.2 (hwo.1.2.2.1 v ws hvW hwW hst.1 (hw_least v hvW hno))
  rcases o_tri hwo.1 hwo.2.1 hwW with h0 | ⟨v,hvW,his⟩ | hlim
  ·
   rcases nfu_pr hN ws a with ⟨pa,hpa⟩; rcases nfu_pr hN ws b with ⟨pb,hpb⟩; rcases nfu_pr hN ws c with ⟨pc,hpc⟩; rcases nfu_sg hN pa with ⟨gx,hgx⟩; rcases nfu_sg hN pb with ⟨gy,hgy⟩; rcases nfu_sg hN pc with ⟨gz,hgz⟩
   have hrel1 : ∀ f p0 x0,(∀ p,E p f↔p = p0)->IP E ws x0 p0 →
    ∀ u t,RH E f u t↔u = ws/\t = x0 := by
    intro f p0 x0 hf hp0 u t; constructor
    · rintro ⟨p,hp,hm⟩; rw [(hf p).mp hm] at hp; exact ip_inj hN.1 hp hp0
    · rintro ⟨rfl,rfl⟩; exact ⟨p0,hp0,(hf p0).mpr rfl⟩
   apply hw_no; refine ⟨gx,gy,gz,hwW,?_,?_,?_,?_⟩
   · intro f hf; rcases hf with rfl | rfl | rfl
     · refine ⟨fun p hp=>⟨ws,a,hwW,hwo.1.2.1 ws hwW,haL,(hgx p).mp hp ▸ hpa⟩, fun u huW hule=>?_⟩; have hueq : u = ws := hwo.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst hueq; exact ⟨a,⟨haL,(hrel1 f pa a hgx hpa u a).mpr ⟨rfl,rfl⟩⟩, fun t ⟨_,ht⟩=>((hrel1 f pa a hgx hpa u t).mp ht).2⟩
     · refine ⟨fun p hp=>⟨ws,b,hwW,hwo.1.2.1 ws hwW,hbL,(hgy p).mp hp ▸ hpb⟩, fun u huW hule=>?_⟩; have hueq : u = ws := hwo.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst hueq; exact ⟨b,⟨hbL,(hrel1 f pb b hgy hpb u b).mpr ⟨rfl,rfl⟩⟩, fun t ⟨_,ht⟩=>((hrel1 f pb b hgy hpb u t).mp ht).2⟩
     · refine ⟨fun p hp=>⟨ws,c,hwW,hwo.1.2.1 ws hwW,hcL,(hgz p).mp hp ▸ hpc⟩, fun u huW hule=>?_⟩; have hueq : u = ws := hwo.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst hueq; exact ⟨c,⟨hcL,(hrel1 f pc c hgz hpc u c).mpr ⟨rfl,rfl⟩⟩, fun t ⟨_,ht⟩=>((hrel1 f pc c hgz hpc u t).mp ht).2⟩
   · intro w_0 hw_0; have heq := il_uq hwo.1 hw_0 h0; subst heq; exact ⟨(hrel1 gx pa a hgx hpa w_0 a).mpr ⟨rfl,rfl⟩, (hrel1 gy pb b hgy hpb w_0 b).mpr ⟨rfl,rfl⟩, (hrel1 gz pc c hgz hpc w_0 c).mpr ⟨rfl,rfl⟩⟩
   · intro u u' huW hu'W hu'le his'; have heq : u' = ws := hwo.1.2.2.1 u' ws hu'W hwW hu'le (h0.2 u' hu'W); subst heq; exact (his'.2.2.1.2 (hwo.1.2.2.1 u u' huW hu'W his'.2.2.1.1 (h0.2 u huW))).elim
   · intro u huW hule hlim'; have heq : u = ws := hwo.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst heq; rcases hlim'.2.1 with ⟨v',hv'W,hv'st⟩; exact (hv'st.2 (hwo.1.2.2.1 v' u hv'W huW hv'st.1 (h0.2 v' hv'W))).elim
  ·
   rcases hprev v hvW his.2.2.1 with ⟨gx,gy,gz,hspv⟩; rcases (hspv.2.1 gx (o1 rfl)).2 v hvW (hwo.1.2.1 v hvW) with ⟨xv,⟨hxvL,hxv⟩,_⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).2 v hvW (hwo.1.2.1 v hvW) with ⟨yv,⟨hyvL,hyv⟩,_⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).2 v hvW (hwo.1.2.1 v hvW) with ⟨zv,⟨hzvL,hzv⟩,_⟩; rcases (cl_jm hcl (nfu_up hN yv zv) hyvL hzvL).1 with ⟨j1,hj1⟩; rcases (cl_jm hcl (nfu_up hN xv j1) hxvL hj1.1).2 with ⟨xw,hxw⟩; rcases (cl_jm hcl (nfu_up hN zv xv) hzvL hxvL).1 with ⟨j2,hj2⟩; rcases (cl_jm hcl (nfu_up hN yv j2) hyvL hj2.1).2 with ⟨yw,hyw⟩; rcases (cl_jm hcl (nfu_up hN xv yv) hxvL hyvL).1 with ⟨j3,hj3⟩; rcases (cl_jm hcl (nfu_up hN zv j3) hzvL hj3.1).2 with ⟨zw,hzw⟩; rcases nfu_pr hN ws xw with ⟨px,hpx⟩; rcases nfu_pr hN ws yw with ⟨py,hpy⟩
   rcases nfu_pr hN ws zw with ⟨pz,hpz⟩; rcases nfu_sg hN px with ⟨spx,hspx⟩; rcases nfu_sg hN py with ⟨spy,hspy⟩; rcases nfu_sg hN pz with ⟨spz,hspz⟩; rcases nfu_un hN gx spx with ⟨gx',hgx'⟩; rcases nfu_un hN gy spy with ⟨gy',hgy'⟩; rcases nfu_un hN gz spz with ⟨gz',hgz'⟩
   have hrel_ext : ∀ (f f' p0 t0 : M),
    (∀ p,E p f'↔E p f\/p = p0)->IP E ws t0 p0 →
    ∀ u t,RH E f' u t↔RH E f u t\/(u = ws/\t = t0) := by
    intro f f' p0 t0 hf' hp0 u t; constructor
    · rintro ⟨p,hp,hm⟩; rcases (hf' p).mp hm with hmf | rfl
      · exact o1 ⟨p,hp,hmf⟩
      · exact o2 (ip_inj hN.1 hp hp0)
    · rintro (⟨p,hp,hmf⟩ | ⟨rfl,rfl⟩)
      · exact ⟨p,hp,(hf' p).mpr (o1 hmf)⟩
      · exact ⟨p0,hp0,(hf' p0).mpr (o2 rfl)⟩
   have hle_v_of_lt : ∀ u,E u W->RH E rW u ws->u ≠ ws->RH E rW u v := by
    intro u huW hule hne; rcases hwo.2.1 u v huW hvW with h | h
    · exact h
    · by_cases huv : u = v
      · rw [huv]; exact hwo.1.2.1 v hvW
      · have := his.2.2.2 u huW ⟨h,fun heq=>huv heq.symm⟩; exact (hne (hwo.1.2.2.1 u ws huW hwW hule this)).elim
   have hgx'_iff : ∀ p,E p gx'↔E p gx\/p = px := fun p=>by rw [hgx',hspx]
   have hgy'_iff : ∀ p,E p gy'↔E p gy\/p = py := fun p=>by rw [hgy',hspy]
   have hgz'_iff : ∀ p,E p gz'↔E p gz\/p = pz := fun p=>by rw [hgz',hspz]
   have hfunc_ext : ∀ (f f' p0 t0 : M),(f = gx\/f = gy\/f = gz) →
    (∀ p,E p f'↔E p f\/p = p0)->IP E ws t0 p0->E t0 L →
    (∀ p,E p f'->∃ u t,E u W/\RH E rW u ws/\E t L/\IP E u t p) ∧
    (∀ u,E u W->RH E rW u ws->∃! t,E t L/\RH E f' u t) := by
    intro f f' p0 t0 hfm hf' hp0 ht0L; have hf_dom := (hspv.2.1 f hfm).1; have hf_tot := (hspv.2.1 f hfm).2; refine ⟨fun p hp=>?_,fun u huW hule=>?_⟩
    · rcases (hf' p).mp hp with hmf | rfl
      · rcases hf_dom p hmf with ⟨u,t,huW,hule,htL,hpu⟩; exact ⟨u,t,huW,hwo.1.2.2.2 u v ws huW hvW hwW hule his.2.2.1.1,htL,hpu⟩
      · exact ⟨ws,t0,hwW,hwo.1.2.1 ws hwW,ht0L,hp0⟩
    · by_cases huw : u = ws
      · subst huw; refine ⟨t0,⟨ht0L,(hrel_ext f f' p0 t0 hf' hp0 u t0).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro t ⟨_,hft⟩; rcases (hrel_ext f f' p0 t0 hf' hp0 u t).mp hft with ⟨p,hp,hmf⟩ | ⟨_,rfl⟩
        · rcases hf_dom p hmf with ⟨u',_,hu'W,hu'le,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwo.1.2.2.1 v u hvW hwW his.2.2.1.1 hu'le)).elim
        · rfl
      · have hulev := hle_v_of_lt u huW hule huw; rcases hf_tot u huW hulev with ⟨t,⟨htL,hft⟩,huniq⟩; refine ⟨t,⟨htL,(hrel_ext f f' p0 t0 hf' hp0 u t).mpr (o1 hft)⟩,?_⟩; rintro t' ⟨ht'L,hft'⟩; rcases (hrel_ext f f' p0 t0 hf' hp0 u t').mp hft' with hft'f | ⟨heq,_⟩
        · exact huniq t' ⟨ht'L,hft'f⟩
        · exact (huw heq).elim
   apply hw_no; refine ⟨gx',gy',gz',hwW,?_,?_,?_,?_⟩
   · intro f hf; rcases hf with rfl | rfl | rfl
     · exact hfunc_ext gx f px xw (o1 rfl) hgx'_iff hpx hxw.1
     · exact hfunc_ext gy f py yw (o2 (o1 rfl)) hgy'_iff hpy hyw.1
     · exact hfunc_ext gz f pz zw (o2 (o2 rfl)) hgz'_iff hpz hzw.1
   · intro w_0 hw_0; rcases hspv.2.2.1 w_0 hw_0 with ⟨ha0,hb0,hc0⟩; exact ⟨(hrel_ext gx gx' px xw hgx'_iff hpx w_0 a).mpr (o1 ha0), (hrel_ext gy gy' py yw hgy'_iff hpy w_0 b).mpr (o1 hb0), (hrel_ext gz gz' pz zw hgz'_iff hpz w_0 c).mpr (o1 hc0)⟩
   · intro u u' huW hu'W hu'le his' x y z x' y' z' hx hy hz hx' hy' hz'
     by_cases hu'w : u' = ws
     · subst hu'w
       have huv : u = v := by
        rcases hwo.2.1 u v huW hvW with h1 | h2
        · by_cases hne : u = v
          · exact hne
          · have := his'.2.2.2 v hvW ⟨h1,hne⟩; exact (his.2.2.1.2 (hwo.1.2.2.1 v u' hvW hwW his.2.2.1.1 this)).elim
        · by_cases hne : v = u
          · exact hne.symm
          · have := his.2.2.2 u huW ⟨h2,hne⟩; exact (his'.2.2.1.2 (hwo.1.2.2.1 u u' huW hwW his'.2.2.1.1 this)).elim
       subst huv
       have hx_eq : x = xv := by
        rcases (hrel_ext gx gx' px xw hgx'_iff hpx u x).mp hx with h | ⟨heq,_⟩
        · rcases (hspv.2.1 gx (o1 rfl)).2 u huW (hwo.1.2.1 u huW) with ⟨t0,_,huniq⟩
          have hxL : E x L := by
           rcases h with ⟨p,hp,hm⟩; rcases (hspv.2.1 gx (o1 rfl)).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact htL
          exact (huniq x ⟨hxL,h⟩).trans (huniq xv ⟨hxvL,hxv⟩).symm
        · exact (his.2.2.1.2 heq).elim
       have hy_eq : y = yv := by
        rcases (hrel_ext gy gy' py yw hgy'_iff hpy u y).mp hy with h | ⟨heq,_⟩
        · rcases (hspv.2.1 gy (o2 (o1 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t0,_,huniq⟩
          have hyL : E y L := by
           rcases h with ⟨p,hp,hm⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact htL
          exact (huniq y ⟨hyL,h⟩).trans (huniq yv ⟨hyvL,hyv⟩).symm
        · exact (his.2.2.1.2 heq).elim
       have hz_eq : z = zv := by
        rcases (hrel_ext gz gz' pz zw hgz'_iff hpz u z).mp hz with h | ⟨heq,_⟩
        · rcases (hspv.2.1 gz (o2 (o2 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t0,_,huniq⟩
          have hzL : E z L := by
           rcases h with ⟨p,hp,hm⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact htL
          exact (huniq z ⟨hzL,h⟩).trans (huniq zv ⟨hzvL,hzv⟩).symm
        · exact (his.2.2.1.2 heq).elim
       have hx'_eq : x' = xw := by
        rcases (hrel_ext gx gx' px xw hgx'_iff hpx u' x').mp hx' with ⟨p,hp,hm⟩ | ⟨_,rfl⟩
        · rcases (hspv.2.1 gx (o1 rfl)).1 p hm with ⟨u1,_,_,hu1le,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwo.1.2.2.1 u u' hvW hwW his.2.2.1.1 hu1le)).elim
        · rfl
       have hy'_eq : y' = yw := by
        rcases (hrel_ext gy gy' py yw hgy'_iff hpy u' y').mp hy' with ⟨p,hp,hm⟩ | ⟨_,rfl⟩
        · rcases (hspv.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨u1,_,_,hu1le,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwo.1.2.2.1 u u' hvW hwW his.2.2.1.1 hu1le)).elim
        · rfl
       have hz'_eq : z' = zw := by
        rcases (hrel_ext gz gz' pz zw hgz'_iff hpz u' z').mp hz' with ⟨p,hp,hm⟩ | ⟨_,rfl⟩
        · rcases (hspv.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨u1,_,_,hu1le,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwo.1.2.2.1 u u' hvW hwW his.2.2.1.1 hu1le)).elim
        · rfl
       subst hx_eq; subst hy_eq; subst hz_eq; subst hx'_eq; subst hy'_eq; subst hz'_eq; exact ⟨⟨j1,hj1,hxw⟩,⟨j2,hj2,hyw⟩,⟨j3,hj3,hzw⟩⟩
     · have hu'v := hle_v_of_lt u' hu'W hu'le hu'w; have huw : u ≠ ws := fun heq=>hu'w (hwo.1.2.2.1 u' ws hu'W hwW hu'le (heq ▸ his'.2.2.1.1)); have hx0 := ((hrel_ext gx gx' px xw hgx'_iff hpx u x).mp hx).resolve_right (fun h=>huw h.1); have hy0 := ((hrel_ext gy gy' py yw hgy'_iff hpy u y).mp hy).resolve_right (fun h=>huw h.1); have hz0 := ((hrel_ext gz gz' pz zw hgz'_iff hpz u z).mp hz).resolve_right (fun h=>huw h.1); have hx'0 := ((hrel_ext gx gx' px xw hgx'_iff hpx u' x').mp hx').resolve_right (fun h=>hu'w h.1); have hy'0 := ((hrel_ext gy gy' py yw hgy'_iff hpy u' y').mp hy').resolve_right (fun h=>hu'w h.1); have hz'0 := ((hrel_ext gz gz' pz zw hgz'_iff hpz u' z').mp hz').resolve_right (fun h=>hu'w h.1)
       exact hspv.2.2.2.1 u u' huW hu'W hu'v his' x y z x' y' z' hx0 hy0 hz0 hx'0 hy'0 hz'0
   · intro u huW hule hlim'; have huw : u ≠ ws := fun heq=>hlim'.2.2 v hvW (heq ▸ his.2.2.1) (heq ▸ his); have huv := hle_v_of_lt u huW hule huw; rcases hspv.2.2.2.2 u huW huv hlim' with ⟨hlx,hly,hlz⟩
     have hlt_ne : ∀ u',E u' W->RS E rW u' u->u' ≠ ws := fun u' hu'W hst heq =>
      huw (hwo.1.2.2.1 u ws huW hwW hule (heq ▸ hst.1))
     refine ⟨fun t ht=>?_,fun t ht=>?_,fun t ht=>?_⟩
     · have ht0 := ((hrel_ext gx gx' px xw hgx'_iff hpx u t).mp ht).resolve_right (fun h=>huw h.1); exact ⟨fun u' hu'W hst tv htv=>(hlx t ht0).1 u' hu'W hst tv (((hrel_ext gx gx' px xw hgx'_iff hpx u' tv).mp htv).resolve_right (fun h=>hlt_ne u' hu'W hst h.1)), fun s hsL hsb=>(hlx t ht0).2 s hsL fun u' hu'W hst tv htv=>hsb u' hu'W hst tv ((hrel_ext gx gx' px xw hgx'_iff hpx u' tv).mpr (o1 htv))⟩
     · have ht0 := ((hrel_ext gy gy' py yw hgy'_iff hpy u t).mp ht).resolve_right (fun h=>huw h.1); exact ⟨fun u' hu'W hst tv htv=>(hly t ht0).1 u' hu'W hst tv (((hrel_ext gy gy' py yw hgy'_iff hpy u' tv).mp htv).resolve_right (fun h=>hlt_ne u' hu'W hst h.1)), fun s hsL hsb=>(hly t ht0).2 s hsL fun u' hu'W hst tv htv=>hsb u' hu'W hst tv ((hrel_ext gy gy' py yw hgy'_iff hpy u' tv).mpr (o1 htv))⟩
     · have ht0 := ((hrel_ext gz gz' pz zw hgz'_iff hpz u t).mp ht).resolve_right (fun h=>huw h.1); exact ⟨fun u' hu'W hst tv htv=>(hlz t ht0).1 u' hu'W hst tv (((hrel_ext gz gz' pz zw hgz'_iff hpz u' tv).mp htv).resolve_right (fun h=>hlt_ne u' hu'W hst h.1)), fun s hsL hsb=>(hlz t ht0).2 s hsL fun u' hu'W hst tv htv=>hsb u' hu'W hst tv ((hrel_ext gz gz' pz zw hgz'_iff hpz u' tv).mpr (o1 htv))⟩
  ·
   have hglue : ∀ cIdx : Fin 3,
    ∃ A G : M,
     (∀ t : M,E t A↔∃ u : M,E u W/\RS E rW u ws ∧ ∃ gx gy gz : M,DSU E L rL a b c W rW u gx gy gz ∧ RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t) ∧
     (∀ p : M,E p G↔∃ u t : M,E u W/\RS E rW u ws/\IP E u t p ∧ ∃ gx gy gz : M,DSU E L rL a b c W rW u gx gy gz ∧
      RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t) := by
    intro cIdx
    have hAP : SP E ![0,1,3,0,0,0,1,3,0] (fun ρ =>
     ∃ u : M,E u (ρ 6)/\RS E (ρ 7) u (ρ 8) ∧
      ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
       RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u (ρ 0)) := by
     have mk : ∀ (gIdx : Fin 13),
      (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 0 (![0,1,3,0,0,0,1,3,0] : Fin 9->ℤ)))) (f3 0) + 3 = Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 0 (![0,1,3,0,0,0,1,3,0] : Fin 9->ℤ)))) gIdx) →
      SP E ![0,1,3,0,0,0,1,3,0] (fun ρ : Fin 9->M =>
       ∃ u : M,E u (ρ 6)/\RS E (ρ 7) u (ρ 8) ∧
        ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
         RH E (Fin.cons (α := fun _=>M) gz (Fin.cons (α := fun _=>M) gy (Fin.cons (α := fun _=>M) gx (Fin.cons (α := fun _=>M) u ρ))) gIdx) u (ρ 0)) := by
      intro gIdx hg
      exact SP.ex 0 (SP.and
       (SP.ma 0 (fs 6) (by decide))
       (SP.and
        (SP.rs (fs 7) 0 (fs 8) (by decide) (by decide))
        (SP.ex 3 (SP.ex 3 (SP.ex 3 (SP.and (SP.idsu (f4 1) (f4 2) (f4 3) (f4 4) (f4 5) (f4 6) (f4 7) (f3 0) (f2 0) (fs 0) 0
         ⟨by decide,by decide,by decide⟩
         ⟨by decide,by decide⟩
         ⟨by decide,by decide,by decide,by decide,by decide⟩)
         (SP.rh gIdx (f3 0) (f4 0) (by decide) hg)))))))
     fin_cases cIdx
     · exact mk (f2 0) (by decide)
     · exact mk (fs 0) (by decide)
     · exact mk 0 (by decide)
    have hGP : SP E ![2,1,3,0,0,0,1,3,0] (fun ρ =>
     ∃ u t : M,E u (ρ 6)/\RS E (ρ 7) u (ρ 8)/\IP E u t (ρ 0) ∧
      ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
       RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t) := by
     have mk : ∀ (gIdx : Fin 14),
      (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 0 (Fin.cons (α := fun _=>ℤ) 0 (![2,1,3,0,0,0,1,3,0] : Fin 9->ℤ))))) (f4 0) + 3 = Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 0 (Fin.cons (α := fun _=>ℤ) 0 (![2,1,3,0,0,0,1,3,0] : Fin 9->ℤ))))) gIdx) →
      SP E ![2,1,3,0,0,0,1,3,0] (fun ρ : Fin 9->M =>
       ∃ u t : M,E u (ρ 6)/\RS E (ρ 7) u (ρ 8)/\IP E u t (ρ 0) ∧
        ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
         RH E (Fin.cons (α := fun _=>M) gz (Fin.cons (α := fun _=>M) gy (Fin.cons (α := fun _=>M) gx (Fin.cons (α := fun _=>M) t (Fin.cons (α := fun _=>M) u ρ)))) gIdx) u t) := by
      intro gIdx hg
      exact SP.ex 0 (SP.ex 0 (SP.and
       (SP.ma (fs 0) (f2 6) (by decide))
       (SP.and
        (SP.rs (f2 7) (fs 0) (f2 8) (by decide) (by decide))
        (SP.and
         (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
         (SP.ex 3 (SP.ex 3 (SP.ex 3 (SP.and (SP.idsu (f5 1) (f5 2) (f5 3) (f5 4) (f5 5) (f5 6) (f5 7) (f4 0) (f2 0) (fs 0) 0
          ⟨by decide,by decide,by decide⟩
          ⟨by decide,by decide⟩
          ⟨by decide,by decide,by decide,by decide,by decide⟩)
          (SP.rh gIdx (f4 0) (f3 0) (by decide) hg)))))))))
     fin_cases cIdx
     · exact mk (f2 0) (by decide)
     · exact mk (fs 0) (by decide)
     · exact mk 0 (by decide)
    rcases hAP.cp hN ![L,rL,a,b,c,W,rW,ws] with ⟨A,hA⟩; rcases hGP.cp hN ![L,rL,a,b,c,W,rW,ws] with ⟨G,hG⟩; refine ⟨A,G,fun t=>(hA t).trans (by fin_cases cIdx <;> rfl),fun p=>(hG p).trans (by fin_cases cIdx <;> rfl)⟩
   rcases hglue 0 with ⟨Ax,Gx0,hAx,hGx0⟩; rcases hglue 1 with ⟨Ay,Gy0,hAy,hGy0⟩; rcases hglue 2 with ⟨Az,Gz0,hAz,hGz0⟩
   have hAxL : IS E Ax L := fun t ht=>by
    rcases (hAx t).mp ht with ⟨u,_,_,gx,gy,gz,hspu,⟨p,hp,hm⟩⟩; rcases (hspu.2.1 gx (o1 rfl)).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact htL
   have hAyL : IS E Ay L := fun t ht=>by
    rcases (hAy t).mp ht with ⟨u,_,_,gx,gy,gz,hspu,⟨p,hp,hm⟩⟩; rcases (hspu.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact htL
   have hAzL : IS E Az L := fun t ht=>by
    rcases (hAz t).mp ht with ⟨u,_,_,gx,gy,gz,hspu,⟨p,hp,hm⟩⟩; rcases (hspu.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact htL
   rcases hcl.2.2 Ax hAxL with ⟨tx,htx_glb⟩; rcases hcl.2.2 Ay hAyL with ⟨ty,hty_glb⟩; rcases hcl.2.2 Az hAzL with ⟨tz,htz_glb⟩; rcases nfu_pr hN ws tx with ⟨px,hpx⟩; rcases nfu_pr hN ws ty with ⟨py,hpy⟩; rcases nfu_pr hN ws tz with ⟨pz,hpz⟩; rcases nfu_sg hN px with ⟨spx,hspx⟩; rcases nfu_sg hN py with ⟨spy,hspy⟩; rcases nfu_sg hN pz with ⟨spz,hspz⟩; rcases nfu_un hN Gx0 spx with ⟨Gx,hGx⟩; rcases nfu_un hN Gy0 spy with ⟨Gy,hGy⟩; rcases nfu_un hN Gz0 spz with ⟨Gz,hGz⟩
   have hGrel : ∀ (cIdx : Fin 3) (G0 G p0 t0 : M),
    (∀ p,E p G0↔∃ u t,E u W/\RS E rW u ws/\IP E u t p ∧ ∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t) →
    (∀ p,E p G↔E p G0\/p = p0)->IP E ws t0 p0 →
    ∀ u t,RH E G u t ↔ (E u W/\RS E rW u ws ∧ ∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t) ∨
     (u = ws/\t = t0) := by
    intro cIdx G0 G p0 t0 hG0 hG hp0 u t; constructor
    · rintro ⟨p,hp,hm⟩; rcases (hG p).mp hm with hm0 | rfl
      · rcases (hG0 p).mp hm0 with ⟨u',t',hu',hst',hp',rest⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact o1 ⟨hu',hst',rest⟩
      · exact o2 (ip_inj hN.1 hp hp0)
    · rintro (⟨hu,hst,rest⟩ | ⟨rfl,rfl⟩)
      · rcases nfu_pr hN u t with ⟨p,hp⟩; exact ⟨p,hp,(hG p).mpr (o1 ((hG0 p).mpr ⟨u,t,hu,hst,hp,rest⟩))⟩
      · exact ⟨p0,hp0,(hG p0).mpr (o2 rfl)⟩
   have hGx_iff : ∀ p,E p Gx↔E p Gx0\/p = px := fun p=>by rw [hGx,hspx]
   have hGy_iff : ∀ p,E p Gy↔E p Gy0\/p = py := fun p=>by rw [hGy,hspy]
   have hGz_iff : ∀ p,E p Gz↔E p Gz0\/p = pz := fun p=>by rw [hGz,hspz]
   have hagree_local : ∀ u v gx gy gz,E u W->E v W->RH E rW u v->RS E rW v ws →
    DSU E L rL a b c W rW v gx gy gz →
    (∀ t,RH E Gx u t↔RH E gx u t) ∧
    (∀ t,RH E Gy u t↔RH E gy u t) ∧
    (∀ t,RH E Gz u t↔RH E gz u t) := by
    intro u v gx gy gz huW hvW huv hvst hspv; have hust : RS E rW u ws := ⟨hwo.1.2.2.2 u v ws huW hvW hwW huv hvst.1,fun heq=>hvst.2 (hwo.1.2.2.1 v ws hvW hwW hvst.1 (heq ▸ huv))⟩; refine ⟨fun t=>?_,fun t=>?_,fun t=>?_⟩
    · rw [hGrel 0 Gx0 Gx px tx hGx0 hGx_iff hpx u t]; constructor
      · rintro (⟨_,_,gx',gy',gz',hspu,ht'⟩ | ⟨heq,_⟩)
        · rcases (hspv.2.1 gx (o1 rfl)).2 u huW huv with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).1 t t0 ht' ht0
          rwa [heq]
        · exact (hust.2 heq).elim
      · intro ht; rcases hprev u huW hust with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gx' (o1 rfl)).2 u huW (hwo.1.2.1 u huW) with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).1 t0 t ht0 ht; exact o1 ⟨huW,hust,gx',gy',gz',hspu,heq ▸ ht0⟩
    · rw [hGrel 1 Gy0 Gy py ty hGy0 hGy_iff hpy u t]; constructor
      · rintro (⟨_,_,gx',gy',gz',hspu,ht'⟩ | ⟨heq,_⟩)
        · rcases (hspv.2.1 gy (o2 (o1 rfl))).2 u huW huv with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.1 t t0 ht' ht0
          rwa [heq]
        · exact (hust.2 heq).elim
      · intro ht; rcases hprev u huW hust with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.1 t0 t ht0 ht; exact o1 ⟨huW,hust,gx',gy',gz',hspu,heq ▸ ht0⟩
    · rw [hGrel 2 Gz0 Gz pz tz hGz0 hGz_iff hpz u t]; constructor
      · rintro (⟨_,_,gx',gy',gz',hspu,ht'⟩ | ⟨heq,_⟩)
        · rcases (hspv.2.1 gz (o2 (o2 rfl))).2 u huW huv with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.2 t t0 ht' ht0
          rwa [heq]
        · exact (hust.2 heq).elim
      · intro ht; rcases hprev u huW hust with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.2 t0 t ht0 ht; exact o1 ⟨huW,hust,gx',gy',gz',hspu,heq ▸ ht0⟩
   apply hw_no; refine ⟨Gx,Gy,Gz,hwW,?_,?_,?_,?_⟩
   · intro f hf; rcases hf with rfl | rfl | rfl
     · refine ⟨fun p hp=>?_,fun u huW hule=>?_⟩
       · rcases (hGx_iff p).mp hp with hm0 | rfl
         · rcases (hGx0 p).mp hm0 with ⟨u,t,huW,hst,hp',gx',gy',gz',hspu,ht'⟩
           have htL : E t L := by
            rcases ht' with ⟨q,hq,hqm⟩; rcases (hspu.2.1 gx' (o1 rfl)).1 q hqm with ⟨_,_,_,_,htL,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact htL
           exact ⟨u,t,huW,hst.1,htL,hp'⟩
         · exact ⟨ws,tx,hwW,hwo.1.2.1 ws hwW,htx_glb.1,hpx⟩
       · by_cases huw : u = ws
         · subst huw; refine ⟨tx,⟨htx_glb.1,(hGrel 0 Gx0 f px tx hGx0 hGx_iff hpx u tx).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro t ⟨_,ht⟩; rcases (hGrel 0 Gx0 f px tx hGx0 hGx_iff hpx u t).mp ht with ⟨_,hst,_⟩ | ⟨_,rfl⟩
           · exact (hst.2 rfl).elim
           · rfl
         · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gx' (o1 rfl)).2 u huW (hwo.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree_local u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) ⟨hule,huw⟩ hspu).1; exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩
     · refine ⟨fun p hp=>?_,fun u huW hule=>?_⟩
       · rcases (hGy_iff p).mp hp with hm0 | rfl
         · rcases (hGy0 p).mp hm0 with ⟨u,t,huW,hst,hp',gx',gy',gz',hspu,ht'⟩
           have htL : E t L := by
            rcases ht' with ⟨q,hq,hqm⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).1 q hqm with ⟨_,_,_,_,htL,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact htL
           exact ⟨u,t,huW,hst.1,htL,hp'⟩
         · exact ⟨ws,ty,hwW,hwo.1.2.1 ws hwW,hty_glb.1,hpy⟩
       · by_cases huw : u = ws
         · subst huw; refine ⟨ty,⟨hty_glb.1,(hGrel 1 Gy0 f py ty hGy0 hGy_iff hpy u ty).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro t ⟨_,ht⟩; rcases (hGrel 1 Gy0 f py ty hGy0 hGy_iff hpy u t).mp ht with ⟨_,hst,_⟩ | ⟨_,rfl⟩
           · exact (hst.2 rfl).elim
           · rfl
         · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree_local u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) ⟨hule,huw⟩ hspu).2.1; exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩
     · refine ⟨fun p hp=>?_,fun u huW hule=>?_⟩
       · rcases (hGz_iff p).mp hp with hm0 | rfl
         · rcases (hGz0 p).mp hm0 with ⟨u,t,huW,hst,hp',gx',gy',gz',hspu,ht'⟩
           have htL : E t L := by
            rcases ht' with ⟨q,hq,hqm⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).1 q hqm with ⟨_,_,_,_,htL,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact htL
           exact ⟨u,t,huW,hst.1,htL,hp'⟩
         · exact ⟨ws,tz,hwW,hwo.1.2.1 ws hwW,htz_glb.1,hpz⟩
       · by_cases huw : u = ws
         · subst huw; refine ⟨tz,⟨htz_glb.1,(hGrel 2 Gz0 f pz tz hGz0 hGz_iff hpz u tz).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro t ⟨_,ht⟩; rcases (hGrel 2 Gz0 f pz tz hGz0 hGz_iff hpz u t).mp ht with ⟨_,hst,_⟩ | ⟨_,rfl⟩
           · exact (hst.2 rfl).elim
           · rfl
         · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree_local u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) ⟨hule,huw⟩ hspu).2.2; exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩
   · intro w_0 hw_0
     have hw0st : RS E rW w_0 ws := by
      refine ⟨hw_0.2 ws hwW,fun heq=>?_⟩; rcases hlim.2.1 with ⟨v',hv'W,hv'st⟩; exact hv'st.2 (hwo.1.2.2.1 v' ws hv'W hwW hv'st.1 (heq ▸ hw_0.2 v' hv'W))
     rcases hprev w_0 hw_0.1 hw0st with ⟨gx',gy',gz',hsp0⟩; rcases hsp0.2.2.1 w_0 hw_0 with ⟨ha0,hb0,hc0⟩; have hloc := hagree_local w_0 w_0 gx' gy' gz' hw_0.1 hw_0.1 (hwo.1.2.1 w_0 hw_0.1) hw0st hsp0; exact ⟨(hloc.1 a).mpr ha0,(hloc.2.1 b).mpr hb0,(hloc.2.2 c).mpr hc0⟩
   · intro u u' huW hu'W hu'le his' x y z x' y' z' hx hy hz hx' hy' hz'; have hu'ne : u' ≠ ws := fun heq=>hlim.2.2 u huW (heq ▸ his'.2.2.1) (heq ▸ his'); rcases hprev u' hu'W ⟨hu'le,hu'ne⟩ with ⟨gx',gy',gz',hspu'⟩; have hloc_u := hagree_local u u' gx' gy' gz' huW hu'W his'.2.2.1.1 ⟨hu'le,hu'ne⟩ hspu'; have hloc_u' := hagree_local u' u' gx' gy' gz' hu'W hu'W (hwo.1.2.1 u' hu'W) ⟨hu'le,hu'ne⟩ hspu'
     exact hspu'.2.2.2.1 u u' huW hu'W (hwo.1.2.1 u' hu'W) his' x y z x' y' z'
      ((hloc_u.1 x).mp hx) ((hloc_u.2.1 y).mp hy) ((hloc_u.2.2 z).mp hz)
      ((hloc_u'.1 x').mp hx') ((hloc_u'.2.1 y').mp hy') ((hloc_u'.2.2 z').mp hz')
   · intro u huW hule hlim'
     by_cases huw : u = ws
     · subst huw; refine ⟨fun t ht=>?_,fun t ht=>?_,fun t ht=>?_⟩
       · have hteq : t = tx := by
          rcases (hGrel 0 Gx0 Gx px tx hGx0 hGx_iff hpx u t).mp ht with ⟨_,hst,_⟩ | ⟨_,rfl⟩
          · exact (hst.2 rfl).elim
          · rfl
         subst hteq; refine ⟨fun v hvW hst tv htv=>htx_glb.2.1 tv ((hAx tv).mpr ?_), fun s hsL hsb=>htx_glb.2.2 s hsL fun tv htvA=>?_⟩
         · rcases (hGrel 0 Gx0 Gx px t hGx0 hGx_iff hpx v tv).mp htv with ⟨_,_,rest⟩ | ⟨heq,_⟩
           · exact ⟨v,hvW,hst,rest⟩
           · exact (hst.2 heq).elim
         · rcases (hAx tv).mp htvA with ⟨v,hvW,hst,rest⟩; exact hsb v hvW hst tv ((hGrel 0 Gx0 Gx px t hGx0 hGx_iff hpx v tv).mpr (o1 ⟨hvW,hst,rest⟩))
       · have hteq : t = ty := by
          rcases (hGrel 1 Gy0 Gy py ty hGy0 hGy_iff hpy u t).mp ht with ⟨_,hst,_⟩ | ⟨_,rfl⟩
          · exact (hst.2 rfl).elim
          · rfl
         subst hteq; refine ⟨fun v hvW hst tv htv=>hty_glb.2.1 tv ((hAy tv).mpr ?_), fun s hsL hsb=>hty_glb.2.2 s hsL fun tv htvA=>?_⟩
         · rcases (hGrel 1 Gy0 Gy py t hGy0 hGy_iff hpy v tv).mp htv with ⟨_,_,rest⟩ | ⟨heq,_⟩
           · exact ⟨v,hvW,hst,rest⟩
           · exact (hst.2 heq).elim
         · rcases (hAy tv).mp htvA with ⟨v,hvW,hst,rest⟩; exact hsb v hvW hst tv ((hGrel 1 Gy0 Gy py t hGy0 hGy_iff hpy v tv).mpr (o1 ⟨hvW,hst,rest⟩))
       · have hteq : t = tz := by
          rcases (hGrel 2 Gz0 Gz pz tz hGz0 hGz_iff hpz u t).mp ht with ⟨_,hst,_⟩ | ⟨_,rfl⟩
          · exact (hst.2 rfl).elim
          · rfl
         subst hteq; refine ⟨fun v hvW hst tv htv=>htz_glb.2.1 tv ((hAz tv).mpr ?_), fun s hsL hsb=>htz_glb.2.2 s hsL fun tv htvA=>?_⟩
         · rcases (hGrel 2 Gz0 Gz pz t hGz0 hGz_iff hpz v tv).mp htv with ⟨_,_,rest⟩ | ⟨heq,_⟩
           · exact ⟨v,hvW,hst,rest⟩
           · exact (hst.2 heq).elim
         · rcases (hAz tv).mp htvA with ⟨v,hvW,hst,rest⟩; exact hsb v hvW hst tv ((hGrel 2 Gz0 Gz pz t hGz0 hGz_iff hpz v tv).mpr (o1 ⟨hvW,hst,rest⟩))
     · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; have hloc_u := hagree_local u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) ⟨hule,huw⟩ hspu; rcases hspu.2.2.2.2 u huW (hwo.1.2.1 u huW) hlim' with ⟨hlx,hly,hlz⟩; refine ⟨fun t ht=>?_,fun t ht=>?_,fun t ht=>?_⟩
       · refine ⟨fun v hvW hst tv htv=>(hlx t ((hloc_u.1 t).mp ht)).1 v hvW hst tv (((hagree_local v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).1 tv).mp htv),
          fun s hsL hsb=>(hlx t ((hloc_u.1 t).mp ht)).2 s hsL fun v hvW hst tv htv =>
           hsb v hvW hst tv (((hagree_local v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).1 tv).mpr htv)⟩
       · refine ⟨fun v hvW hst tv htv=>(hly t ((hloc_u.2.1 t).mp ht)).1 v hvW hst tv (((hagree_local v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.1 tv).mp htv),
          fun s hsL hsb=>(hly t ((hloc_u.2.1 t).mp ht)).2 s hsL fun v hvW hst tv htv =>
           hsb v hvW hst tv (((hagree_local v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.1 tv).mpr htv)⟩
       · refine ⟨fun v hvW hst tv htv=>(hlz t ((hloc_u.2.2 t).mp ht)).1 v hvW hst tv (((hagree_local v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.2 tv).mp htv),
          fun s hsL hsb=>(hlz t ((hloc_u.2.2 t).mp ht)).2 s hsL fun v hvW hst tv htv =>
           hsb v hvW hst tv (((hagree_local v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.2 tv).mpr htv)⟩
 have hglobal : ∀ cIdx : Fin 3,
  ∃ G : M,∀ p : M,E p G↔∃ u t : M,E u W/\IP E u t p ∧
   ∃ gx gy gz : M,DSU E L rL a b c W rW u gx gy gz ∧
    RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t := by
  intro cIdx
  have hGP : SP E ![2,1,3,0,0,0,1,3] (fun ρ =>
   ∃ u t : M,E u (ρ 6)/\IP E u t (ρ 0) ∧
    ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
     RH E (match cIdx with | 0=>gx | 1=>gy | 2=>gz) u t) := by
   have mk : ∀ (gIdx : Fin 13),
    (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 0 (Fin.cons (α := fun _=>ℤ) 0 (![2,1,3,0,0,0,1,3] : Fin 8->ℤ))))) (f4 0) + 3 = Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 3 (Fin.cons (α := fun _=>ℤ) 0 (Fin.cons (α := fun _=>ℤ) 0 (![2,1,3,0,0,0,1,3] : Fin 8->ℤ))))) gIdx) →
    SP E ![2,1,3,0,0,0,1,3] (fun ρ : Fin 8->M =>
     ∃ u t : M,E u (ρ 6)/\IP E u t (ρ 0) ∧
      ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
       RH E (Fin.cons (α := fun _=>M) gz (Fin.cons (α := fun _=>M) gy (Fin.cons (α := fun _=>M) gx (Fin.cons (α := fun _=>M) t (Fin.cons (α := fun _=>M) u ρ)))) gIdx) u t) := by
    intro gIdx hg
    exact SP.ex 0 (SP.ex 0 (SP.and
     (SP.ma (fs 0) (f2 6) (by decide))
     (SP.and
      (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
      (SP.ex 3 (SP.ex 3 (SP.ex 3 (SP.and (SP.idsu (f5 1) (f5 2) (f5 3) (f5 4) (f5 5) (f5 6) (f5 7) (f4 0) (f2 0) (fs 0) 0
       ⟨by decide,by decide,by decide⟩
       ⟨by decide,by decide⟩
       ⟨by decide,by decide,by decide,by decide,by decide⟩)
       (SP.rh gIdx (f4 0) (f3 0) (by decide) hg))))))))
   fin_cases cIdx
   · exact mk (f2 0) (by decide)
   · exact mk (fs 0) (by decide)
   · exact mk 0 (by decide)
  rcases hGP.cp hN ![L,rL,a,b,c,W,rW] with ⟨G,hG⟩; exact ⟨G,fun p=>by simpa using hG p⟩
 rcases hglobal 0 with ⟨Gx,hGx⟩; rcases hglobal 1 with ⟨Gy,hGy⟩; rcases hglobal 2 with ⟨Gz,hGz⟩
 have hagree : ∀ u v gx gy gz,E u W->E v W->RH E rW u v →
  DSU E L rL a b c W rW v gx gy gz →
  (∀ t,RH E Gx u t↔RH E gx u t) ∧
  (∀ t,RH E Gy u t↔RH E gy u t) ∧
  (∀ t,RH E Gz u t↔RH E gz u t) := by
  intro u v gx gy gz huW hvW huv hspv; refine ⟨fun t=>?_,fun t=>?_,fun t=>?_⟩
  · constructor
    · rintro ⟨p,hp,hm⟩; rcases (hGx p).mp hm with ⟨u',t',_,hp',gx',gy',gz',hspu,ht'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; rcases (hspv.2.1 gx (o1 rfl)).2 u huW huv with ⟨t0,⟨_,ht0⟩,_⟩; rw [(nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).1 t t0 ht' ht0]; exact ht0
    · intro ht; rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gx' (o1 rfl)).2 u huW (hwo.1.2.1 u huW) with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).1 t0 t ht0 ht; rcases nfu_pr hN u t with ⟨p,hp⟩; exact ⟨p,hp,(hGx p).mpr ⟨u,t,huW,hp,gx',gy',gz',hspu,heq ▸ ht0⟩⟩
  · constructor
    · rintro ⟨p,hp,hm⟩; rcases (hGy p).mp hm with ⟨u',t',_,hp',gx',gy',gz',hspu,ht'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).2 u huW huv with ⟨t0,⟨_,ht0⟩,_⟩; rw [(nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.1 t t0 ht' ht0]; exact ht0
    · intro ht; rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.1 t0 t ht0 ht; rcases nfu_pr hN u t with ⟨p,hp⟩; exact ⟨p,hp,(hGy p).mpr ⟨u,t,huW,hp,gx',gy',gz',hspu,heq ▸ ht0⟩⟩
  · constructor
    · rintro ⟨p,hp,hm⟩; rcases (hGz p).mp hm with ⟨u',t',_,hp',gx',gy',gz',hspu,ht'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).2 u huW huv with ⟨t0,⟨_,ht0⟩,_⟩; rw [(nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.2 t t0 ht' ht0]; exact ht0
    · intro ht; rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t0,⟨_,ht0⟩,_⟩; have heq := (nfu_dua hN hcl hwo hspu hspv huv u huW (hwo.1.2.1 u huW)).2.2 t0 t ht0 ht; rcases nfu_pr hN u t with ⟨p,hp⟩; exact ⟨p,hp,(hGz p).mpr ⟨u,t,huW,hp,gx',gy',gz',hspu,heq ▸ ht0⟩⟩
 refine ⟨Gx,Gy,Gz,?_,?_,?_,?_,?_,?_⟩
 · refine ⟨fun p hp=>?_,fun u huW=>?_⟩
   · rcases (hGx p).mp hp with ⟨u,t,huW,hp',gx',gy',gz',hspu,⟨q,hq,hqm⟩⟩; rcases (hspu.2.1 gx' (o1 rfl)).1 q hqm with ⟨_,_,_,_,htL,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact ⟨u,t,huW,htL,hp'⟩
   · rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gx' (o1 rfl)).2 u huW (hwo.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hl := (hagree u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) hspu).1; exact ⟨t,⟨htL,(hl t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hl t').mp ht'⟩⟩
 · refine ⟨fun p hp=>?_,fun u huW=>?_⟩
   · rcases (hGy p).mp hp with ⟨u,t,huW,hp',gx',gy',gz',hspu,⟨q,hq,hqm⟩⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).1 q hqm with ⟨_,_,_,_,htL,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact ⟨u,t,huW,htL,hp'⟩
   · rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hl := (hagree u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) hspu).2.1; exact ⟨t,⟨htL,(hl t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hl t').mp ht'⟩⟩
 · refine ⟨fun p hp=>?_,fun u huW=>?_⟩
   · rcases (hGz p).mp hp with ⟨u,t,huW,hp',gx',gy',gz',hspu,⟨q,hq,hqm⟩⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).1 q hqm with ⟨_,_,_,_,htL,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact ⟨u,t,huW,htL,hp'⟩
   · rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).2 u huW (hwo.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hl := (hagree u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) hspu).2.2; exact ⟨t,⟨htL,(hl t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hl t').mp ht'⟩⟩
 · intro w_0 hw_0; rcases hgood w_0 hw_0.1 with ⟨gx',gy',gz',hsp0⟩; rcases hsp0.2.2.1 w_0 hw_0 with ⟨ha0,hb0,hc0⟩; have hl := hagree w_0 w_0 gx' gy' gz' hw_0.1 hw_0.1 (hwo.1.2.1 w_0 hw_0.1) hsp0; exact ⟨(hl.1 a).mpr ha0,(hl.2.1 b).mpr hb0,(hl.2.2 c).mpr hc0⟩
 · intro u u' huW hu'W his x y z x' y' z' hx hy hz hx' hy' hz'; rcases hgood u' hu'W with ⟨gx',gy',gz',hspu'⟩; have hlu := hagree u u' gx' gy' gz' huW hu'W his.2.2.1.1 hspu'; have hlu' := hagree u' u' gx' gy' gz' hu'W hu'W (hwo.1.2.1 u' hu'W) hspu'
   exact hspu'.2.2.2.1 u u' huW hu'W (hwo.1.2.1 u' hu'W) his x y z x' y' z'
    ((hlu.1 x).mp hx) ((hlu.2.1 y).mp hy) ((hlu.2.2 z).mp hz)
    ((hlu'.1 x').mp hx') ((hlu'.2.1 y').mp hy') ((hlu'.2.2 z').mp hz')
 · intro u huW hlim; rcases hgood u huW with ⟨gx',gy',gz',hspu⟩; have hlu := hagree u u gx' gy' gz' huW huW (hwo.1.2.1 u huW) hspu; rcases hspu.2.2.2.2 u huW (hwo.1.2.1 u huW) hlim with ⟨hlx,hly,hlz⟩; refine ⟨fun t ht=>?_,fun t ht=>?_,fun t ht=>?_⟩
   · exact ⟨fun v hvW hst tv htv=>(hlx t ((hlu.1 t).mp ht)).1 v hvW hst tv (((hagree v u gx' gy' gz' hvW huW hst.1 hspu).1 tv).mp htv), fun s hsL hsb=>(hlx t ((hlu.1 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree v u gx' gy' gz' hvW huW hst.1 hspu).1 tv).mpr htv)⟩
   · exact ⟨fun v hvW hst tv htv=>(hly t ((hlu.2.1 t).mp ht)).1 v hvW hst tv (((hagree v u gx' gy' gz' hvW huW hst.1 hspu).2.1 tv).mp htv), fun s hsL hsb=>(hly t ((hlu.2.1 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree v u gx' gy' gz' hvW huW hst.1 hspu).2.1 tv).mpr htv)⟩
   · exact ⟨fun v hvW hst tv htv=>(hlz t ((hlu.2.2 t).mp ht)).1 v hvW hst tv (((hagree v u gx' gy' gz' hvW huW hst.1 hspu).2.2 tv).mp htv), fun s hsL hsb=>(hlz t ((hlu.2.2 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree v u gx' gy' gz' hvW huW hst.1 hspu).2.2 tv).mpr htv)⟩
lemma nfu_dsa (hN : IsNFUModel M E)
 {L rL a b c W rW gx gy gz : M}
 (hcl : ICL E L rL) (hwo : IWO E W rW)
 (hsp : DS E L rL a b c W rW gx gy gz) :
 ∀ v u : M,E v W->E u W->RH E rW v u →
  (∀ tv tu : M,RH E gx v tv->RH E gx u tu->RH E rL tu tv) ∧
  (∀ tv tu : M,RH E gy v tv->RH E gy u tu->RH E rL tu tv) ∧
  (∀ tv tu : M,RH E gz v tv->RH E gz u tu->RH E rL tu tv) := by
 refine ds_an hN.1 hcl hwo.1 hwo.2.1 hsp ?_; intro v hvW hex
 have hP : SP E ![0,3,0,3,3,3,3] (fun ρ =>
  RH E (ρ 1) (ρ 2) (ρ 0) ∧
  ∃ tv tu : M,((RH E (ρ 3) (ρ 2) tv/\RH E (ρ 3) (ρ 0) tu) ∨ (RH E (ρ 4) (ρ 2) tv/\RH E (ρ 4) (ρ 0) tu) ∨ (RH E (ρ 5) (ρ 2) tv/\RH E (ρ 5) (ρ 0) tu))/\¬ RH E (ρ 6) tu tv) :=
  SP.and
   (SP.rh 1 2 0 (by decide) (by decide))
   (SP.ex 0 (SP.ex 0 (SP.and (SP.or
    (SP.and (SP.rh (f2 3) (f2 2) (fs 0) (by decide) (by decide))
     (SP.rh (f2 3) (f2 0) 0 (by decide) (by decide)))
    (SP.or
     (SP.and (SP.rh (f2 4) (f2 2) (fs 0) (by decide) (by decide))
      (SP.rh (f2 4) (f2 0) 0 (by decide) (by decide)))
     (SP.and (SP.rh (f2 5) (f2 2) (fs 0) (by decide) (by decide))
      (SP.rh (f2 5) (f2 0) 0 (by decide) (by decide)))))
    (SP.not (SP.rh (f2 6) 0 (fs 0) (by decide) (by decide))))))
 rcases nfu_min hN hwo hP ![rW,v,gx,gy,gz,rL] hex with ⟨m,hmW,⟨hmle,hmd⟩,hleast⟩; exact ⟨m,⟨hmW,hmle,hmd⟩,fun w hwW hwle hwd=>hleast w hwW ⟨hwle,hwd⟩⟩
lemma nfu_dsi (hN : IsNFUModel M E)
 {L rL a b c W_1 R_1 W_2 R_2 gx_1 gy_1 gz_1 gx_2 gy_2 gz_2 π : M}
 (hcl : ICL E L rL)
 (hwo_1 : IWO E W_1 R_1) (hwo_2 : IWO E W_2 R_2)
 (hsp_1 : DS E L rL a b c W_1 R_1 gx_1 gy_1 gz_1)
 (hsp_2 : DS E L rL a b c W_2 R_2 gx_2 gy_2 gz_2)
 (hdom : ∀ p : M,E p π->∃ u v : M,E u W_1/\E v W_2/\IP E u v p)
 (hfunc : ∀ u v_1 v_2 : M,RH E π u v_1->RH E π u v_2->v_1 = v_2)
 (hinj : ∀ u_1 u_2 v : M,RH E π u_1 v->RH E π u_2 v->u_1 = u_2)
 (hord : ∀ u_1 u_2 v_1 v_2 : M,RH E π u_1 v_1->RH E π u_2 v_2 → (RH E R_1 u_1 u_2↔RH E R_2 v_1 v_2))
 (hdown1 : ∀ u_1 u_2 v_2 : M,E u_1 W_1->RH E R_1 u_1 u_2->RH E π u_2 v_2 → ∃ v_1 : M,E v_1 W_2/\RH E π u_1 v_1)
 (hdown2 : ∀ u_2 v_1 v_2 : M,E v_1 W_2->RH E R_2 v_1 v_2->RH E π u_2 v_2 → ∃ u_1 : M,E u_1 W_1/\RH E π u_1 v_1) :
 ∀ u v : M,RH E π u v →
  (∀ t_1 t_2 : M,RH E gx_1 u t_1->RH E gx_2 v t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gy_1 u t_1->RH E gy_2 v t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gz_1 u t_1->RH E gz_2 v t_2->t_1 = t_2) := by
 by_contra hbad
 have hex : ∃ u : M,E u W_1/\∃ v t_1 t_2 : M,RH E π u v ∧
  ((RH E gx_1 u t_1/\RH E gx_2 v t_2) ∨ (RH E gy_1 u t_1/\RH E gy_2 v t_2) ∨
   (RH E gz_1 u t_1/\RH E gz_2 v t_2))/\t_1 ≠ t_2 := by
  by_contra hno; apply hbad; intro u v hpi
  have huW : E u W_1 := by
   rcases hpi with ⟨p,hp,hm⟩; rcases hdom p hm with ⟨_,_,huW,_,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact huW
  exact ⟨fun t_1 t_2 h1 h2=>by_contra fun hne=>hno ⟨u,huW,v,t_1,t_2,hpi,o1 ⟨h1,h2⟩,hne⟩, fun t_1 t_2 h1 h2=>by_contra fun hne=>hno ⟨u,huW,v,t_1,t_2,hpi,o2 (o1 ⟨h1,h2⟩),hne⟩, fun t_1 t_2 h1 h2=>by_contra fun hne=>hno ⟨u,huW,v,t_1,t_2,hpi,o2 (o2 ⟨h1,h2⟩),hne⟩⟩
 have hP : SP E ![0,3,3,3,3,3,3,3] (fun ρ =>
  ∃ v t_1 t_2 : M,RH E (ρ 1) (ρ 0) v ∧
   ((RH E (ρ 2) (ρ 0) t_1/\RH E (ρ 3) v t_2) ∨ (RH E (ρ 4) (ρ 0) t_1/\RH E (ρ 5) v t_2) ∨ (RH E (ρ 6) (ρ 0) t_1/\RH E (ρ 7) v t_2))/\t_1 ≠ t_2) :=
  SP.ex 0 (SP.ex 0 (SP.ex 0 (SP.and (SP.rh (f3 1) (f3 0) (f2 0)
   (by decide) (by decide))
   (SP.and (SP.or (SP.and
    (SP.rh (f3 2) (f3 0) (fs 0) (by decide) (by decide))
    (SP.rh (f3 3) (f2 0) 0 (by decide) (by decide)))
    (SP.or (SP.and
     (SP.rh (f3 4) (f3 0) (fs 0) (by decide) (by decide))
     (SP.rh (f3 5) (f2 0) 0 (by decide) (by decide)))
     (SP.and
      (SP.rh (f3 6) (f3 0) (fs 0) (by decide) (by decide))
      (SP.rh (f3 7) (f2 0) 0 (by decide) (by decide)))))
    (SP.not (SP.eq (fs 0) 0 (by decide)))))))
 rcases nfu_min hN hwo_1 hP ![π,gx_1,gx_2,gy_1,gy_2,gz_1,gz_2] hex with ⟨u,huW,⟨v,t_1,t_2,hpi,hcases,hne⟩,hleast⟩
 have hvW : E v W_2 := by
  rcases hpi with ⟨p,hp,hm⟩; rcases hdom p hm with ⟨_,_,_,hvW,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hvW
 have hprev : ∀ u' v',E u' W_1->RS E R_1 u' u->RH E π u' v' →
  (∀ s_1 s_2,RH E gx_1 u' s_1->RH E gx_2 v' s_2->s_1 = s_2) ∧
  (∀ s_1 s_2,RH E gy_1 u' s_1->RH E gy_2 v' s_2->s_1 = s_2) ∧
  (∀ s_1 s_2,RH E gz_1 u' s_1->RH E gz_2 v' s_2->s_1 = s_2) := by
  intro u' v' hu'W hst hpi'
  have hnot : ¬ ∃ w s_1 s_2,RH E π u' w ∧
   ((RH E gx_1 u' s_1/\RH E gx_2 w s_2) ∨ (RH E gy_1 u' s_1/\RH E gy_2 w s_2) ∨
    (RH E gz_1 u' s_1/\RH E gz_2 w s_2))/\s_1 ≠ s_2 := by
   intro hb; exact hst.2 (hwo_1.1.2.2.1 u' u hu'W huW hst.1 (hleast u' hu'W hb))
  exact ⟨fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨v',s_1,s_2,hpi',o1 ⟨h1,h2⟩,hn⟩, fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨v',s_1,s_2,hpi',o2 (o1 ⟨h1,h2⟩),hn⟩, fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨v',s_1,s_2,hpi',o2 (o2 ⟨h1,h2⟩),hn⟩⟩
 rcases o_tri hwo_1.1 hwo_1.2.1 huW with h0 | ⟨u',hu'W,his⟩ | hlim
 · have hv0 : ILe E W_2 R_2 v := by
    refine ⟨hvW,fun v' hv'W=>?_⟩; rcases hwo_2.2.1 v v' hvW hv'W with h | h
    · exact h
    · rcases hdown2 u v' v hv'W h hpi with ⟨u',hu'W,hpi'⟩; exact (hord u u' v v' hpi hpi').mp (h0.2 u' hu'W)
   rcases hsp_1.2.2.2.1 u h0 with ⟨ha1,hb1,hc1⟩; rcases hsp_2.2.2.2.1 v hv0 with ⟨ha2,hb2,hc2⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hne ((rh_uq hN.1 hsp_1.1 h1 ha1).trans (rh_uq hN.1 hsp_2.1 h2 ha2).symm)
   · exact hne ((rh_uq hN.1 hsp_1.2.1 h1 hb1).trans (rh_uq hN.1 hsp_2.2.1 h2 hb2).symm)
   · exact hne ((rh_uq hN.1 hsp_1.2.2.1 h1 hc1).trans (rh_uq hN.1 hsp_2.2.2.1 h2 hc2).symm)
 · rcases hdown1 u' u v hu'W his.2.2.1.1 hpi with ⟨v',hv'W,hpi'⟩
   have his2 : IM E W_2 R_2 v' v := by
    refine ⟨hv'W,hvW,⟨(hord u' u v' v hpi' hpi).mp his.2.2.1.1,fun heq=>his.2.2.1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩,?_⟩; intro w hwW hst; rcases hwo_2.2.1 v w hvW hwW with h | h
    · exact h
    · rcases hdown2 u w v hwW h hpi with ⟨u'',hu''W,hpi''⟩; have hu'lt : RS E R_1 u' u'' := ⟨(hord u' u'' v' w hpi' hpi'').mpr hst.1,fun heq=>hst.2 (hfunc u' v' w hpi' (heq ▸ hpi''))⟩; exact (hord u u'' v w hpi hpi'').mp (his.2.2.2 u'' hu''W hu'lt)
   rcases hsp_1.1.2 u' hu'W with ⟨x1,⟨_,hx1⟩,_⟩; rcases hsp_1.2.1.2 u' hu'W with ⟨y1,⟨_,hy1⟩,_⟩; rcases hsp_1.2.2.1.2 u' hu'W with ⟨z1,⟨_,hz1⟩,_⟩; rcases hsp_2.1.2 v' hv'W with ⟨x2,⟨_,hx2⟩,_⟩; rcases hsp_2.2.1.2 v' hv'W with ⟨y2,⟨_,hy2⟩,_⟩; rcases hsp_2.2.2.1.2 v' hv'W with ⟨z2,⟨_,hz2⟩,_⟩; rcases hprev u' v' hu'W his.2.2.1 hpi' with ⟨px,py,pz⟩; have := px x1 x2 hx1 hx2; subst this; have := py y1 y2 hy1 hy2; subst this; have := pz z1 z2 hz1 hz2; subst this; rcases hsp_1.1.2 u huW with ⟨x1',⟨_,hx1'⟩,_⟩; rcases hsp_1.2.1.2 u huW with ⟨y1',⟨_,hy1'⟩,_⟩; rcases hsp_1.2.2.1.2 u huW with ⟨z1',⟨_,hz1'⟩,_⟩; rcases hsp_2.1.2 v hvW with ⟨x2',⟨_,hx2'⟩,_⟩; rcases hsp_2.2.1.2 v hvW with ⟨y2',⟨_,hy2'⟩,_⟩; rcases hsp_2.2.2.1.2 v hvW with ⟨z2',⟨_,hz2'⟩,_⟩
   have hst1 := hsp_1.2.2.2.2.1 u' u hu'W huW his x1 y1 z1 x1' y1' z1' hx1 hy1 hz1 hx1' hy1' hz1'; have hst2 := hsp_2.2.2.2.2.1 v' v hv'W hvW his2 x1 y1 z1 x2' y2' z2' hx2 hy2 hz2 hx2' hy2' hz2'; rcases ss_uq hcl.1 hst1 hst2 with ⟨rfl,rfl,rfl⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hne ((rh_uq hN.1 hsp_1.1 h1 hx1').trans (rh_uq hN.1 hsp_2.1 h2 hx2').symm)
   · exact hne ((rh_uq hN.1 hsp_1.2.1 h1 hy1').trans (rh_uq hN.1 hsp_2.2.1 h2 hy2').symm)
   · exact hne ((rh_uq hN.1 hsp_1.2.2.1 h1 hz1').trans (rh_uq hN.1 hsp_2.2.2.1 h2 hz2').symm)
 · have hlim2 : IL E W_2 R_2 v := by
    refine ⟨hvW,?_,?_⟩
    · rcases hlim.2.1 with ⟨u',hu'W,hst⟩; rcases hdown1 u' u v hu'W hst.1 hpi with ⟨v',hv'W,hpi'⟩; exact ⟨v',hv'W,(hord u' u v' v hpi' hpi).mp hst.1,fun heq=>hst.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩
    · intro v' hv'W hst his2; rcases hdown2 u v' v hv'W hst.1 hpi with ⟨u',hu'W,hpi'⟩; have hu'st : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst.1,fun heq=>hst.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; refine hlim.2.2 u' hu'W hu'st ⟨hu'W,huW,hu'st,fun u'' hu''W hu''st=>?_⟩; rcases hwo_1.2.1 u u'' huW hu''W with h | h
      · exact h
      · rcases hdown1 u'' u v hu''W h hpi with ⟨v'',hv''W,hpi''⟩; have hv'st : RS E R_2 v' v'' := ⟨(hord u' u'' v' v'' hpi' hpi'').mp hu''st.1,fun heq=>hu''st.2 (hinj u' u'' v' hpi' (heq ▸ hpi''))⟩; exact (hord u u'' v v'' hpi hpi'').mpr (his2.2.2.2 v'' hv''W hv'st)
   rcases hsp_1.2.2.2.2.2 u huW hlim with ⟨hlx1,hly1,hlz1⟩; rcases hsp_2.2.2.2.2.2 v hvW hlim2 with ⟨hlx2,hly2,hlz2⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · have ht1L := (rh_cod hN.1 hsp_1.1 h1).2; have ht2L := (rh_cod hN.1 hsp_2.1 h2).2
     have h12 : RH E rL t_1 t_2 := (hlx2 t_2 h2).2 t_1 ht1L fun v' hv'W hst2 tv2 htv2=>by
      rcases hdown2 u v' v hv'W hst2.1 hpi with ⟨u',hu'W,hpi'⟩; have hst1 : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst2.1,fun heq=>hst2.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; rcases hsp_1.1.2 u' hu'W with ⟨tv1,⟨_,htv1⟩,_⟩; rw [← (hprev u' v' hu'W hst1 hpi').1 tv1 tv2 htv1 htv2]; exact (hlx1 t_1 h1).1 u' hu'W hst1 tv1 htv1
     have h21 : RH E rL t_2 t_1 := (hlx1 t_1 h1).2 t_2 ht2L fun u' hu'W hst1 tv1 htv1=>by
      rcases hdown1 u' u v hu'W hst1.1 hpi with ⟨v',hv'W,hpi'⟩; have hst2 : RS E R_2 v' v := ⟨(hord u' u v' v hpi' hpi).mp hst1.1,fun heq=>hst1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩; rcases hsp_2.1.2 v' hv'W with ⟨tv2,⟨_,htv2⟩,_⟩; rw [(hprev u' v' hu'W hst1 hpi').1 tv1 tv2 htv1 htv2]; exact (hlx2 t_2 h2).1 v' hv'W hst2 tv2 htv2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L h12 h21)
   · have ht1L := (rh_cod hN.1 hsp_1.2.1 h1).2; have ht2L := (rh_cod hN.1 hsp_2.2.1 h2).2
     have h12 : RH E rL t_1 t_2 := (hly2 t_2 h2).2 t_1 ht1L fun v' hv'W hst2 tv2 htv2=>by
      rcases hdown2 u v' v hv'W hst2.1 hpi with ⟨u',hu'W,hpi'⟩; have hst1 : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst2.1,fun heq=>hst2.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; rcases hsp_1.2.1.2 u' hu'W with ⟨tv1,⟨_,htv1⟩,_⟩; rw [← (hprev u' v' hu'W hst1 hpi').2.1 tv1 tv2 htv1 htv2]; exact (hly1 t_1 h1).1 u' hu'W hst1 tv1 htv1
     have h21 : RH E rL t_2 t_1 := (hly1 t_1 h1).2 t_2 ht2L fun u' hu'W hst1 tv1 htv1=>by
      rcases hdown1 u' u v hu'W hst1.1 hpi with ⟨v',hv'W,hpi'⟩; have hst2 : RS E R_2 v' v := ⟨(hord u' u v' v hpi' hpi).mp hst1.1,fun heq=>hst1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩; rcases hsp_2.2.1.2 v' hv'W with ⟨tv2,⟨_,htv2⟩,_⟩; rw [(hprev u' v' hu'W hst1 hpi').2.1 tv1 tv2 htv1 htv2]; exact (hly2 t_2 h2).1 v' hv'W hst2 tv2 htv2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L h12 h21)
   · have ht1L := (rh_cod hN.1 hsp_1.2.2.1 h1).2; have ht2L := (rh_cod hN.1 hsp_2.2.2.1 h2).2
     have h12 : RH E rL t_1 t_2 := (hlz2 t_2 h2).2 t_1 ht1L fun v' hv'W hst2 tv2 htv2=>by
      rcases hdown2 u v' v hv'W hst2.1 hpi with ⟨u',hu'W,hpi'⟩; have hst1 : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst2.1,fun heq=>hst2.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; rcases hsp_1.2.2.1.2 u' hu'W with ⟨tv1,⟨_,htv1⟩,_⟩; rw [← (hprev u' v' hu'W hst1 hpi').2.2 tv1 tv2 htv1 htv2]; exact (hlz1 t_1 h1).1 u' hu'W hst1 tv1 htv1
     have h21 : RH E rL t_2 t_1 := (hlz1 t_1 h1).2 t_2 ht2L fun u' hu'W hst1 tv1 htv1=>by
      rcases hdown1 u' u v hu'W hst1.1 hpi with ⟨v',hv'W,hpi'⟩; have hst2 : RS E R_2 v' v := ⟨(hord u' u v' v hpi' hpi).mp hst1.1,fun heq=>hst1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩; rcases hsp_2.2.2.1.2 v' hv'W with ⟨tv2,⟨_,htv2⟩,_⟩; rw [(hprev u' v' hu'W hst1 hpi').2.2 tv1 tv2 htv1 htv2]; exact (hlz2 t_2 h2).1 v' hv'W hst2 tv2 htv2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L h12 h21)
def HNC {M : Type u} (E : M->M->Prop) (k : ℕ) (W : M) (φ : Fin k->M) (z0 : M) : Prop := (∀ i : Fin k,∀ p : M,E p (φ i)->∃ w y : M,E w W/\IP E w y p) ∧
 (∀ i : Fin k,∀ w : M,E w W->∃! y : M,RH E (φ i) w y) ∧
 (∀ i j : Fin k,∀ w_1 w_2 y : M,RH E (φ i) w_1 y->RH E (φ j) w_2 y->i = j/\w_1 = w_2) ∧
 (∀ i : Fin k,∀ w : M,¬ RH E (φ i) w z0)
private def trackToFin : Fin 3 ⊕ (Fin 3->Bool)->Fin 11
 | .inl c=>⟨c.val,by omega⟩
 | .inr s=>⟨3 + (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0),by
  cases s 0 <;> cases s 1 <;> cases s 2 <;> decide⟩
private def finToTrack (i : Fin 11) : Fin 3 ⊕ (Fin 3->Bool) := if h : i.val < 3 then .inl ⟨i.val,h⟩
 else .inr (fun c =>
  let k := i.val - 3
  match c with
  | 0=>decide (k % 2 = 1)
  | 1=>decide ((k / 2) % 2 = 1)
  | 2=>decide ((k / 4) % 2 = 1))
private lemma trackToFin_finToTrack (i : Fin 11) : trackToFin (finToTrack i) = i := by
 fin_cases i <;> decide
private lemma finToTrack_trackToFin (t : Fin 3 ⊕ (Fin 3->Bool)) : finToTrack (trackToFin t) = t := by
 rcases t with c | s
 · fin_cases c <;> decide
 · have hs : s = fun c=>match c with | 0=>s 0 | 1=>s 1 | 2=>s 2 := by
    funext c; fin_cases c <;> rfl
   rw [hs]
   generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2
   cases b0 <;> cases b1 <;> cases b2 <;> decide
private def trackCmpTag (i j : Fin 11) : Fin 3 :=
 match finToTrack i,finToTrack j with
 | .inl c_1,.inl c_2=>if c_1 = c_2 then 1 else 0
 | .inl c,.inr s=>if s c then 1 else 2
 | .inr s_1,.inr s_2=>if (∀ c : Fin 3,s_1 c = true->s_2 c = true) then 1 else 2
 | .inr _,.inl _=>0
private def trackCmpHolds (E : M->M->Prop) (rW : M) (i j : Fin 11) (w_1 w_2 : M) : Prop :=
 match trackCmpTag i j with
 | 0=>False
 | 1=>RH E rW w_2 w_1
 | 2=>RS E rW w_2 w_1
private lemma trackCmpHolds_strat {n : ℕ} {τ : Fin n->ℤ}
 (rw w1 w2 : Fin n) (i j : Fin 11) (h12 : τ w2 = τ w1) (hr : τ w2 + 3 = τ rw) :
 SP E τ (fun ρ=>trackCmpHolds E (ρ rw) i j (ρ w1) (ρ w2)) := by
 unfold trackCmpHolds
 generalize trackCmpTag i j = tag
 fin_cases tag
 · exact SP.bot
 · exact SP.rh rw w2 w1 h12 hr
 · exact SP.rs rw w2 w1 h12 hr
private def mkSpiralElem {α : Type u} (t : Fin 3 ⊕ (Fin 3->Bool)) (w : α) : SE α :=
 match t with
 | .inl c=>.pure c w
 | .inr s=>.box w s
private lemma trackCmpHolds_iff_spiralLe {W rW : M} (hpoW : IPO E W rW)
 (i j : Fin 11) (w_1 w_2 : {w : M // E w W}) :
 trackCmpHolds E rW i j w_1.1 w_2.1 ↔ sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1)
  (mkSpiralElem (finToTrack i) w_1) (mkSpiralElem (finToTrack j) w_2) := by
 unfold trackCmpHolds trackCmpTag mkSpiralElem
 cases hti : finToTrack i with
 | inl c_1 =>
  cases htj : finToTrack j with
  | inl c_2 =>
   simp only [sLe]
   by_cases hc : c_1 = c_2 <;> simp [hc]
  | inr s =>
   simp only [sLe]
   by_cases hs : s c_1 = true
   · simp only [hs,↓reduceIte,and_true]; constructor
     · intro hle
       by_cases heq : w_2 = w_1
       · exact o2 heq
       · exact o1 ⟨hle,heq⟩
     · rintro (⟨hle,_⟩ | rfl)
       · exact hle
       · exact hpoW.2.1 w_2.1 w_2.2
   · rw [if_neg hs]; dsimp only [RS]; constructor
     · rintro ⟨hle,hne⟩; exact o1 ⟨hle,fun h=>hne (congrArg Subtype.val h)⟩
     · rintro (⟨hle,hne⟩ | ⟨_,htrue⟩)
       · exact ⟨hle,fun h=>hne (Subtype.ext h)⟩
       · exact (hs htrue).elim
 | inr s_1 =>
  cases htj : finToTrack j with
  | inl c_2=>simp [sLe]
  | inr s_2 =>
   simp only [sLe]
   by_cases hsub : ∀ c : Fin 3,s_1 c = true->s_2 c = true
   · rw [if_pos hsub]; dsimp only; constructor
     · intro hle
       by_cases heq : w_2 = w_1
       · exact o2 ⟨heq,hsub⟩
       · exact o1 ⟨hle,heq⟩
     · rintro (⟨hle,_⟩ | ⟨rfl,_⟩)
       · exact hle
       · exact hpoW.2.1 w_2.1 w_2.2
   · rw [if_neg hsub]; dsimp only [RS]; constructor
     · rintro ⟨hle,hne⟩; exact o1 ⟨hle,fun h=>hne (congrArg Subtype.val h)⟩
     · rintro (⟨hle,hne⟩ | ⟨_,htrue⟩)
       · exact ⟨hle,fun h=>hne (Subtype.ext h)⟩
       · exact (hsub htrue).elim
lemma nfu_PW (hN : IsNFUModel M E) {W rW : M} {φ : Fin 11->M} {z0 : M}
 (hwo : IWO E W rW) (h11 : HNC E 11 W φ z0) :
 ∃ (K rK : M) (e : SE {w : M // E w W} ≃ {x : M // E x K}),
  ICL E K rK ∧
  (∀ x y : SE {w : M // E w W}, RH E rK (e x).1 (e y).1 ↔ sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1) x y) ∧
  (e .bot).1 = z0 ∧
  (∀ (c : Fin 3) (w : M) (hw : E w W), RH E (φ (trackToFin (.inl c))) w (e (.pure c ⟨w,hw⟩)).1) ∧
  (∀ (s : Fin 3->Bool) (w : M) (hw : E w W),
   RH E (φ (trackToFin (.inr s))) w (e (.box ⟨w,hw⟩ s)).1) := by
 classical
 let τK : Fin 14->ℤ := Fin.cons 0 (Fin.cons 1 (Fin.cons 0 (fun _ : Fin 11=>(3 : ℤ))))
 have hKP : SP E τK (fun ρ =>
  ρ 0 = ρ (f2 0) ∨
  ∃ i : Fin 11,∃ w : M,E w (ρ (fs 0)) ∧
   RH E (ρ i.succ.succ.succ) w (ρ 0)) :=
  SP.or (SP.eq 0 (f2 0) rfl)
   (SP.fex fun i=>SP.ex 0 (SP.and (SP.ma 0 (f2 0) rfl) (SP.rh i.succ.succ.succ.succ 0 (fs 0) rfl rfl)))
 rcases hKP.cp hN (Fin.cons W (Fin.cons z0 φ)) with ⟨K,hK⟩
 have hK' : ∀ x : M,E x K↔x = z0\/∃ i : Fin 11,∃ w : M,E w W/\RH E (φ i) w x := by
  intro x; have := hK x
  simpa only [cz,cs] using this
 let τR : Fin 16->ℤ := Fin.cons 2 (Fin.cons 1 (Fin.cons 3 (Fin.cons 1 (Fin.cons 0 (fun _ : Fin 11=>(3 : ℤ))))))
 have hRP : SP E τR (fun ρ =>
  ∃ x y : M,IP E x y (ρ 0) ∧
   ((x = ρ (f4 0)/\E y (ρ (f3 0))) ∨ ∃ i : Fin 11,∃ j : Fin 11,∃ w_1 w_2 : M, E w_1 (ρ (fs 0))/\E w_2 (ρ (fs 0)) ∧ RH E (ρ i.succ.succ.succ.succ.succ) w_1 x ∧ RH E (ρ j.succ.succ.succ.succ.succ) w_2 y ∧ trackCmpHolds E (ρ (f2 0)) i j w_1 w_2)) :=
  SP.ex 0 (SP.ex 0 (SP.and (SP.ip (fs 0) 0 (f2 0) rfl rfl) (SP.or (SP.and (SP.eq (fs 0) (f6 0) rfl) (SP.ma 0 (f5 0) rfl))
   (SP.fex fun i=>SP.fex fun j =>
    SP.ex 0 (SP.ex 0 (SP.and (SP.ma (fs 0) (f5 0) rfl) (SP.and (SP.ma 0 (f5 0) rfl) (SP.and (SP.rh i.succ.succ.succ.succ.succ.succ.succ.succ.succ (fs 0) (f3 0) rfl rfl) (SP.and (SP.rh j.succ.succ.succ.succ.succ.succ.succ.succ.succ 0 (f2 0) rfl rfl) (trackCmpHolds_strat (f6 0) (fs 0) 0 i j rfl rfl))))))))))
 rcases hRP.cp hN (Fin.cons W (Fin.cons rW (Fin.cons K (Fin.cons z0 φ)))) with ⟨rK,hRK⟩
 have hRK' : ∀ p : M,E p rK ↔ ∃ x y : M,IP E x y p ∧
  ((x = z0/\E y K) ∨ ∃ i j : Fin 11,∃ w_1 w_2 : M,E w_1 W/\E w_2 W ∧
   RH E (φ i) w_1 x/\RH E (φ j) w_2 y/\trackCmpHolds E rW i j w_1 w_2) := by
  intro p
  simpa only [cz,cs] using hRK p
 have hRK_rel : ∀ x y : M,RH E rK x y ↔ (x = z0/\E y K) ∨
  ∃ i j : Fin 11,∃ w_1 w_2 : M,E w_1 W/\E w_2 W ∧
   RH E (φ i) w_1 x/\RH E (φ j) w_2 y/\trackCmpHolds E rW i j w_1 w_2 := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRK' p).mp hm with ⟨x',y',hp',hbody⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hbody
  · intro hbody; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hRK' p).mpr ⟨x,y,hp,hbody⟩⟩
 let valOf : Fin 11->{w : M // E w W}->M := fun i w=>Classical.choose (h11.2.1 i w.1 w.2); have hvalOf : ∀ (i : Fin 11) (w : {w : M // E w W}),RH E (φ i) w.1 (valOf i w) := fun i w=>(Classical.choose_spec (h11.2.1 i w.1 w.2)).1
 have hvalOf_uniq : ∀ (i : Fin 11) (w : {w : M // E w W}) (y : M),
  RH E (φ i) w.1 y->y = valOf i w := fun i w y hy =>
  (Classical.choose_spec (h11.2.1 i w.1 w.2)).2 y hy
 let toFun : SE {w : M // E w W}->{x : M // E x K}
  | .bot=>⟨z0,(hK' z0).mpr (o1 rfl)⟩
  | .pure c w =>
   let i := trackToFin (.inl c)
   ⟨valOf i w,(hK' _).mpr (o2 ⟨i,w.1,w.2,hvalOf i w⟩)⟩
  | .box w s =>
   let i := trackToFin (.inr s)
   ⟨valOf i w,(hK' _).mpr (o2 ⟨i,w.1,w.2,hvalOf i w⟩)⟩
 have htoFun_mk : ∀ (i : Fin 11) (w : {w : M // E w W}),
  (toFun (mkSpiralElem (finToTrack i) w)).1 = valOf i w := by
  intro i w
  unfold mkSpiralElem
  cases ht : finToTrack i with
  | inl c =>
   have hi : trackToFin (.inl c) = i := by rw [← ht,trackToFin_finToTrack]
   simp [toFun,hi]
  | inr s =>
   have hi : trackToFin (.inr s) = i := by rw [← ht,trackToFin_finToTrack]
   simp [toFun,hi]
 have htoFun_inj : Function.Injective toFun := by
  intro a b hab; have hval := congrArg Subtype.val hab
  cases a with
  | bot =>
   cases b with
   | bot=>rfl
   | pure c w =>
    dsimp only [toFun] at hval; exact (h11.2.2.2 _ w.1 (hval.symm ▸ hvalOf _ w)).elim
   | box w s =>
    dsimp only [toFun] at hval; exact (h11.2.2.2 _ w.1 (hval.symm ▸ hvalOf _ w)).elim
  | pure c_1 w_1 =>
   cases b with
   | bot =>
    dsimp only [toFun] at hval; exact (h11.2.2.2 _ w_1.1 (hval ▸ hvalOf _ w_1)).elim
   | pure c_2 w_2 =>
    dsimp only [toFun] at hval; rcases h11.2.2.1 (trackToFin (.inl c_1)) (trackToFin (.inl c_2)) w_1.1 w_2.1 _ (hvalOf _ w_1) (hval.symm ▸ hvalOf _ w_2) with ⟨hi,hw⟩
    have ht : (Sum.inl c_1 : Fin 3 ⊕ (Fin 3->Bool)) = .inl c_2 := by
     rw [← finToTrack_trackToFin (.inl c_1),hi,finToTrack_trackToFin]
    cases ht; rw [Subtype.ext hw]
   | box w_2 s_2 =>
    dsimp only [toFun] at hval; rcases h11.2.2.1 (trackToFin (.inl c_1)) (trackToFin (.inr s_2)) w_1.1 w_2.1 _ (hvalOf _ w_1) (hval.symm ▸ hvalOf _ w_2) with ⟨hi,_⟩
    have ht : (Sum.inl c_1 : Fin 3 ⊕ (Fin 3->Bool)) = .inr s_2 := by
     rw [← finToTrack_trackToFin (.inl c_1),hi,finToTrack_trackToFin]
    cases ht
  | box w_1 s_1 =>
   cases b with
   | bot =>
    dsimp only [toFun] at hval; exact (h11.2.2.2 _ w_1.1 (hval ▸ hvalOf _ w_1)).elim
   | pure c_2 w_2 =>
    dsimp only [toFun] at hval; rcases h11.2.2.1 (trackToFin (.inr s_1)) (trackToFin (.inl c_2)) w_1.1 w_2.1 _ (hvalOf _ w_1) (hval.symm ▸ hvalOf _ w_2) with ⟨hi,_⟩
    have ht : (Sum.inr s_1 : Fin 3 ⊕ (Fin 3->Bool)) = .inl c_2 := by
     rw [← finToTrack_trackToFin (.inr s_1),hi,finToTrack_trackToFin]
    cases ht
   | box w_2 s_2 =>
    dsimp only [toFun] at hval; rcases h11.2.2.1 (trackToFin (.inr s_1)) (trackToFin (.inr s_2)) w_1.1 w_2.1 _ (hvalOf _ w_1) (hval.symm ▸ hvalOf _ w_2) with ⟨hi,hw⟩
    have ht : (Sum.inr s_1 : Fin 3 ⊕ (Fin 3->Bool)) = .inr s_2 := by
     rw [← finToTrack_trackToFin (.inr s_1),hi,finToTrack_trackToFin]
    cases ht; rw [Subtype.ext hw]
 have htoFun_surj : Function.Surjective toFun := by
  rintro ⟨x,hxK⟩; rcases (hK' x).mp hxK with rfl | ⟨i,w,hwW,hrel⟩
  · exact ⟨.bot,Subtype.ext rfl⟩
  · refine ⟨mkSpiralElem (finToTrack i) ⟨w,hwW⟩,Subtype.ext ?_⟩; rw [htoFun_mk]; exact (hvalOf_uniq i ⟨w,hwW⟩ x hrel).symm
 let e : SE {w : M // E w W} ≃ {x : M // E x K} := Equiv.ofBijective toFun ⟨htoFun_inj,htoFun_surj⟩; have he_apply : ∀ s,e s = toFun s := fun _=>rfl
 have hord : ∀ x y : SE {w : M // E w W},
  RH E rK (e x).1 (e y).1 ↔
   sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1) x y := by
  intro x y; rw [hRK_rel,he_apply,he_apply]
  cases x with
  | bot =>
   simp only [toFun,sLe,true_and,iff_true]; exact o1 (e y).2
  | pure c_1 w_1 =>
   let i := trackToFin (.inl c_1); have hne1 : (toFun (.pure c_1 w_1)).1 ≠ z0 := fun h=>h11.2.2.2 i w_1.1 (h ▸ hvalOf i w_1)
   cases y with
   | bot =>
    simp only [toFun,sLe,hne1,false_and,false_or,iff_false]; rintro ⟨i',j',w_1',w_2',_,_,_,hrel2,_⟩; exact h11.2.2.2 j' w_2' hrel2
   | pure c_2 w_2 =>
    let j := trackToFin (.inl c_2); constructor
    · rintro (⟨h,_⟩ | ⟨i',j',w_1',w_2',_,_,h1,h2,hcmp⟩)
      · exact (hne1 h).elim
      · rcases h11.2.2.1 i i' w_1.1 w_1' _ (hvalOf i w_1) h1 with ⟨rfl,hw1⟩; rcases h11.2.2.1 j j' w_2.1 w_2' _ (hvalOf j w_2) h2 with ⟨rfl,hw2⟩; have h1' : w_1' = w_1.1 := hw1.symm; have h2' : w_2' = w_2.1 := hw2.symm; subst h1'; subst h2'; have := (trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2).mp hcmp
        simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using this
    · intro hle; right; refine ⟨i,j,w_1.1,w_2.1,w_1.2,w_2.2,hvalOf i w_1,hvalOf j w_2,?_⟩; rw [trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2]
      simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using hle
   | box w_2 s_2 =>
    let j := trackToFin (.inr s_2); constructor
    · rintro (⟨h,_⟩ | ⟨i',j',w_1',w_2',_,_,h1,h2,hcmp⟩)
      · exact (hne1 h).elim
      · rcases h11.2.2.1 i i' w_1.1 w_1' _ (hvalOf i w_1) h1 with ⟨rfl,hw1⟩; rcases h11.2.2.1 j j' w_2.1 w_2' _ (hvalOf j w_2) h2 with ⟨rfl,hw2⟩; have h1' : w_1' = w_1.1 := hw1.symm; have h2' : w_2' = w_2.1 := hw2.symm; subst h1'; subst h2'; have := (trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2).mp hcmp
        simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using this
    · intro hle; right; refine ⟨i,j,w_1.1,w_2.1,w_1.2,w_2.2,hvalOf i w_1,hvalOf j w_2,?_⟩; rw [trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2]
      simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using hle
  | box w_1 s_1 =>
   let i := trackToFin (.inr s_1); have hne1 : (toFun (.box w_1 s_1)).1 ≠ z0 := fun h=>h11.2.2.2 i w_1.1 (h ▸ hvalOf i w_1)
   cases y with
   | bot =>
    simp only [toFun,sLe,hne1,false_and,false_or,iff_false]; rintro ⟨i',j',w_1',w_2',_,_,_,hrel2,_⟩; exact h11.2.2.2 j' w_2' hrel2
   | pure c_2 w_2 =>
    let j := trackToFin (.inl c_2); constructor
    · rintro (⟨h,_⟩ | ⟨i',j',w_1',w_2',_,_,h1,h2,hcmp⟩)
      · exact (hne1 h).elim
      · rcases h11.2.2.1 i i' w_1.1 w_1' _ (hvalOf i w_1) h1 with ⟨rfl,hw1⟩; rcases h11.2.2.1 j j' w_2.1 w_2' _ (hvalOf j w_2) h2 with ⟨rfl,hw2⟩; have h1' : w_1' = w_1.1 := hw1.symm; have h2' : w_2' = w_2.1 := hw2.symm; subst h1'; subst h2'; have := (trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2).mp hcmp
        simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using this
    · intro hle; simp [sLe] at hle
   | box w_2 s_2 =>
    let j := trackToFin (.inr s_2); constructor
    · rintro (⟨h,_⟩ | ⟨i',j',w_1',w_2',_,_,h1,h2,hcmp⟩)
      · exact (hne1 h).elim
      · rcases h11.2.2.1 i i' w_1.1 w_1' _ (hvalOf i w_1) h1 with ⟨rfl,hw1⟩; rcases h11.2.2.1 j j' w_2.1 w_2' _ (hvalOf j w_2) h2 with ⟨rfl,hw2⟩; have h1' : w_1' = w_1.1 := hw1.symm; have h2' : w_2' = w_2.1 := hw2.symm; subst h1'; subst h2'; have := (trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2).mp hcmp
        simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using this
    · intro hle; right; refine ⟨i,j,w_1.1,w_2.1,w_1.2,w_2.2,hvalOf i w_1,hvalOf j w_2,?_⟩; rw [trackCmpHolds_iff_spiralLe hwo.1 i j w_1 w_2]
      simpa [i,j,finToTrack_trackToFin,mkSpiralElem] using hle
 have hRK_dom : ∀ p : M,E p rK->∃ x y : M,E x K/\E y K/\IP E x y p := by
  intro p hp; rcases (hRK' p).mp hp with ⟨x,y,hpxy,⟨rfl,hyK⟩ | ⟨i,j,w_1,w_2,hw_1,hw_2,h1,h2,_⟩⟩
  · exact ⟨x,y,(hK' x).mpr (o1 rfl),hyK,hpxy⟩
  · exact ⟨x,y,(hK' x).mpr (o2 ⟨i,w_1,hw_1,h1⟩),(hK' y).mpr (o2 ⟨j,w_2,hw_2,h2⟩),hpxy⟩
 have hmin : ∀ A : M,IS E A K →
  (∀ x : M,E x A->∃ hx : E x K,e.symm ⟨x,hx⟩ = .bot) ∨
  ∃ w_0 : {w : M // E w W},
   (∃ x : M,∃ hx : E x K,E x A/\sLv (e.symm ⟨x,hx⟩) = some w_0) ∧
   ∀ x : M,∀ hx : E x K,E x A->∀ w : {w : M // E w W},
    sLv (e.symm ⟨x,hx⟩) = some w->RH E rW w_0.1 w.1 := by
  intro A hA
  by_cases hall : ∀ x : M,E x A->x = z0
  · left; intro x hxA; refine ⟨hA x hxA,?_⟩; apply e.injective
    rw [Equiv.apply_symm_apply]; exact Subtype.ext (hall x hxA)
  · right; push Not at hall; rcases hall with ⟨x_0,hx_0A,hx0ne⟩; let τB : Fin 13->ℤ := Fin.cons 0 (Fin.cons 1 (fun _ : Fin 11=>(3 : ℤ)))
    have hBP : SP E τB (fun ρ =>
     ∃ i : Fin 11,∃ x : M,E x (ρ (fs 0))/\RH E (ρ i.succ.succ) (ρ 0) x) :=
     SP.fex fun i=>SP.ex 0
      (SP.and (SP.ma 0 (f2 0) rfl) (SP.rh i.succ.succ.succ (fs 0) 0 rfl rfl))
    have hneB : ∃ w : M,E w W/\∃ i : Fin 11,∃ x : M,E x A/\RH E (φ i) w x := by
     rcases (hK' x_0).mp (hA x_0 hx_0A) with rfl | ⟨i,w,hwW,hrel⟩
     · exact (hx0ne rfl).elim
     · exact ⟨w,hwW,i,x_0,hx_0A,hrel⟩
    rcases nfu_min hN hwo hBP (Fin.cons A φ) (by simpa only [cz,cs] using hneB) with
     ⟨w_0,hw_0W,hmB,hleastB⟩
    have hmB' : ∃ i : Fin 11,∃ x : M,E x A/\RH E (φ i) w_0 x := by
     simpa only [cz,cs] using hmB
    rcases hmB' with ⟨i0,x_1,hx_1A,hx1rel⟩
    have hlev_eq : ∀ (x : M) (hxK : E x K) (i : Fin 11) (w : M) (hwW : E w W),
     RH E (φ i) w x->sLv (e.symm ⟨x,hxK⟩) = some ⟨w,hwW⟩ := by
     intro x hxK i w hwW hrel
     have hs : e.symm ⟨x,hxK⟩ = mkSpiralElem (finToTrack i) ⟨w,hwW⟩ := by
      apply e.injective; rw [Equiv.apply_symm_apply]
      apply Subtype.ext; rw [he_apply,htoFun_mk]
      exact hvalOf_uniq i ⟨w,hwW⟩ x hrel
     rw [hs]; unfold mkSpiralElem; cases finToTrack i <;> rfl
    refine ⟨⟨w_0,hw_0W⟩,⟨x_1,hA x_1 hx_1A,hx_1A,hlev_eq x_1 (hA x_1 hx_1A) i0 w_0 hw_0W hx1rel⟩,?_⟩; intro x hxK hxA w hlev; rcases (hK' x).mp hxK with rfl | ⟨i,w',hw'W,hrel⟩
    · have hs : e.symm ⟨x,hxK⟩ = .bot := by
       apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext rfl
      rw [hs] at hlev; simp [sLv] at hlev
    · have hweq : w = ⟨w',hw'W⟩ := Option.some.inj (hlev.symm.trans (hlev_eq x hxK i w' hw'W hrel)); rw [hweq]; exact hleastB w' hw'W (by simpa only [cz,cs] using ⟨i,x,hxA,hrel⟩)
 have hlb_set : ∀ A : M,IS E A K →
  ∃ L_A : M,∀ x : M,E x L_A↔E x K/\∀ y : M,E y A->RH E rK x y := by
  intro A _
  have hP : SP E ![0,1,1,3] (fun ρ =>
   E (ρ 0) (ρ 1)/\∀ y : M,E y (ρ 2)->RH E (ρ 3) (ρ 0) y) :=
   SP.and (SP.ma 0 1 (by decide))
    (SP.all 0 (SP.imp (SP.ma 0 (fs 2) (by decide))
     (SP.rh (fs 3) (fs 0) 0 (by decide) (by decide))))
  rcases hP.cp hN ![K,A,rK] with ⟨L_A,hLA⟩; exact ⟨L_A,fun x=>by simpa using hLA x⟩
 have hclK := sp_cl hwo.1 hwo.2.1 hRK_dom e hord hmin hlb_set; exact ⟨K,rK,e,hclK,hord,rfl,fun c w hw=>hvalOf (trackToFin (.inl c)) ⟨w,hw⟩, fun s w hw=>hvalOf (trackToFin (.inr s)) ⟨w,hw⟩⟩
lemma nfu_sps (hN : IsNFUModel M E)
 {L rL a b c W rW gx gy gz : M} {φ : Fin 11->M} {z0 : M}
 (hcl : ICL E L rL)
 (hfree : ∀ K rK x y z : M,ICL E K rK->E x K->E y K->E z K → ∃! F : M,IsCompleteLatticeHom E L rL K rK F ∧ RH E F a x/\RH E F b y/\RH E F c z)
 (hwo : IWO E W rW) (hne : ∃ w : M,E w W)
 (h11 : HNC E 11 W φ z0)
 (hsp : DS E L rL a b c W rW gx gy gz) :
 ∀ u v tu tv : M,E u W->E v W->RS E rW u v →
  RH E gx u tu->RH E gx v tv->RS E rL tv tu := by
 rcases nfu_PW hN hwo h11 with ⟨K,rK,e,hclK,hord,_,hpure,_⟩; rcases hwo.2.2 W (fun _ h=>h) hne with ⟨w_0,hw_0W,hw0_least⟩
 rcases hfree K rK (e (.pure 0 ⟨w_0,hw_0W⟩)).1 (e (.pure 1 ⟨w_0,hw_0W⟩)).1 (e (.pure 2 ⟨w_0,hw_0W⟩)).1
  hclK (e _).2 (e _).2 (e _).2 with ⟨F,⟨hhom,hFa,hFb,hFc⟩,_⟩
 have hF_on : ∀ (w : M) (hw : E w W),
  (∀ tx,RH E gx w tx->RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∧
  (∀ ty,RH E gy w ty->RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∧
  (∀ tz,RH E gz w tz->RH E F tz (e (.pure 2 ⟨w,hw⟩)).1) := by
  refine hom_se hN.1 (nfu_up hN) hcl hclK hwo.1 hwo.2.1 e hord hhom hsp ?_ ?_ ?_
  · intro w_0' hw_0' hleast'; have heq : w_0' = w_0 := il_uq hwo.1 hleast' ⟨hw_0W,hw0_least⟩; subst heq; exact ⟨hFa,hFb,hFc⟩
  · intro u huW hlim f cIdx hf hprev
    have hAP : SP E ![0,1,3,0,3] (fun ρ =>
     ∃ v : M,E v (ρ 1)/\RS E (ρ 2) v (ρ 3)/\RH E (ρ 4) v (ρ 0)) :=
     SP.ex 0 (SP.and (SP.ma 0 (fs 1) (by decide))
      (SP.and (SP.rs (fs 2) 0 (fs 3) (by decide) (by decide))
       (SP.rh (fs 4) 0 (fs 0) (by decide) (by decide))))
    rcases hAP.cp hN ![W,rW,u,f] with ⟨A,hA⟩
    have hA' : ∀ t,E t A↔∃ v,E v W/\RS E rW v u/\RH E f v t :=
     fun t=>by simpa using hA t
    have hf_fn : IsFunction E W L f := by
     rcases hf with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
     · exact hsp.1
     · exact hsp.2.1
     · exact hsp.2.2.1
    refine ⟨A,fun t ht=>?_,fun v hvW hst tv htv=>(hA' tv).mpr ⟨v,hvW,hst,htv⟩, fun s _ hsb z hz=>?_,fun z hz fz hFz=>?_⟩
    · rcases (hA' t).mp ht with ⟨v,_,_,hfv⟩; exact (rh_cod hN.1 hf_fn hfv).2
    · rcases (hA' z).mp hz with ⟨v,hvW,hst,hfv⟩; exact hsb v hvW hst z hfv
    · rcases (hA' z).mp hz with ⟨v,hvW,hst,hfv⟩; have hFv := hprev v hvW hst z hfv; have hfeq := rh_uq hN.1 hhom.1 hFz hFv; rw [hfeq,hord]; exact ⟨rfl,hst.1⟩
  · intro hex
    have hP : SP E ![0,3,3,3,3,3,3,3] (fun ρ =>
     (∃ tx y : M,RH E (ρ 1) (ρ 0) tx/\RH E (ρ 5) (ρ 0) y/\¬ RH E (ρ 4) tx y) ∨
     (∃ ty y : M,RH E (ρ 2) (ρ 0) ty/\RH E (ρ 6) (ρ 0) y/\¬ RH E (ρ 4) ty y) ∨
     (∃ tz y : M,RH E (ρ 3) (ρ 0) tz/\RH E (ρ 7) (ρ 0) y/\¬ RH E (ρ 4) tz y)) :=
     SP.or
      (SP.ex 0 (SP.ex 0 (SP.and
       (SP.rh (f2 1) (f2 0) (fs 0) (by decide) (by decide))
       (SP.and (SP.rh (f2 5) (f2 0) 0 (by decide) (by decide))
        (SP.not (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide)))))))
      (SP.or (SP.ex 0 (SP.ex 0 (SP.and
       (SP.rh (f2 2) (f2 0) (fs 0) (by decide) (by decide))
       (SP.and (SP.rh (f2 6) (f2 0) 0 (by decide) (by decide))
        (SP.not (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide)))))))
       (SP.ex 0 (SP.ex 0 (SP.and
        (SP.rh (f2 3) (f2 0) (fs 0) (by decide) (by decide))
        (SP.and (SP.rh (f2 7) (f2 0) 0 (by decide) (by decide))
         (SP.not (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide))))))))
    have hiff : ∀ (w : M) (hw : E w W),
     ((∃ tx,RH E gx w tx/\¬ RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∨ (∃ ty,RH E gy w ty/\¬ RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∨ (∃ tz,RH E gz w tz/\¬ RH E F tz (e (.pure 2 ⟨w,hw⟩)).1)) ↔
     ((∃ tx y,RH E gx w tx/\RH E (φ 0) w y/\¬ RH E F tx y) ∨ (∃ ty y,RH E gy w ty/\RH E (φ 1) w y/\¬ RH E F ty y) ∨
      (∃ tz y,RH E gz w tz/\RH E (φ 2) w y/\¬ RH E F tz y)) := by
     intro w hw; have h0 := hpure 0 w hw; have h1 := hpure 1 w hw; have h2 := hpure 2 w hw; have hu0 : ∀ y,RH E (φ 0) w y->y = (e (.pure 0 ⟨w,hw⟩)).1 := fun y hy=>(h11.2.1 0 w hw).unique hy h0; have hu1 : ∀ y,RH E (φ 1) w y->y = (e (.pure 1 ⟨w,hw⟩)).1 := fun y hy=>(h11.2.1 1 w hw).unique hy h1; have hu2 : ∀ y,RH E (φ 2) w y->y = (e (.pure 2 ⟨w,hw⟩)).1 := fun y hy=>(h11.2.1 2 w hw).unique hy h2; constructor
     · rintro (⟨t,ht,hn⟩ | ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩)
       · exact o1 ⟨t,_,ht,h0,hn⟩
       · exact o2 (o1 ⟨t,_,ht,h1,hn⟩)
       · exact o2 (o2 ⟨t,_,ht,h2,hn⟩)
     · rintro (⟨t,y,ht,hy,hn⟩ | ⟨t,y,ht,hy,hn⟩ | ⟨t,y,ht,hy,hn⟩)
       · rw [hu0 y hy] at hn; exact o1 ⟨t,ht,hn⟩
       · rw [hu1 y hy] at hn; exact o2 (o1 ⟨t,ht,hn⟩)
       · rw [hu2 y hy] at hn; exact o2 (o2 ⟨t,ht,hn⟩)
    have hneP : ∃ w,E w W ∧
     ((∃ tx y,RH E gx w tx/\RH E (φ 0) w y/\¬ RH E F tx y) ∨ (∃ ty y,RH E gy w ty/\RH E (φ 1) w y/\¬ RH E F ty y) ∨
      (∃ tz y,RH E gz w tz/\RH E (φ 2) w y/\¬ RH E F tz y)) := by
     rcases hex with ⟨w,hw,hb⟩; exact ⟨w,hw,(hiff w hw).mp hb⟩
    rcases nfu_min hN hwo hP ![gx,gy,gz,F,φ 0,φ 1,φ 2] (by simpa using hneP) with
     ⟨w,hwW,hm,hleast⟩
    exact ⟨w,hwW,(hiff w hwW).mpr (by simpa using hm),
     fun v hvW hbv=>hleast v hvW (by simpa using (hiff v hvW).mp hbv)⟩
 intro u v tu tv huW hvW huv htu htv; refine ⟨(nfu_dsa hN hcl hwo hsp u v huW hvW huv.1).1 tu tv htu htv,fun heq=>?_⟩; subst heq; have hFu := (hF_on u huW).1 tv htu; have hFv := (hF_on v hvW).1 tv htv; have hpeq := rh_uq hN.1 hhom.1 hFu hFv
 have heinj : (SE.pure (0 : Fin 3) (⟨u,huW⟩ : {w : M // E w W})) =
  SE.pure (0 : Fin 3) (⟨v,hvW⟩ : {w : M // E w W}) :=
  e.injective (Subtype.ext hpeq)
 cases heinj
 exact huv.2 rfl
lemma nfu_SWs (hN : IsNFUModel M E)
 {L rL a b c : M} (hcl : ICL E L rL)
 (haL : E a L) (hbL : E b L) (hcL : E c L)
 (hfree : ∀ K rK x y z : M,ICL E K rK->E x K->E y K->E z K → ∃! F : M,IsCompleteLatticeHom E L rL K rK F ∧ RH E F a x/\RH E F b y/\RH E F c z) :
 ∃ S rS Ws rWs : M,
  IS E S L/\E a S/\¬ E b S ∧
  IWO E S rS/\ILe E S rS a ∧
  (∀ u v : M,RH E rS u v↔E u S/\E v S/\RH E rL v u) ∧
  (∀ u : M,E u Ws↔E u S\/u = b) ∧
  (∀ u v : M,RH E rWs u v ↔ (E u S/\E v S/\RH E rS u v)\/(E u Ws/\v = b)) ∧
  IWO E Ws rWs ∧
  (∀ (φ : Fin 11->M) (z0 : M),¬ HNC E 11 Ws φ z0) := by
 have hSP : SP E ![0,1,3,0,0,0] (fun ρ =>
  E (ρ 0) (ρ 1) ∧
  ∃ W rW gx gy gz w : M,
   IWO E W rW ∧
   DS E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) W rW gx gy gz ∧
   E w W/\RH E gx w (ρ 0)) :=
  SP.and (SP.ma 0 1 (by decide))
   (SP.ex 1 (SP.ex 3 (SP.ex 3 (SP.ex 3 (SP.ex 3 (SP.ex 0 (SP.and (SP.iwo (f5 0)
    (f4 0) (by decide))
    (SP.and (SP.ids (f6 1) (f6 2) (f6 3) (f6 4) (f6 5) (f5 0) (f4 0) (f3 0) (f2 0) (fs 0)
     ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
     ⟨by decide,by decide,by decide,by decide,by decide⟩)
     (SP.and
      (SP.ma 0 (f5 0) (by decide))
      (SP.rh (f3 0) 0 (f6 0)
       (by decide) (by decide)))))))))))
 rcases hSP.cp hN ![L,rL,a,b,c] with ⟨S,hS⟩
 have hS' : ∀ x : M,E x S ↔ E x L/\∃ W rW gx gy gz w : M,
  IWO E W rW/\DS E L rL a b c W rW gx gy gz ∧
  E w W/\RH E gx w x := fun x=>by simpa using hS x
 have hSL : IS E S L := fun x hx=>((hS' x).mp hx).1
 have hS_le_a : ∀ x : M,E x S->RH E rL x a := by
  intro x hx; rcases ((hS' x).mp hx).2 with ⟨W,rW,gx,gy,gz,w,hwo,hsp,hwW,hgx⟩; rcases hwo.2.2 W (fun _ h=>h) ⟨w,hwW⟩ with ⟨w_0,hw_0W,hw0_least⟩; have ha0 := (hsp.2.2.2.1 w_0 ⟨hw_0W,hw0_least⟩).1; exact (nfu_dsa hN hcl hwo hsp w_0 w hw_0W hwW (hw0_least w hwW)).1 a x ha0 hgx
 have haS : E a S := by
  rcases nfu_sg hN a with ⟨W1,hW1⟩; rcases nfu_pr hN a a with ⟨paa,hpaa⟩; rcases nfu_sg hN paa with ⟨R1,hR1⟩
  have hR1_rel : ∀ x y,RH E R1 x y↔x = a/\y = a := by
   intro x y; constructor
   · rintro ⟨p,hp,hm⟩; exact ip_inj hN.1 hp ((hR1 p).mp hm ▸ hpaa)
   · rintro ⟨rfl,rfl⟩; exact ⟨paa,hpaa,(hR1 paa).mpr rfl⟩
  have hwo1 : IWO E W1 R1 := by
   refine ⟨⟨fun p hp=>⟨a,a,(hW1 a).mpr rfl,(hW1 a).mpr rfl,(hR1 p).mp hp ▸ hpaa⟩, fun x hx=>(hR1_rel x x).mpr ⟨(hW1 x).mp hx,(hW1 x).mp hx⟩, fun x y hx hy _ _=>((hW1 x).mp hx).trans ((hW1 y).mp hy).symm, fun x y z hx _ hz _ _=>(hR1_rel x z).mpr ⟨(hW1 x).mp hx,(hW1 z).mp hz⟩⟩, fun x y hx hy=>o1 ((hR1_rel x y).mpr ⟨(hW1 x).mp hx,(hW1 y).mp hy⟩), fun A hA ⟨x,hx⟩=>⟨x,hx,fun y hy=>(hR1_rel x y).mpr ⟨(hW1 x).mp (hA x hx),(hW1 y).mp (hA y hy)⟩⟩⟩
  rcases nfu_dse hN hcl haL hbL hcL hwo1 with ⟨gx,gy,gz,hsp1⟩; have hleast1 : ILe E W1 R1 a := ⟨(hW1 a).mpr rfl,fun u hu=>(hR1_rel a u).mpr ⟨rfl,(hW1 u).mp hu⟩⟩; exact (hS' a).mpr ⟨haL,W1,R1,gx,gy,gz,a,hwo1,hsp1,(hW1 a).mpr rfl,(hsp1.2.2.2.1 a hleast1).1⟩
 have hb_not_S : ¬ E b S := by
  intro hbS; have hba : RH E rL b a := hS_le_a b hbS; rcases nfu_two_elem_completeLattice hN with ⟨K2,R2,e0,e1,hcl2,he0K,he1K,hnot⟩; rcases hfree K2 R2 e0 e1 e0 hcl2 he0K he1K he0K with ⟨F2,⟨hhom2,hFa,hFb,_⟩,_⟩; have hj : IJ E L rL a b a := ⟨haL,hcl.1.2.1 a haL,hba,fun v _ hva _=>hva⟩; have hFj := hom_j hN.1 hhom2 (nfu_up hN a b) haL hbL hj hFa hFb hFa; exact hnot hFj.2.1
 rcases nfu_dual_order hN S rL with ⟨rS,hRS_p⟩
 have hRS_rel : ∀ u v : M,RH E rS u v↔E u S/\E v S/\RH E rL v u := by
  intro u v; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRS_p p).mp hm with ⟨x,y,hx,hy,hp',hle⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx,hy,hle⟩
  · rintro ⟨hu,hv,hle⟩; rcases nfu_pr hN u v with ⟨p,hp⟩; exact ⟨p,hp,(hRS_p p).mpr ⟨u,v,hu,hv,hp,hle⟩⟩
 have hwoS : IWO E S rS := by
  refine ⟨⟨fun p hp=>by rcases (hRS_p p).mp hp with ⟨x,y,hx,hy,hp',_⟩; exact ⟨x,y,hx,hy,hp'⟩,
   fun x hx=>(hRS_rel x x).mpr ⟨hx,hx,hcl.1.2.1 x (hSL x hx)⟩,
   fun x y hx hy h1 h2=>hcl.1.2.2.1 x y (hSL x hx) (hSL y hy) ((hRS_rel y x).mp h2).2.2 ((hRS_rel x y).mp h1).2.2,
   fun x y z hx hy hz h1 h2=>(hRS_rel x z).mpr ⟨hx,hz, hcl.1.2.2.2 z y x (hSL z hz) (hSL y hy) (hSL x hx) ((hRS_rel y z).mp h2).2.2 ((hRS_rel x y).mp h1).2.2⟩⟩,
   ?_,?_⟩
  · intro u v huS hvS; rcases ((hS' u).mp huS).2 with ⟨W1,R1,gx1,gy1,gz1,w1,hwo1,hsp1,hw1,hgx1⟩; rcases ((hS' v).mp hvS).2 with ⟨W2,R2,gx2,gy2,gz2,w2,hwo2,hsp2,hw2,hgx2⟩; rcases nfu_woc hN hwo1 hwo2 with ⟨π,hdom,hfunc,hinj,hord,hdown1,hdown2,hcov⟩; have hagr := nfu_dsi hN hcl hwo1 hwo2 hsp1 hsp2 hdom hfunc hinj hord hdown1 hdown2; rcases hcov with hcov1 | hcov2
    · rcases hcov1 w1 hw1 with ⟨w1',hw1',hpi⟩; rcases hsp2.1.2 w1' hw1' with ⟨u',⟨_,hu'⟩,_⟩; have hueq : u = u' := (hagr w1 w1' hpi).1 u u' hgx1 hu'; subst hueq; rcases hwo2.2.1 w1' w2 hw1' hw2 with hle | hle
      · exact o1 ((hRS_rel u v).mpr ⟨huS,hvS,(nfu_dsa hN hcl hwo2 hsp2 w1' w2 hw1' hw2 hle).1 u v hu' hgx2⟩)
      · exact o2 ((hRS_rel v u).mpr ⟨hvS,huS,(nfu_dsa hN hcl hwo2 hsp2 w2 w1' hw2 hw1' hle).1 v u hgx2 hu'⟩)
    · rcases hcov2 w2 hw2 with ⟨w2',hw2',hpi⟩; rcases hsp1.1.2 w2' hw2' with ⟨v',⟨_,hv'⟩,_⟩; have hveq : v' = v := (hagr w2' w2 hpi).1 v' v hv' hgx2; subst hveq; rcases hwo1.2.1 w1 w2' hw1 hw2' with hle | hle
      · exact o1 ((hRS_rel u v').mpr ⟨huS,hvS,(nfu_dsa hN hcl hwo1 hsp1 w1 w2' hw1 hw2' hle).1 u v' hgx1 hv'⟩)
      · exact o2 ((hRS_rel v' u).mpr ⟨hvS,huS,(nfu_dsa hN hcl hwo1 hsp1 w2' w1 hw2' hw1 hle).1 v' u hv' hgx1⟩)
  · intro A hAS ⟨u0,hu0A⟩; rcases ((hS' u0).mp (hAS u0 hu0A)).2 with ⟨W0,R0,gx0,gy0,gz0,w0,hwo0,hsp0,hw0,hgx0⟩
    have hBP : SP E ![0,1,3] (fun ρ=>∃ u : M,E u (ρ 1)/\RH E (ρ 2) (ρ 0) u) :=
     SP.ex 0 (SP.and (SP.ma 0 (fs 1) (by decide))
      (SP.rh (fs 2) (fs 0) 0 (by decide) (by decide)))
    rcases nfu_min hN hwo0 hBP ![A,gx0] (by simpa using ⟨w0,hw0,u0,hu0A,hgx0⟩) with
     ⟨m,hmW0,hmB,hm_least⟩
    rcases (by simpa using hmB : ∃ u,E u A/\RH E gx0 m u) with ⟨u_star,hu_starA,hgx0_m⟩; refine ⟨u_star,hu_starA,fun u huA=>?_⟩; rcases ((hS' u).mp (hAS u huA)).2 with ⟨W1,R1,gx1,gy1,gz1,w1,hwo1,hsp1,hw1,hgx1⟩; rcases nfu_woc hN hwo0 hwo1 with ⟨π,hdom,hfunc,hinj,hord,hdown1,hdown2,hcov⟩; have hagr := nfu_dsi hN hcl hwo0 hwo1 hsp0 hsp1 hdom hfunc hinj hord hdown1 hdown2
    by_cases hw1_in : ∃ w',E w' W0/\RH E π w' w1
    · rcases hw1_in with ⟨w',hw'W0,hpi⟩; rcases hsp0.1.2 w' hw'W0 with ⟨u',⟨_,hu'⟩,_⟩; have hueq : u' = u := (hagr w' w1 hpi).1 u' u hu' hgx1; subst hueq; have hmw' : RH E R0 m w' := hm_least w' hw'W0 (by simpa using ⟨u',huA,hu'⟩); exact (hRS_rel u_star u').mpr ⟨hAS u_star hu_starA,hAS u' huA, (nfu_dsa hN hcl hwo0 hsp0 m w' hmW0 hw'W0 hmw').1 u_star u' hgx0_m hu'⟩
    · have hcov0 : ∀ x,E x W0->∃ y,E y W1/\RH E π x y := by
       rcases hcov with h0 | h1
       · exact h0
       · exact (hw1_in (h1 w1 hw1)).elim
      rcases hcov0 m hmW0 with ⟨vm,hvmW1,hpi⟩
      have hvm_le : RH E R1 vm w1 := by
       rcases hwo1.2.1 vm w1 hvmW1 hw1 with h | h
       · exact h
       · exact (hw1_in (hdown2 m w1 vm hw1 h hpi)).elim
      rcases hsp1.1.2 vm hvmW1 with ⟨us',⟨_,hus'⟩,_⟩; have huseq : u_star = us' := (hagr m vm hpi).1 u_star us' hgx0_m hus'; subst huseq; exact (hRS_rel u_star u).mpr ⟨hAS u_star hu_starA,hAS u huA, (nfu_dsa hN hcl hwo1 hsp1 vm w1 hvmW1 hw1 hvm_le).1 u_star u hus' hgx1⟩
 rcases nfu_sg hN b with ⟨sb,hsb⟩; rcases nfu_un hN S sb with ⟨Ws,hWstar_u⟩
 have hWstar : ∀ u : M,E u Ws↔E u S\/u = b := fun u=>by rw [hWstar_u,hsb]
 have hRW_P : SP E ![2,1,3,1,0] (fun ρ =>
  ∃ u v : M,IP E u v (ρ 0) ∧
   ((E u (ρ 1)/\E v (ρ 1)/\RH E (ρ 2) u v) ∨ (E u (ρ 3)/\v = ρ 4))) :=
  SP.ex 0 (SP.ex 0
   (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
    (SP.or
     (SP.and (SP.ma (fs 0) (f2 1) (by decide))
      (SP.and (SP.ma 0 (f2 1) (by decide))
       (SP.rh (f2 2) (fs 0) 0 (by decide) (by decide))))
     (SP.and (SP.ma (fs 0) (f2 3) (by decide))
      (SP.eq 0 (f2 4) (by decide))))))
 rcases hRW_P.cp hN ![S,rS,Ws,b] with ⟨rWs,hRW_p0⟩
 have hRW_p : ∀ p : M,E p rWs ↔ ∃ u v : M,IP E u v p ∧
  ((E u S/\E v S/\RH E rS u v)\/(E u Ws/\v = b)) :=
  fun p=>by simpa using hRW_p0 p
 have hRW_rel : ∀ u v : M,RH E rWs u v ↔
  (E u S/\E v S/\RH E rS u v)\/(E u Ws/\v = b) := by
  intro u v; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRW_p p).mp hm with ⟨u',v',hp',hbody⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hbody
  · intro hbody; rcases nfu_pr hN u v with ⟨p,hp⟩; exact ⟨p,hp,(hRW_p p).mpr ⟨u,v,hp,hbody⟩⟩
 have hwoWstar : IWO E Ws rWs := by
  refine ⟨⟨fun p hp=>by
   rcases (hRW_p p).mp hp with ⟨u,v,hp',⟨huS,hvS,_⟩ | ⟨huW,rfl⟩⟩
   · exact ⟨u,v,(hWstar u).mpr (o1 huS),(hWstar v).mpr (o1 hvS),hp'⟩
   · exact ⟨u,v,huW,(hWstar v).mpr (o2 rfl),hp'⟩,
   fun x hx=>by
    rcases (hWstar x).mp hx with hxS | rfl
    · exact (hRW_rel x x).mpr (o1 ⟨hxS,hxS,hwoS.1.2.1 x hxS⟩)
    · exact (hRW_rel x x).mpr (o2 ⟨hx,rfl⟩),
   fun x y hx hy h1 h2=>by
    rcases (hRW_rel x y).mp h1 with ⟨hxS,hyS,h1S⟩ | ⟨_,rfl⟩
    · rcases (hRW_rel y x).mp h2 with ⟨_,_,h2S⟩ | ⟨_,rfl⟩
      · exact hwoS.1.2.2.1 x y hxS hyS h1S h2S
      · exact (hb_not_S hxS).elim
    · rcases (hRW_rel y x).mp h2 with ⟨hyS,_,_⟩ | ⟨_,rfl⟩
      · exact (hb_not_S hyS).elim
      · rfl,
   fun x y z hx hy hz h1 h2=>by
    rcases (hRW_rel y z).mp h2 with ⟨hyS,hzS,h2S⟩ | ⟨_,rfl⟩
    · rcases (hRW_rel x y).mp h1 with ⟨hxS,_,h1S⟩ | ⟨_,rfl⟩
      · exact (hRW_rel x z).mpr (o1 ⟨hxS,hzS,hwoS.1.2.2.2 x y z hxS hyS hzS h1S h2S⟩)
      · exact (hb_not_S hyS).elim
    · exact (hRW_rel x z).mpr (o2 ⟨hx,rfl⟩)⟩,
   fun x y hx hy=>by
    rcases (hWstar x).mp hx with hxS | rfl
    · rcases (hWstar y).mp hy with hyS | rfl
      · rcases hwoS.2.1 x y hxS hyS with h | h
        · exact o1 ((hRW_rel x y).mpr (o1 ⟨hxS,hyS,h⟩))
        · exact o2 ((hRW_rel y x).mpr (o1 ⟨hyS,hxS,h⟩))
      · exact o1 ((hRW_rel x y).mpr (o2 ⟨hx,rfl⟩))
    · exact o2 ((hRW_rel y x).mpr (o2 ⟨hy,rfl⟩)),
   fun A hA ⟨x_0,hx_0A⟩=>by
    by_cases hAS : ∃ x,E x A/\E x S
    · have hP : SP E ![0,1,1] (fun ρ=>E (ρ 0) (ρ 1)/\E (ρ 0) (ρ 2)) :=
       SP.and (SP.ma 0 1 (by decide)) (SP.ma 0 2 (by decide))
      rcases hP.cp hN ![A,S] with ⟨AS,hAS_set⟩
      have hAS' : ∀ x,E x AS↔E x A/\E x S := fun x=>by simpa using hAS_set x
      rcases hAS with ⟨x_1,hx_1A,hx_1S⟩; rcases hwoS.2.2 AS (fun x hx=>((hAS' x).mp hx).2) ⟨x_1,(hAS' x_1).mpr ⟨hx_1A,hx_1S⟩⟩ with ⟨m,hmAS,hm_least⟩; rcases (hAS' m).mp hmAS with ⟨hmA,hmS⟩; refine ⟨m,hmA,fun y hyA=>?_⟩; rcases (hWstar y).mp (hA y hyA) with hyS | rfl
      · exact (hRW_rel m y).mpr (o1 ⟨hmS,hyS,hm_least y ((hAS' y).mpr ⟨hyA,hyS⟩)⟩)
      · exact (hRW_rel m y).mpr (o2 ⟨hA m hmA,rfl⟩)
    · push Not at hAS; have hx0b : x_0 = b := Or.resolve_left ((hWstar x_0).mp (hA x_0 hx_0A)) (hAS x_0 hx_0A); refine ⟨x_0,hx_0A,fun y hyA=>?_⟩; have hyb : y = b := Or.resolve_left ((hWstar y).mp (hA y hyA)) (hAS y hyA)
      exact (hRW_rel x_0 y).mpr (o2 ⟨hA x_0 hx_0A,hyb⟩)⟩
 have hno11 : ∀ (φ : Fin 11->M) (z0 : M),¬ HNC E 11 Ws φ z0 := by
  intro φ z0 h11; rcases nfu_dse hN hcl haL hbL hcL hwoWstar with ⟨gx,gy,gz,hsp⟩
  have hstrict := nfu_sps hN hcl hfree hwoWstar
   ⟨a,(hWstar a).mpr (o1 haS)⟩ h11 hsp
  have hgx_in_S : ∀ w t,E w Ws->RH E gx w t->E t S := fun w t hw hgx =>
   (hS' t).mpr ⟨(rh_cod hN.1 hsp.1 hgx).2, Ws,rWs,gx,gy,gz,w,hwoWstar,hsp,hw,hgx⟩
  have hgx_inc : ∀ u v tu tv,E u Ws->E v Ws->RS E rWs u v →
   RH E gx u tu->RH E gx v tv->RS E rS tu tv := by
   intro u v tu tv hu hv huv htu htv; have hstL := hstrict u v tu tv hu hv huv htu htv; exact ⟨(hRS_rel tu tv).mpr ⟨hgx_in_S u tu hu htu,hgx_in_S v tv hv htv,hstL.1⟩,fun h=>hstL.2 h.symm⟩
  have hle_gx : ∀ u t,E u S->RH E gx u t->RH E rS u t := by
   by_contra hbad; push Not at hbad
   have hP : SP E ![0,3,3] (fun ρ =>
    ∃ t : M,RH E (ρ 1) (ρ 0) t/\¬ RH E (ρ 2) (ρ 0) t) :=
    SP.ex 0 (SP.and
     (SP.rh (fs 1) (fs 0) 0 (by decide) (by decide))
     (SP.not (SP.rh (fs 2) (fs 0) 0 (by decide) (by decide))))
   have hne : ∃ u,E u S/\∃ t,RH E gx u t/\¬ RH E rS u t := by
    rcases hbad with ⟨u,t,huS,hgx,hn⟩; exact ⟨u,huS,t,hgx,hn⟩
   rcases nfu_min hN hwoS hP ![gx,rS] (by simpa using hne) with ⟨u,huS,hm,hleast⟩; rcases (by simpa using hm : ∃ t,RH E gx u t/\¬ RH E rS u t) with ⟨t,htu,hnot⟩; have htS : E t S := hgx_in_S u t ((hWstar u).mpr (o1 huS)) htu
   have htu_st : RS E rS t u := by
    rcases hwoS.2.1 t u htS huS with h | h
    · exact ⟨h,fun heq=>hnot (heq ▸ hwoS.1.2.1 t htS)⟩
    · exact (hnot h).elim
   rcases hsp.1.2 t ((hWstar t).mpr (o1 htS)) with ⟨gt,⟨_,hgt⟩,_⟩; have htu_W : RS E rWs t u := ⟨(hRW_rel t u).mpr (o1 ⟨htS,huS,htu_st.1⟩),htu_st.2⟩; have hgt_st := hgx_inc t u gt t ((hWstar t).mpr (o1 htS)) ((hWstar u).mpr (o1 huS)) htu_W hgt htu
   have hnot_gt : ¬ RH E rS t gt := fun h =>
    hgt_st.2 (hwoS.1.2.2.1 gt t (hgx_in_S t gt ((hWstar t).mpr (o1 htS)) hgt) htS hgt_st.1 h)
   have hut := hleast t htS (by simpa using ⟨gt,hgt,hnot_gt⟩); exact htu_st.2 (hwoS.1.2.2.1 t u htS huS htu_st.1 hut)
  have hbW : E b Ws := (hWstar b).mpr (o2 rfl); rcases hsp.1.2 b hbW with ⟨tb,⟨_,htb⟩,_⟩; have htbS : E tb S := hgx_in_S b tb hbW htb; have htbW : E tb Ws := (hWstar tb).mpr (o1 htbS); have htb_lt_b : RS E rWs tb b := ⟨(hRW_rel tb b).mpr (o2 ⟨htbW,rfl⟩),fun h=>hb_not_S (h ▸ htbS)⟩; rcases hsp.1.2 tb htbW with ⟨gtb,⟨_,hgtb⟩,_⟩; have hst := hgx_inc tb b gtb tb htbW hbW htb_lt_b hgtb htb; have hle := hle_gx tb gtb htbS hgtb; exact hst.2 (hwoS.1.2.2.1 gtb tb (hgx_in_S tb gtb htbW hgtb) htbS hst.1 hle)
 exact ⟨S,rS,Ws,rWs,hSL,haS,hb_not_S,hwoS, ⟨haS,fun u huS=>(hRS_rel a u).mpr ⟨haS,huS,hS_le_a u huS⟩⟩, hRS_rel,hWstar,hRW_rel,hwoWstar,hno11⟩
def ISP {M : Type u} (E : M->M->Prop) (W R : M) : ℕ->M->M->Prop
 | 0,u,v=>E u W/\u = v
 | k + 1,u,v=>∃ w : M,ISP E W R k u w/\IM E W R w v
lemma SP.isp {n : ℕ} {τ : Fin n->ℤ}
 (w r u v : Fin n) (k : ℕ)
 (huv : τ u = τ v) (hw : τ u + 1 = τ w) (hr : τ u + 3 = τ r) :
 SP E τ (fun ρ=>ISP E (ρ w) (ρ r) k (ρ u) (ρ v)) := by
 induction k generalizing n τ w r u v with
 | zero =>
  unfold ISP
  exact SP.and (SP.ma u w hw) (SP.eq u v huv)
 | succ m ih =>
  unfold ISP
  exact SP.ex (τ u)
   (SP.and
    (ih w.succ r.succ u.succ 0 (by simp only [cz,cs])
     (by simp only [cz,cs]; omega)
     (by simp only [cz,cs]; omega))
    (SP.iim w.succ r.succ 0 v.succ
     (by simp only [cz,cs]; omega)
     (by simp only [cz,cs]; omega)
     (by simp only [cz,cs]; omega)))
lemma is_inj {W R u_1 u_2 v : M} (hwo : IWO E W R)
 (h1 : IM E W R u_1 v) (h2 : IM E W R u_2 v) : u_1 = u_2 := by
 rcases hwo.2.1 u_1 u_2 h1.1 h2.1 with h12 | h21
 · by_cases heq : u_1 = u_2
   · exact heq
   · have hle := h1.2.2.2 u_2 h2.1 ⟨h12,heq⟩; exact (h2.2.2.1.2 (hwo.1.2.2.1 u_2 v h2.1 h2.2.1 h2.2.2.1.1 hle)).elim
 · by_cases heq : u_2 = u_1
   · exact heq.symm
   · have hle := h2.2.2.2 u_1 h1.1 ⟨h21,heq⟩; exact (h1.2.2.1.2 (hwo.1.2.2.1 u_1 v h1.1 h1.2.1 h1.2.2.1.1 hle)).elim
lemma isSuccPow_mem_left {W R u v : M} {k : ℕ} (h : ISP E W R k u v) : E u W := by
 induction k generalizing v with
 | zero=>exact h.1
 | succ m ih=>rcases h with ⟨w,hw,_⟩; exact ih hw
lemma sp_mr {W R u v : M} {k : ℕ} (h : ISP E W R k u v) : E v W := by
 cases k with
 | zero=>exact h.2 ▸ h.1
 | succ m=>rcases h with ⟨_,_,his⟩; exact his.2.1
lemma sp_uq {W R u v_1 v_2 : M} (hpo : IPO E W R) {k : ℕ}
 (h1 : ISP E W R k u v_1) (h2 : ISP E W R k u v_2) : v_1 = v_2 := by
 induction k generalizing v_1 v_2 with
 | zero=>exact h1.2.symm.trans h2.2
 | succ m ih =>
  rcases h1 with ⟨w_1,hw_1,hs_1⟩; rcases h2 with ⟨w_2,hw_2,hs_2⟩; have := ih hw_1 hw_2; subst this; exact isImmSucc_unique hpo hs_1 hs_2
lemma sp_inj {W R u_1 u_2 v : M} (hwo : IWO E W R) {k : ℕ}
 (h1 : ISP E W R k u_1 v) (h2 : ISP E W R k u_2 v) : u_1 = u_2 := by
 induction k generalizing v with
 | zero=>exact h1.2.trans h2.2.symm
 | succ m ih =>
  rcases h1 with ⟨w_1,hw_1,hs_1⟩; rcases h2 with ⟨w_2,hw_2,hs_2⟩; have := is_inj hwo hs_1 hs_2; subst this; exact ih hw_1 hw_2
lemma sp_add {W R u v : M} {m n : ℕ} :
 ISP E W R (m + n) u v↔∃ w : M,ISP E W R m u w/\ISP E W R n w v := by
 induction n generalizing v with
 | zero =>
  constructor
  · intro h; exact ⟨v,h,sp_mr h,rfl⟩
  · rintro ⟨w,h1,_,rfl⟩; exact h1
 | succ k ih =>
  constructor
  · rintro ⟨z,hz,his⟩; rcases ih.mp hz with ⟨w,hw1,hw2⟩; exact ⟨w,hw1,z,hw2,his⟩
  · rintro ⟨w,hw1,z,hw2,his⟩; exact ⟨z,ih.mpr ⟨w,hw1,hw2⟩,his⟩
lemma sp_le {W R u v : M} (hpo : IPO E W R) {k : ℕ}
 (h : ISP E W R k u v) : RH E R u v := by
 induction k generalizing v with
 | zero=>rw [← h.2]; exact hpo.2.1 u h.1
 | succ m ih =>
  rcases h with ⟨w,hw,his⟩; exact hpo.2.2.2 u w v (isSuccPow_mem_left hw) his.1 his.2.1 (ih hw) his.2.2.1.1
lemma sp_st {W R u v : M} (hpo : IPO E W R) {k : ℕ} (hk : 0 < k)
 (h : ISP E W R k u v) : RS E R u v := by
 cases k with
 | zero=>omega
 | succ m =>
  rcases h with ⟨w,hw,his⟩; have hle := sp_le hpo hw; refine ⟨hpo.2.2.2 u w v (isSuccPow_mem_left hw) his.1 his.2.1 hle his.2.2.1.1,fun heq=>?_⟩; subst heq; exact his.2.2.1.2 (hpo.2.2.1 w u his.1 his.2.1 his.2.2.1.1 hle)
lemma isSuccPow_eq_index {W R u v : M} (hpo : IPO E W R) {k1 k2 : ℕ}
 (h1 : ISP E W R k1 u v) (h2 : ISP E W R k2 u v) : k1 = k2 := by
 by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
 · obtain ⟨d,hd,rfl⟩ : ∃ d,0 < d/\k2 = k1 + d := ⟨k2 - k1,by omega,by omega⟩; rcases sp_add.mp h2 with ⟨w,hw1,hw2⟩; have := sp_uq hpo h1 hw1; subst this; exact (sp_st hpo hd hw2).2 rfl
 · obtain ⟨d,hd,rfl⟩ : ∃ d,0 < d/\k1 = k2 + d := ⟨k1 - k2,by omega,by omega⟩; rcases sp_add.mp h1 with ⟨w,hw1,hw2⟩; have := sp_uq hpo h2 hw1; subst this; exact (sp_st hpo hd hw2).2 rfl
lemma isSuccPow_mono_lt {W R u_1 u_2 v_1 v_2 : M} (hwo : IWO E W R) {k : ℕ}
 (h1 : ISP E W R k u_1 v_1) (h2 : ISP E W R k u_2 v_2)
 (hlt : RS E R u_1 u_2) : RS E R v_1 v_2 := by
 induction k generalizing v_1 v_2 with
 | zero=>rw [← h1.2,← h2.2]; exact hlt
 | succ m ih =>
  rcases h1 with ⟨w_1,hw_1,hs_1⟩; rcases h2 with ⟨w_2,hw_2,hs_2⟩; have hwlt := ih hw_1 hw_2; have hle1 : RH E R v_1 w_2 := hs_1.2.2.2 w_2 hs_2.1 hwlt; refine ⟨hwo.1.2.2.2 v_1 w_2 v_2 hs_1.2.1 hs_2.1 hs_2.2.1 hle1 hs_2.2.2.1.1,fun heq=>?_⟩; subst heq; exact hs_2.2.2.1.2 (hwo.1.2.2.1 w_2 v_1 hs_2.1 hs_1.2.1 hs_2.2.2.1.1 hle1)
lemma nfu_cpf (hN : IsNFUModel M E) (k : ℕ) {W : M}
 (hfin : Finite {x : M // E x W}) :
 ∃ (φ : Fin k->M) (z0 : M),HNC E k W φ z0 := by
 classical
 haveI : Fintype {x : M // E x W} := Fintype.ofFinite _
 let m := Fintype.card {x : M // E x W}; let eW : Fin m ≃ {x : M // E x W} := (Fintype.equivFin _).symm
 haveI : Infinite M := nfu_infinite hN
 let ι : ℕ ↪ M := Infinite.natEmbedding M
 have hmk : ∀ i : Fin k,∃ f : M,∀ p : M,E p f ↔
  ∃ j : Fin m,IP E (eW j).1 (ι (i.val * m + j.val)) p := by
  intro i; have hp_ex : ∀ j : Fin m,∃ p : M,IP E (eW j).1 (ι (i.val * m + j.val)) p := fun j=>nfu_pr hN _ _
  choose pr hpr using hp_ex
  rcases nfu_finset hN (Finset.univ.image pr) with ⟨f,hf⟩; refine ⟨f,fun p=>?_⟩; rw [hf,Finset.mem_image]; constructor
  · rintro ⟨j,_,rfl⟩; exact ⟨j,hpr j⟩
  · rintro ⟨j,hpj⟩; exact ⟨j,Finset.mem_univ j,ip_uq hN.1 (hpr j) hpj⟩
 choose φ hφ using hmk
 have hrel : ∀ (i : Fin k) (w y : M),RH E (φ i) w y ↔
  ∃ j : Fin m,w = (eW j).1/\y = ι (i.val * m + j.val) := by
  intro i w y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hφ i p).mp hm with ⟨j,hpj⟩; exact ⟨j,ip_inj hN.1 hp hpj⟩
  · rintro ⟨j,rfl,rfl⟩; rcases nfu_pr hN (eW j).1 (ι (i.val * m + j.val)) with ⟨p,hp⟩; exact ⟨p,hp,(hφ i p).mpr ⟨j,hp⟩⟩
 refine ⟨φ,ι (k * m),?_,?_,?_,?_⟩
 · intro i p hp; rcases (hφ i p).mp hp with ⟨j,hpj⟩; exact ⟨(eW j).1,ι (i.val * m + j.val),(eW j).2,hpj⟩
 · intro i w hw; let j := eW.symm ⟨w,hw⟩; refine ⟨ι (i.val * m + j.val),(hrel i w _).mpr ⟨j,by simp [j],rfl⟩,?_⟩; intro y hy; rcases (hrel i w y).mp hy with ⟨j',hw',rfl⟩; have hjeq : j' = j := eW.injective (Subtype.ext (by simp [j,hw'])); rw [hjeq]
 · intro i_1 i_2 w_1 w_2 y h1 h2; rcases (hrel i_1 w_1 y).mp h1 with ⟨j_1,rfl,hy1⟩; rcases (hrel i_2 w_2 y).mp h2 with ⟨j_2,rfl,hy2⟩; have hnat : i_1.val * m + j_1.val = i_2.val * m + j_2.val := ι.injective (hy1.symm.trans hy2)
   have hi : i_1.val = i_2.val := by
    have h1lt : j_1.val < m := j_1.isLt; have h2lt : j_2.val < m := j_2.isLt
    nlinarith
   have hj : j_1.val = j_2.val := by rw [hi] at hnat; omega
   exact ⟨Fin.ext hi,by rw [Fin.ext hj]⟩
 · intro i w h; rcases (hrel i w (ι (k * m))).mp h with ⟨j,_,hy⟩; have hnat : k * m = i.val * m + j.val := ι.injective hy; have h1lt : j.val < m := j.isLt; have hilt : i.val + 1<=k := i.isLt
   nlinarith
def SameBlock {M : Type u} (E : M->M->Prop) (W R u v : M) : Prop := E u W/\E v W ∧
 ∀ I : M,E u I->(∀ x y : M,IM E W R x y->(E x I↔E y I))->E v I
lemma SP.sameBlock {n : ℕ} {τ : Fin n->ℤ}
 (w r u v : Fin n) (huv : τ u = τ v) (hw : τ u + 1 = τ w) (hr : τ u + 3 = τ r) :
 SP E τ (fun ρ=>SameBlock E (ρ w) (ρ r) (ρ u) (ρ v)) := by
 unfold SameBlock
 exact SP.and (SP.ma u w hw)
  (SP.and (SP.ma v w (by omega))
   (SP.all (τ u + 1)
    (SP.imp (SP.ma u.succ 0 (by simp only [cz,cs]))
     (SP.imp (SP.all (τ u) (SP.all (τ u) (SP.imp (SP.iim w.succ.succ.succ r.succ.succ.succ (fs 0) 0
      (by simp only [cz,cs])
      (by simp only [cz,cs]; omega)
      (by simp only [cz,cs]; omega))
      (SP.iff
       (SP.ma (fs 0) (f2 0) (by simp only [cz,cs]))
       (SP.ma 0 (f2 0) (by simp only [cz,cs]))))))
      (SP.ma v.succ 0 (by simp only [cz,cs]; omega))))))
def BMU {M : Type u} (E : M->M->Prop) (W R u f : M) : Prop := E u W ∧
 (∀ p : M,E p f->∃ x y : M,SameBlock E W R x u/\RH E R x u ∧ SameBlock E W R y u/\IP E x y p) ∧
 (∀ x : M,SameBlock E W R x u->RH E R x u->∃! y : M,SameBlock E W R y u/\RH E f x y) ∧
 (∀ x : M,SameBlock E W R x u->(∀ z : M,SameBlock E W R z u->RH E R x z) → RH E f x x) ∧
 (∀ x x' : M,SameBlock E W R x u->SameBlock E W R x' u->RH E R x' u → IM E W R x x'->∀ y y' : M,RH E f x y->RH E f x' y' → ISP E W R 24 y y')
lemma SP.ibmu {n : ℕ} {τ : Fin n->ℤ}
 (w r u f : Fin n) (hw : τ u + 1 = τ w) (hr : τ u + 3 = τ r) (hf : τ u + 3 = τ f) :
 SP E τ (fun ρ=>BMU E (ρ w) (ρ r) (ρ u) (ρ f)) := by
 unfold BMU
 exact SP.and (SP.ma u w hw)
  (SP.and (SP.all (τ u + 2)
   (SP.imp (SP.ma 0 f.succ (by simp only [cz,cs]; omega))
    (SP.ex (τ u) (SP.ex (τ u) (SP.and (SP.sameBlock w.succ.succ.succ r.succ.succ.succ (fs 0) u.succ.succ.succ
     (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
     (SP.and (SP.rh r.succ.succ.succ (fs 0) u.succ.succ.succ
      (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
      (SP.and (SP.sameBlock w.succ.succ.succ r.succ.succ.succ 0 u.succ.succ.succ
       (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
       (SP.ip (fs 0) 0 (f2 0)
        (by simp only [cz,cs]) (by simp only [cz,cs])))))))))
   (SP.and (SP.all (τ u)
    (SP.imp (SP.sameBlock w.succ r.succ 0 u.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
     (SP.imp (SP.rh r.succ 0 u.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
      (SP.ex (τ u) (SP.and
       (SP.and (SP.sameBlock w.succ.succ r.succ.succ 0 u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.rh f.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))
       (SP.all (τ u) (SP.imp
        (SP.and (SP.sameBlock w.succ.succ.succ r.succ.succ.succ 0 u.succ.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.rh f.succ.succ.succ (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))
        (SP.eq 0 (fs 0) (by simp only [cz,cs])))))))))
    (SP.and (SP.all (τ u)
     (SP.imp (SP.sameBlock w.succ r.succ 0 u.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
      (SP.imp (SP.all (τ u)
       (SP.imp (SP.sameBlock w.succ.succ r.succ.succ 0 u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.rh r.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega))))
       (SP.rh f.succ 0 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))))
     (let sh := fun (k : Fin n)=>k.succ.succ.succ.succ
      let i_y' : Fin (n + 4) := 0; let i_y  : Fin (n + 4) := fs 0; let i_x' : Fin (n + 4) := f2 0; let i_x  : Fin (n + 4) := f3 0
      SP.all (τ u) (SP.all (τ u)
       (SP.imp (SP.sameBlock w.succ.succ r.succ.succ (fs 0) u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
        (SP.imp (SP.sameBlock w.succ.succ r.succ.succ 0 u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
         (SP.imp (SP.rh r.succ.succ 0 u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
          (SP.imp (SP.iim w.succ.succ r.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
           (SP.all (τ u) (SP.all (τ u)
            (SP.imp (SP.rh (sh f) i_x i_y (by simp only [i_x,i_y,cz,cs]) (by simp only [sh,i_x,cz,cs]; omega))
             (SP.imp (SP.rh (sh f) i_x' i_y' (by simp only [i_x',i_y',cz,cs]) (by simp only [sh,i_x',cz,cs]; omega))
              (SP.isp (sh w) (sh r) i_y i_y' 24
               (by simp only [i_y,i_y',cz,cs])
               (by simp only [sh,i_y,cz,cs]; omega)
               (by simp only [sh,i_y,cz,cs]; omega)))))))))))))))
lemma nfu_sbp (hN : IsNFUModel M E) {W R : M} (hwo : IWO E W R) :
 (∀ u,E u W->SameBlock E W R u u) ∧
 (∀ u v,SameBlock E W R u v->SameBlock E W R v u) ∧
 (∀ u v w,SameBlock E W R u v->SameBlock E W R v w->SameBlock E W R u w) ∧
 (∀ u v,IM E W R u v->SameBlock E W R u v) ∧
 (∀ u v w,SameBlock E W R u w->E v W->RH E R u v->RH E R v w → SameBlock E W R u v) ∧
 (∀ u v,SameBlock E W R u v->RS E R u v →
  ∃ p,SameBlock E W R p u/\IM E W R p v) := by
 have hrefl : ∀ u,E u W->SameBlock E W R u u := fun u hu=>⟨hu,hu,fun _ hI _=>hI⟩
 have hsymm : ∀ u v,SameBlock E W R u v->SameBlock E W R v u := by
  intro u v ⟨hu,hv,huv⟩; refine ⟨hv,hu,fun I hvI hcl=>?_⟩; by_contra huI; rcases nfu_sdiff hN W I with ⟨J,hJ⟩; have huJ : E u J := (hJ u).mpr ⟨hu,huI⟩
  have hclJ : ∀ x y,IM E W R x y->(E x J↔E y J) := fun x y his=>by
   rw [hJ,hJ,hcl x y his]; simp [his.1,his.2.1]
  exact ((hJ v).mp (huv J huJ hclJ)).2 hvI
 have htrans : ∀ u v w,SameBlock E W R u v->SameBlock E W R v w->SameBlock E W R u w := fun u v w ⟨hu,_,huv⟩ ⟨_,hw,hvw⟩=>⟨hu,hw,fun I huI hcl=>hvw I (huv I huI hcl) hcl⟩; have hsucc : ∀ u v,IM E W R u v->SameBlock E W R u v := fun u v his=>⟨his.1,his.2.1,fun I huI hcl=>(hcl u v his).mp huI⟩
 have hconv : ∀ u v w,SameBlock E W R u w->E v W->RH E R u v->RH E R v w →
  SameBlock E W R u v := by
  intro u v w ⟨hu,hw,huw⟩ hv huv hvw; refine ⟨hu,hv,fun I huI hcl=>?_⟩; by_contra hvI
  have hJP : SP E ![0,1,3,0,1] (fun ρ =>
   E (ρ 0) (ρ 1) ∧
   (RH E (ρ 2) (ρ 0) (ρ 3) ∨ ∀ x : M,E x (ρ 1)->RH E (ρ 2) (ρ 3) x->RH E (ρ 2) x (ρ 0)->E x (ρ 4))) :=
   SP.and (SP.ma 0 1 (by decide))
    (SP.or (SP.rh 2 0 3 (by decide) (by decide))
     (SP.all 0 (SP.imp (SP.ma 0 (fs 1) (by decide))
      (SP.imp (SP.rh (fs 2) (fs 3) 0 (by decide) (by decide))
       (SP.imp (SP.rh (fs 2) 0 (fs 0) (by decide) (by decide))
        (SP.ma 0 (fs 4) (by decide)))))))
  rcases hJP.cp hN ![W,R,u,I] with ⟨J,hJ⟩
  have hJ' : ∀ z,E z J↔E z W/\(RH E R z u ∨
   ∀ x,E x W->RH E R u x->RH E R x z->E x I) := fun z=>by simpa using hJ z
  have huJ : E u J := (hJ' u).mpr ⟨hu,o1 (hwo.1.2.1 u hu)⟩
  have hclJ : ∀ x y,IM E W R x y->(E x J↔E y J) := by
   intro x y his; constructor
   · intro hxJ; rcases (hJ' x).mp hxJ with ⟨hxW,hxu | hseg⟩
     · by_cases hxu_eq : x = u
       · subst hxu_eq; refine (hJ' y).mpr ⟨his.2.1,o2 fun t htW hut hty=>?_⟩
         by_cases htu : t = x
         · exact htu ▸ huI
         · have hyt := his.2.2.2 t htW ⟨hut,fun h=>htu h.symm⟩; have hteq := hwo.1.2.2.1 t y htW his.2.1 hty hyt; exact hteq ▸ (hcl x y his).mp huI
       · exact (hJ' y).mpr ⟨his.2.1,o1 (his.2.2.2 u hu ⟨hxu,hxu_eq⟩)⟩
     · refine (hJ' y).mpr ⟨his.2.1,o2 fun t htW hut hty=>?_⟩
       by_cases hty_eq : t = y
       · subst hty_eq; rcases hwo.2.1 u x hu hxW with hux | hxu
         · exact (hcl x t his).mp (hseg x hxW hux (hwo.1.2.1 x hxW))
         · by_cases hxue : x = u
           · subst hxue; exact (hcl x t his).mp huI
           · have hyt := his.2.2.2 u hu ⟨hxu,hxue⟩; have := hwo.1.2.2.1 u t hu his.2.1 hut hyt; exact this ▸ huI
       · have htx : RH E R t x := by
          rcases hwo.2.1 t x htW hxW with h | h
          · exact h
          · by_cases htxe : x = t
            · rw [htxe]; exact hwo.1.2.1 t htW
            · exact (hty_eq (hwo.1.2.2.1 t y htW his.2.1 hty (his.2.2.2 t htW ⟨h,htxe⟩))).elim
         exact hseg t htW hut htx
   · intro hyJ; rcases (hJ' y).mp hyJ with ⟨hyW,hyu | hseg⟩
     · exact (hJ' x).mpr ⟨his.1,o1 (hwo.1.2.2.2 x y u his.1 hyW hu his.2.2.1.1 hyu)⟩
     · exact (hJ' x).mpr ⟨his.1,o2 fun t htW hut htx =>
        hseg t htW hut (hwo.1.2.2.2 t x y htW his.1 hyW htx his.2.2.1.1)⟩
  have hwJ := huw J huJ hclJ; rcases ((hJ' w).mp hwJ).2 with hwu | hseg
  · have hvu := hwo.1.2.2.2 v w u hv hw hu hvw hwu; have := hwo.1.2.2.1 u v hu hv huv hvu; exact hvI (this ▸ huI)
  · exact hvI (hseg v hv huv hvw)
 have hpred : ∀ u v,SameBlock E W R u v->RS E R u v →
  ∃ p,SameBlock E W R p u/\IM E W R p v := by
  intro u v huv hlt; rcases o_tri hwo.1 hwo.2.1 huv.2.1 with h0 | ⟨p,hpW,his⟩ | hlim
  · exact (hlt.2 (hwo.1.2.2.1 u v huv.1 huv.2.1 hlt.1 (h0.2 u huv.1))).elim
  · exact ⟨p,htrans p v u (hsucc p v his) (hsymm u v huv),his⟩
  ·
   have hIP : SP E ![0,1,3,0] (fun ρ=>E (ρ 0) (ρ 1)/\RS E (ρ 2) (ρ 0) (ρ 3)) :=
    SP.and (SP.ma 0 1 (by decide)) (SP.rs 2 0 3 (by decide) (by decide))
   rcases hIP.cp hN ![W,R,v] with ⟨I,hI⟩
   have hI' : ∀ z,E z I↔E z W/\RS E R z v := fun z=>by simpa using hI z
   have hclI : ∀ x y,IM E W R x y->(E x I↔E y I) := by
    intro x y his; constructor
    · intro hxI; have hxlt := ((hI' x).mp hxI).2; have hy_le := his.2.2.2 v huv.2.1 hxlt; have hy_ne : y ≠ v := fun heq=>hlim.2.2 x his.1 hxlt (heq ▸ his); exact (hI' y).mpr ⟨his.2.1,hy_le,hy_ne⟩
    · intro hyI; have hylt := ((hI' y).mp hyI).2; exact (hI' x).mpr ⟨his.1,hwo.1.2.2.2 x y v his.1 his.2.1 huv.2.1 his.2.2.1.1 hylt.1, fun heq=>his.2.2.1.2 (hwo.1.2.2.1 x y his.1 his.2.1 his.2.2.1.1 (heq ▸ hylt.1))⟩
   exact (((hI' v).mp (huv.2.2 I ((hI' u).mpr ⟨huv.1,hlt⟩) hclI)).2.2 rfl).elim
 exact ⟨hrefl,hsymm,htrans,hsucc,hconv,hpred⟩
lemma nfu_11l (hN : IsNFUModel M E)
 {S rS Ws rWs b : M}
 (hb_not_S : ¬ E b S)
 (hwoS : IWO E S rS)
 (hWstar : ∀ u : M,E u Ws↔E u S\/u = b)
 (hRW_rel : ∀ u v : M,RH E rWs u v ↔ (E u S/\E v S/\RH E rS u v)\/(E u Ws/\v = b))
 (hwoWstar : IWO E Ws rWs)
 (T_tail S_lim : M)
 (hT_tail : ∀ u : M,E u T_tail ↔ E u S/\∃ m : M,E m S/\(∀ x : M,E x S->RH E rS x m)/\SameBlock E S rS u m)
 (hS_lim : ∀ u : M,E u S_lim↔E u S/\¬ E u T_tail)
 (hne_lim : ∃ u : M,E u S_lim) :
 ∃ (φ : Fin 11->M) (z0 : M),HNC E 11 Ws φ z0 := by
 have ⟨hsb_refl,hsb_symm,hsb_trans,hsb_succ,hsb_conv,hsb_pred⟩ := nfu_sbp hN hwoS
 have hSlim_down : ∀ x y,E x S->E y S_lim->RH E rS x y->E x S_lim := by
  intro x y hxS hyLim hxy; refine (hS_lim x).mpr ⟨hxS,fun hxT=>((hS_lim y).mp hyLim).2 ?_⟩; rcases (hT_tail x).mp hxT with ⟨_,m,hmS,hmax,hxm⟩; exact (hT_tail y).mpr ⟨((hS_lim y).mp hyLim).1,m,hmS,hmax, hsb_trans y x m (hsb_symm x y (hsb_conv x y m hxm ((hS_lim y).mp hyLim).1 hxy (hmax y ((hS_lim y).mp hyLim).1))) hxm⟩
 have hRlimP : SP E ![2,1,3] (fun ρ =>
  ∃ x y : M,E x (ρ 1)/\E y (ρ 1)/\IP E x y (ρ 0)/\RH E (ρ 2) x y) :=
  SP.ex 0 (SP.ex 0
   (SP.and (SP.ma (fs 0) (f2 1) (by decide))
    (SP.and (SP.ma 0 (f2 1) (by decide))
     (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
      (SP.rh (f2 2) (fs 0) 0 (by decide) (by decide))))))
 rcases hRlimP.cp hN ![S_lim,rS] with ⟨R_lim,hRlim_p0⟩
 have hRlim_p : ∀ p : M,E p R_lim ↔ ∃ x y : M,E x S_lim/\E y S_lim/\IP E x y p/\RH E rS x y :=
  fun p=>by simpa using hRlim_p0 p
 have hRlim : ∀ x y,RH E R_lim x y↔E x S_lim/\E y S_lim/\RH E rS x y := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRlim_p p).mp hm with ⟨x',y',hx',hy',hp',hle⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy',hle⟩
  · rintro ⟨hx,hy,hle⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hRlim_p p).mpr ⟨x,y,hx,hy,hp,hle⟩⟩
 have hwoLim : IWO E S_lim R_lim := by
  refine ⟨⟨fun p hp=>by
   rcases (hRlim_p p).mp hp with ⟨x,y,hx,hy,hp',_⟩; exact ⟨x,y,hx,hy,hp'⟩,
   fun x hx=>(hRlim x x).mpr ⟨hx,hx,hwoS.1.2.1 x ((hS_lim x).mp hx).1⟩,
   fun x y hx hy h1 h2=>hwoS.1.2.2.1 x y ((hS_lim x).mp hx).1 ((hS_lim y).mp hy).1 ((hRlim x y).mp h1).2.2 ((hRlim y x).mp h2).2.2,
   fun x y z hx hy hz h1 h2=>(hRlim x z).mpr ⟨hx,hz, hwoS.1.2.2.2 x y z ((hS_lim x).mp hx).1 ((hS_lim y).mp hy).1 ((hS_lim z).mp hz).1 ((hRlim x y).mp h1).2.2 ((hRlim y z).mp h2).2.2⟩⟩,
   fun x y hx hy=>by
    rcases hwoS.2.1 x y ((hS_lim x).mp hx).1 ((hS_lim y).mp hy).1 with h | h
    · exact o1 ((hRlim x y).mpr ⟨hx,hy,h⟩)
    · exact o2 ((hRlim y x).mpr ⟨hy,hx,h⟩),
   fun A hA hne=>by
    rcases hwoS.2.2 A (fun x hx=>((hS_lim x).mp (hA x hx)).1) hne with ⟨m,hmA,hleast⟩
    exact ⟨m,hmA,fun x hxA=>(hRlim m x).mpr ⟨hA m hmA,hA x hxA,hleast x hxA⟩⟩⟩
 have hLim_has_succ : ∀ u,E u S_lim->∃ u',IM E S_lim R_lim u u' := by
  intro u huLim; have huS := ((hS_lim u).mp huLim).1
  have hnot_max : ∃ w,E w S/\RS E rS u w := by
   by_contra hno; push Not at hno
   have hmax : ∀ x,E x S->RH E rS x u := fun x hxS=>by
    rcases hwoS.2.1 x u hxS huS with h | h
    · exact h
    · by_cases hxe : x = u
      · rw [hxe]; exact hwoS.1.2.1 u huS
      · exact (hno x hxS ⟨h,fun heq=>hxe heq.symm⟩).elim
   exact ((hS_lim u).mp huLim).2 ((hT_tail u).mpr ⟨huS,u,huS,hmax,hsb_refl u huS⟩)
  have hP : SP E ![0,3,0] (fun ρ=>RS E (ρ 1) (ρ 2) (ρ 0)) :=
   SP.rs 1 2 0 (by decide) (by decide)
  rcases nfu_min hN hwoS hP ![rS,u] (by simpa using hnot_max) with ⟨u',hu'S,hst,hleast⟩
  have hst' : RS E rS u u' := by simpa using hst
  have hisS : IM E S rS u u' := ⟨huS,hu'S,hst',fun w hwS hwst=>hleast w hwS (by simpa using hwst)⟩
  have hu'Lim : E u' S_lim := by
   refine (hS_lim u').mpr ⟨hu'S,fun hu'T=>((hS_lim u).mp huLim).2 ?_⟩; rcases (hT_tail u').mp hu'T with ⟨_,m,hmS,hmax,hu'm⟩; exact (hT_tail u).mpr ⟨huS,m,hmS,hmax,hsb_trans u u' m (hsb_succ u u' hisS) hu'm⟩
  refine ⟨u',huLim,hu'Lim,⟨(hRlim u u').mpr ⟨huLim,hu'Lim,hst'.1⟩,hst'.2⟩,fun w hwLim hwst=>?_⟩; exact (hRlim u' w).mpr ⟨hu'Lim,hwLim,hisS.2.2.2 w ((hS_lim w).mp hwLim).1 ⟨((hRlim u w).mp hwst.1).2.2,hwst.2⟩⟩
 have hLim_has_succPow : ∀ (k : ℕ) (u : M),E u S_lim->∃ v,ISP E S_lim R_lim k u v := by
  intro k
  induction k with
  | zero=>intro u hu; exact ⟨u,hu,rfl⟩
  | succ m ih =>
   intro u hu; rcases ih u hu with ⟨w,hw⟩; rcases hLim_has_succ w (sp_mr hw) with ⟨v,hv⟩; exact ⟨v,w,hw,hv⟩
 have ⟨hlb_refl,hlb_symm,hlb_trans,hlb_succ,hlb_conv,hlb_pred⟩ := nfu_sbp hN hwoLim
 have hsuccPow_sb : ∀ (k : ℕ) (u v : M),ISP E S_lim R_lim k u v->SameBlock E S_lim R_lim u v := by
  intro k; induction k with
  | zero=>rintro u v ⟨hu,rfl⟩; exact hlb_refl u hu
  | succ m ih=>rintro u v ⟨w,hw,his⟩; exact hlb_trans u w v (ih u w hw) (hlb_succ w v his)
 have hbm_agree : ∀ u_1 u_2 f_1 f_2,SameBlock E S_lim R_lim u_1 u_2->RH E R_lim u_1 u_2 →
  BMU E S_lim R_lim u_1 f_1->BMU E S_lim R_lim u_2 f_2 →
  ∀ x y_1 y_2,SameBlock E S_lim R_lim x u_1->RH E R_lim x u_1 →
   RH E f_1 x y_1->RH E f_2 x y_2->y_1 = y_2 := by
  intro u_1 u_2 f_1 f_2 hsb12 hle12 hf_1 hf_2; by_contra hbad; push Not at hbad
  have hP : SP E ![0,1,3,0,3,3] (fun ρ =>
   SameBlock E (ρ 1) (ρ 2) (ρ 0) (ρ 3)/\RH E (ρ 2) (ρ 0) (ρ 3) ∧
   ∃ y_1 y_2 : M,RH E (ρ 4) (ρ 0) y_1/\RH E (ρ 5) (ρ 0) y_2/\y_1 ≠ y_2) :=
   SP.and (SP.sameBlock 1 2 0 3 (by decide) (by decide) (by decide))
    (SP.and (SP.rh 2 0 3 (by decide) (by decide))
     (SP.ex 0 (SP.ex 0 (SP.and
      (SP.rh (f2 4) (f2 0) (fs 0) (by decide) (by decide))
      (SP.and (SP.rh (f2 5) (f2 0) 0 (by decide) (by decide))
       (SP.not (SP.eq (fs 0) 0 (by decide))))))))
  have hne : ∃ x,E x S_lim/\SameBlock E S_lim R_lim x u_1/\RH E R_lim x u_1 ∧
   ∃ y_1 y_2,RH E f_1 x y_1/\RH E f_2 x y_2/\y_1 ≠ y_2 := by
   rcases hbad with ⟨x,y_1,y_2,hsbx,hlex,h1,h2,hne⟩; exact ⟨x,hsbx.1,hsbx,hlex,y_1,y_2,h1,h2,hne⟩
  rcases nfu_min hN hwoLim hP ![S_lim,R_lim,u_1,f_1,f_2] (by simpa using hne) with
   ⟨x,hxLim,hm,hleast⟩
  rcases (by simpa using hm : SameBlock E S_lim R_lim x u_1/\RH E R_lim x u_1 ∧
   ∃ y_1 y_2,RH E f_1 x y_1/\RH E f_2 x y_2/\y_1 ≠ y_2) with
   ⟨hsbx,hlex,y_1,y_2,h1,h2,hne_y⟩
  have hsbx2 := hlb_trans x u_1 u_2 hsbx hsb12; have hlex2 := hwoLim.1.2.2.2 x u_1 u_2 hxLim hf_1.1 hf_2.1 hlex hle12
  by_cases hmin_b : ∀ z,SameBlock E S_lim R_lim z u_1->RH E R_lim x z
  · have hf1xx := hf_1.2.2.2.1 x hsbx hmin_b; have hf2xx := hf_2.2.2.2.1 x hsbx2 fun z hz=>hmin_b z (hlb_trans z u_2 u_1 hz (hlb_symm u_1 u_2 hsb12))
    have hy1_eq := (hf_1.2.2.1 x hsbx hlex).unique
     ⟨by rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.1 p hm with ⟨_,_,_,_,hy,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hy,h1⟩
     ⟨hsbx,hf1xx⟩
    have hy2_eq := (hf_2.2.2.1 x hsbx2 hlex2).unique
     ⟨by rcases h2 with ⟨p,hp,hm⟩; rcases hf_2.2.1 p hm with ⟨_,_,_,_,hy,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hy,h2⟩
     ⟨hsbx2,hf2xx⟩
    exact hne_y (hy1_eq.trans hy2_eq.symm)
  · push Not at hmin_b; rcases hmin_b with ⟨z_0,hz0_sb,hz0_nle⟩
    have hz0_lt : RS E R_lim z_0 x := by
     rcases hwoLim.2.1 z_0 x hz0_sb.1 hxLim with h | h
     · exact ⟨h,fun heq=>hz0_nle (heq ▸ hwoLim.1.2.1 z_0 hz0_sb.1)⟩
     · exact (hz0_nle h).elim
    rcases hlb_pred z_0 x (hlb_trans z_0 u_1 x hz0_sb (hlb_symm x u_1 hsbx)) hz0_lt with ⟨p,hp_sb,his⟩; have hpsb1 := hlb_trans p z_0 u_1 hp_sb hz0_sb; have hple1 := hwoLim.1.2.2.2 p x u_1 his.1 hxLim hf_1.1 his.2.2.1.1 hlex; have hpsb2 := hlb_trans p u_1 u_2 hpsb1 hsb12; have hple2 := hwoLim.1.2.2.2 p u_1 u_2 his.1 hf_1.1 hf_2.1 hple1 hle12; rcases hf_1.2.2.1 p hpsb1 hple1 with ⟨yp1,⟨_,hyp1⟩,_⟩; rcases hf_2.2.2.1 p hpsb2 hple2 with ⟨yp2,⟨_,hyp2⟩,_⟩
    have hpeq : yp1 = yp2 := by
     by_contra hpne
     exact his.2.2.1.2 (hwoLim.1.2.2.1 p x his.1 hxLim his.2.2.1.1
      (hleast p his.1 (by dsimp; exact ⟨hpsb1,hple1,yp1,yp2,hyp1,hyp2,hpne⟩)))
    subst hpeq; have hsp1 := hf_1.2.2.2.2 p x hpsb1 hsbx hlex his yp1 y_1 hyp1 h1; have hsp2 := hf_2.2.2.2.2 p x hpsb2 hsbx2 hlex2 his yp1 y_2 hyp2 h2; exact hne_y (sp_uq hwoLim.1 hsp1 hsp2)
 have hbm_ex : ∀ u,E u S_lim->∃ f,BMU E S_lim R_lim u f := by
  by_contra hbad; push Not at hbad
  have hP : SP E ![0,1,3] (fun ρ=>¬ ∃ f : M,BMU E (ρ 1) (ρ 2) (ρ 0) f) :=
   SP.not (SP.ex 3 (SP.ibmu (fs 1) (fs 2) (fs 0) 0 (by decide) (by decide) (by decide)))
  rcases nfu_min hN hwoLim hP ![S_lim,R_lim] (by simpa using hbad) with ⟨u,huLim,hu_no,hu_least⟩
  have hu_no' : ∀ f,¬ BMU E S_lim R_lim u f := by simpa using hu_no
  by_cases hmin_b : ∀ z,SameBlock E S_lim R_lim z u->RH E R_lim u z
  · rcases nfu_pr hN u u with ⟨puu,hpuu⟩; rcases nfu_sg hN puu with ⟨f,hf⟩
    have hf_rel : ∀ x y,RH E f x y↔x = u/\y = u := by
     intro x y; constructor
     · rintro ⟨p,hp,hm⟩; exact ip_inj hN.1 hp ((hf p).mp hm ▸ hpuu)
     · rintro ⟨rfl,rfl⟩; exact ⟨puu,hpuu,(hf puu).mpr rfl⟩
    refine hu_no' f ⟨huLim, fun p hp=>⟨u,u,hlb_refl u huLim,hwoLim.1.2.1 u huLim,hlb_refl u huLim,(hf p).mp hp ▸ hpuu⟩, fun x hsbx hlex=>?_, fun x hsbx hminx=>?_, fun x x' hsbx hsbx' hlex' his y y' _ _=>?_⟩
    · have hxe : x = u := hwoLim.1.2.2.1 x u hsbx.1 huLim hlex (hmin_b x hsbx); subst hxe; exact ⟨x,⟨hsbx,(hf_rel x x).mpr ⟨rfl,rfl⟩⟩,fun y ⟨_,hy⟩=>((hf_rel x y).mp hy).2⟩
    · have hxe : x = u := hwoLim.1.2.2.1 x u hsbx.1 huLim (hminx u (hlb_refl u huLim)) (hmin_b x hsbx); subst hxe; exact (hf_rel x x).mpr ⟨rfl,rfl⟩
    · have hx'e : x' = u := hwoLim.1.2.2.1 x' u hsbx'.1 huLim hlex' (hmin_b x' hsbx'); subst hx'e; exact (his.2.2.1.2 (hwoLim.1.2.2.1 x x' his.1 huLim his.2.2.1.1 (hmin_b x hsbx))).elim
  · push Not at hmin_b; rcases hmin_b with ⟨z_0,hz0_sb,hz0_nle⟩
    have hz0_lt : RS E R_lim z_0 u := by
     rcases hwoLim.2.1 z_0 u hz0_sb.1 huLim with h | h
     · exact ⟨h,fun heq=>hz0_nle (heq ▸ hwoLim.1.2.1 z_0 hz0_sb.1)⟩
     · exact (hz0_nle h).elim
    rcases hlb_pred z_0 u (hlb_symm u z_0 (hlb_symm z_0 u hz0_sb)) hz0_lt with ⟨p,hp_sb,his⟩; have hpu_sb := hlb_trans p z_0 u hp_sb hz0_sb
    have hexp : ∃ fp,BMU E S_lim R_lim p fp := by
     by_contra hnop; exact his.2.2.1.2 (hwoLim.1.2.2.1 p u his.1 huLim his.2.2.1.1 (hu_least p his.1 (by simpa using hnop)))
    rcases hexp with ⟨fp,hfp⟩; rcases hfp.2.2.1 p (hlb_refl p his.1) (hwoLim.1.2.1 p his.1) with ⟨yp,⟨hyp_sb,hyp_rel⟩,_⟩; rcases hLim_has_succPow 24 yp hyp_sb.1 with ⟨yu,hyu_sp⟩; have hyu_sb := hlb_trans yu yp u (hlb_symm yp yu (hsuccPow_sb 24 yp yu hyu_sp)) (hlb_trans yp p u hyp_sb hpu_sb); rcases nfu_pr hN u yu with ⟨pu,hpu⟩; rcases nfu_sg hN pu with ⟨spu,hspu⟩; rcases nfu_un hN fp spu with ⟨fu,hfu⟩
    have hfu_rel : ∀ x y,RH E fu x y↔RH E fp x y\/(x = u/\y = yu) := by
     intro x y; constructor
     · rintro ⟨q,hq,hm⟩; rcases (hfu q).mp hm with h1 | h2
       · exact o1 ⟨q,hq,h1⟩
       · exact o2 (ip_inj hN.1 hq ((hspu q).mp h2 ▸ hpu))
     · rintro (⟨q,hq,h1⟩ | ⟨rfl,rfl⟩)
       · exact ⟨q,hq,(hfu q).mpr (o1 h1)⟩
       · exact ⟨pu,hpu,(hfu pu).mpr (o2 ((hspu pu).mpr rfl))⟩
    have hle_p : ∀ x,E x S_lim->RH E R_lim x u->x ≠ u->RH E R_lim x p := by
     intro x hx hxu hne; rcases hwoLim.2.1 x p hx his.1 with h | h
     · exact h
     · by_cases hxp : p = x
       · rw [hxp]; exact hwoLim.1.2.1 x hx
       · exact (hne (hwoLim.1.2.2.1 x u hx huLim hxu (his.2.2.2 x hx ⟨h,hxp⟩))).elim
    refine hu_no' fu ⟨huLim,?_,?_,?_,?_⟩
    · intro q hq; rcases (hfu q).mp hq with h1 | h2
      · rcases hfp.2.1 q h1 with ⟨x,y,hxsb,hxle,hysb,hqxy⟩; exact ⟨x,y,hlb_trans x p u hxsb hpu_sb,hwoLim.1.2.2.2 x p u hxsb.1 his.1 huLim hxle his.2.2.1.1, hlb_trans y p u hysb hpu_sb,hqxy⟩
      · exact ⟨u,yu,hlb_refl u huLim,hwoLim.1.2.1 u huLim,hyu_sb,(hspu q).mp h2 ▸ hpu⟩
    · intro x hsbx hlex
      by_cases hxu : x = u
      · subst hxu; refine ⟨yu,⟨hyu_sb,(hfu_rel x yu).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro y ⟨_,hy⟩; rcases (hfu_rel x y).mp hy with ⟨q,hq,hmq⟩ | ⟨_,rfl⟩
        · rcases hfp.2.1 q hmq with ⟨x',_,_,hx'le,_,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwoLim.1.2.2.1 p x his.1 huLim his.2.2.1.1 hx'le)).elim
        · rfl
      · have hxle_p := hle_p x hsbx.1 hlex hxu; have hxsb_p := hlb_trans x u p hsbx (hlb_symm p u hpu_sb); rcases hfp.2.2.1 x hxsb_p hxle_p with ⟨y,⟨hysb,hyrel⟩,huniq⟩; refine ⟨y,⟨hlb_trans y p u hysb hpu_sb,(hfu_rel x y).mpr (o1 hyrel)⟩,?_⟩; rintro y' ⟨hy'sb,hy'rel⟩; rcases (hfu_rel x y').mp hy'rel with h1 | ⟨heq,_⟩
        · exact huniq y' ⟨hlb_trans y' u p hy'sb (hlb_symm p u hpu_sb),h1⟩
        · exact (hxu heq).elim
    · intro x hsbx hminx; have hxsb_p := hlb_trans x u p hsbx (hlb_symm p u hpu_sb); exact (hfu_rel x x).mpr (o1 (hfp.2.2.2.1 x hxsb_p fun z hz=>hminx z (hlb_trans z p u hz hpu_sb)))
    · intro x x' hsbx hsbx' hlex' his' y y' hy hy'
      by_cases hx'u : x' = u
      · subst hx'u; have hxp : x = p := is_inj hwoLim his' his; subst hxp
        have hy_eq : y = yp := by
         rcases (hfu_rel x y).mp hy with h1 | ⟨heq,_⟩
         · exact (hfp.2.2.1 x (hlb_refl x his.1) (hwoLim.1.2.1 x his.1)).unique
            ⟨by rcases h1 with ⟨q,hq,hmq⟩; rcases hfp.2.1 q hmq with ⟨_,_,_,_,hy0,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,rfl⟩; exact hy0,h1⟩
            ⟨hyp_sb,hyp_rel⟩
         · exact (his.2.2.1.2 heq).elim
        have hy'_eq : y' = yu := by
         rcases (hfu_rel x' y').mp hy' with ⟨q,hq,hmq⟩ | ⟨_,rfl⟩
         · rcases hfp.2.1 q hmq with ⟨x0,_,_,hx0le,_,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwoLim.1.2.2.1 x x' his.1 huLim his.2.2.1.1 hx0le)).elim
         · rfl
        rw [hy_eq,hy'_eq]; exact hyu_sp
      · have hx'le_p := hle_p x' hsbx'.1 hlex' hx'u; have hxne_u : x ≠ u := fun heq=>his'.2.2.1.2 (hwoLim.1.2.2.1 x x' his'.1 his'.2.1 his'.2.2.1.1 (heq ▸ hlex')); rcases (hfu_rel x y).mp hy with hy1 | ⟨heq,_⟩
        · rcases (hfu_rel x' y').mp hy' with hy'1 | ⟨heq,_⟩
          · exact hfp.2.2.2.2 x x' (hlb_trans x u p hsbx (hlb_symm p u hpu_sb))
             (hlb_trans x' u p hsbx' (hlb_symm p u hpu_sb)) hx'le_p his' y y' hy1 hy'1
          · exact (hx'u heq).elim
        · exact (hxne_u heq).elim
 have hbmP : SP E ![2,1,3] (fun ρ =>
  ∃ x y : M,E x (ρ 1)/\E y (ρ 1)/\IP E x y (ρ 0) ∧
   ∃ f : M,BMU E (ρ 1) (ρ 2) x f/\RH E f x y) :=
  SP.ex 0 (SP.ex 0 (SP.and
   (SP.ma (fs 0) (f2 1) (by decide))
   (SP.and (SP.ma 0 (f2 1) (by decide))
    (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
     (SP.ex 3 (SP.and (SP.ibmu (f3 1) (f3 2)
      (f2 0) 0 (by decide) (by decide) (by decide))
      (SP.rh 0 (f2 0) (fs 0) (by decide) (by decide))))))))
 rcases hbmP.cp hN ![S_lim,R_lim] with ⟨BMap,hBMap0⟩
 have hBMap : ∀ p : M,E p BMap ↔ ∃ x y : M,E x S_lim/\E y S_lim/\IP E x y p ∧
  ∃ f : M,BMU E S_lim R_lim x f/\RH E f x y :=
  fun p=>by simpa using hBMap0 p
 have hBMap_rel : ∀ x y,RH E BMap x y ↔
  E x S_lim/\E y S_lim/\∃ f,BMU E S_lim R_lim x f/\RH E f x y := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hBMap p).mp hm with ⟨x',y',hx',hy',hp',f,hf,hrel⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy',f,hf,hrel⟩
  · rintro ⟨hx,hy,f,hf,hrel⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hBMap p).mpr ⟨x,y,hx,hy,hp,f,hf,hrel⟩⟩
 have hBMap_fn : (∀ x,E x S_lim->∃! y,SameBlock E S_lim R_lim y x/\RH E BMap x y) := by
  intro x hx; rcases hbm_ex x hx with ⟨f,hf⟩; rcases hf.2.2.1 x (hlb_refl x hx) (hwoLim.1.2.1 x hx) with ⟨y,⟨hysb,hyrel⟩,_⟩; refine ⟨y,⟨hysb,(hBMap_rel x y).mpr ⟨hx,hysb.1,f,hf,hyrel⟩⟩,?_⟩; rintro y' ⟨_,hy'⟩; rcases (hBMap_rel x y').mp hy' with ⟨_,_,f',hf',hy'rel⟩; exact hbm_agree x x f' f (hlb_refl x hx) (hwoLim.1.2.1 x hx) hf' hf x y' y (hlb_refl x hx) (hwoLim.1.2.1 x hx) hy'rel hyrel
 have hBMap_gap : ∀ x_1 x_2 y_1 y_2,SameBlock E S_lim R_lim x_1 x_2->RS E R_lim x_1 x_2 →
  RH E BMap x_1 y_1->RH E BMap x_2 y_2 →
  ∃ z,ISP E S_lim R_lim 24 y_1 z/\RH E R_lim z y_2 := by
  intro x_1 x_2 y_1 y_2 hsb12 hlt h1 h2; have hx1Lim := hsb12.1; have hx2Lim := hsb12.2.1; rcases (hBMap_rel x_2 y_2).mp h2 with ⟨_,_,f_2,hf_2,hf2_2⟩; rcases (hBMap_rel x_1 y_1).mp h1 with ⟨_,_,f_1,hf_1,hf1_1⟩; rcases hf_2.2.2.1 x_1 hsb12 hlt.1 with ⟨y_1',⟨hy1'sb,hf2_1⟩,_⟩; have hy1eq : y_1 = y_1' := hbm_agree x_1 x_2 f_1 f_2 hsb12 hlt.1 hf_1 hf_2 x_1 y_1 y_1' (hlb_refl x_1 hx1Lim) (hwoLim.1.2.1 x_1 hx1Lim) hf1_1 hf2_1; subst hy1eq; rcases hLim_has_succPow 24 y_1 hy1'sb.1 with ⟨z,hz24⟩; refine ⟨z,hz24,?_⟩; by_contra hnot
  have hP : SP E ![0,1,3,0,0,3,0] (fun ρ =>
   SameBlock E (ρ 1) (ρ 2) (ρ 0) (ρ 3)/\RS E (ρ 2) (ρ 4) (ρ 0) ∧
   RH E (ρ 2) (ρ 0) (ρ 3)/\∃ y : M,RH E (ρ 5) (ρ 0) y/\¬ RH E (ρ 2) (ρ 6) y) :=
   SP.and (SP.sameBlock 1 2 0 3 (by decide) (by decide) (by decide))
    (SP.and (SP.rs 2 4 0 (by decide) (by decide))
     (SP.and (SP.rh 2 0 3 (by decide) (by decide))
      (SP.ex 0 (SP.and (SP.rh (fs 5) (fs 0) 0 (by decide) (by decide))
       (SP.not (SP.rh (fs 2) (fs 6) 0 (by decide) (by decide)))))))
  rcases nfu_min hN hwoLim hP ![S_lim,R_lim,x_2,x_1,f_2,z]
   (by simpa using ⟨x_2,hx2Lim,hlb_refl x_2 hx2Lim,hlt,hwoLim.1.2.1 x_2 hx2Lim,y_2,hf2_2,hnot⟩) with
   ⟨u,huLim,hm,hleast⟩
  rcases (by simpa using hm : SameBlock E S_lim R_lim u x_2/\RS E R_lim x_1 u ∧
   RH E R_lim u x_2/\∃ y,RH E f_2 u y/\¬ RH E R_lim z y) with
   ⟨husb,hlt1u,hleux2,yu,hfu,hnotu⟩
  rcases hlb_pred x_1 u (hlb_trans x_1 x_2 u hsb12 (hlb_symm u x_2 husb)) hlt1u with ⟨p,hpsb,his⟩; have hpsb2 := hlb_trans p x_1 x_2 hpsb hsb12; have hple2 := hwoLim.1.2.2.2 p u x_2 his.1 huLim hx2Lim his.2.2.1.1 hleux2; rcases hf_2.2.2.1 p hpsb2 hple2 with ⟨yp,⟨hypsb,hfp⟩,_⟩; have hsp24 := hf_2.2.2.2.2 p u hpsb2 husb hleux2 his yp yu hfp hfu
  by_cases hpx1 : p = x_1
  · subst hpx1; have hypeq : yp = y_1 := (hf_2.2.2.1 p hpsb2 hple2).unique ⟨hypsb,hfp⟩ ⟨hy1'sb,hf2_1⟩; rw [hypeq] at hsp24; have hzeq := sp_uq hwoLim.1 hz24 hsp24; exact hnotu (hzeq ▸ hwoLim.1.2.1 z (sp_mr hz24))
  · have hx1_lt_p : RS E R_lim x_1 p := by
     rcases hwoLim.2.1 x_1 p hx1Lim his.1 with h | h
     · exact ⟨h,fun heq=>hpx1 heq.symm⟩
     · exact (hlt1u.2 (hwoLim.1.2.2.1 x_1 u hx1Lim huLim hlt1u.1 (his.2.2.2 x_1 hx1Lim ⟨h,hpx1⟩))).elim
    have hzp : RH E R_lim z yp := by
     by_contra hnotp
     exact his.2.2.1.2 (hwoLim.1.2.2.1 p u his.1 huLim his.2.2.1.1
      (hleast p his.1 (by simpa using ⟨hpsb2,hx1_lt_p,hple2,yp,hfp,hnotp⟩)))
    exact hnotu (hwoLim.1.2.2.2 z yp yu (sp_mr hz24) (isSuccPow_mem_left hsp24) (sp_mr hsp24) hzp (sp_le hwoLim.1 hsp24))
 have hmk24 : ∀ r : Fin 24,∃ g : M,∀ p : M,E p g ↔
  ∃ x y z : M,E x S_lim/\IP E x y p/\RH E BMap x z/\ISP E S_lim R_lim r.val z y := by
  intro r
  have hP : SP E ![2,1,3,3] (fun ρ =>
   ∃ x y z : M,E x (ρ 1)/\IP E x y (ρ 0)/\RH E (ρ 3) x z ∧
    ISP E (ρ 1) (ρ 2) r.val z y) :=
   SP.ex 0 (SP.ex 0 (SP.ex 0 (SP.and
    (SP.ma (f2 0) (f3 1) (by decide))
    (SP.and (SP.ip (f2 0) (fs 0) (f3 0) (by decide) (by decide))
     (SP.and (SP.rh (f3 3) (f2 0) 0 (by decide) (by decide))
      (SP.isp (f3 1) (f3 2) 0 (fs 0) r.val
       (by decide) (by decide) (by decide)))))))
  rcases hP.cp hN ![S_lim,R_lim,BMap] with ⟨g,hg⟩; exact ⟨g,fun p=>by simpa using hg p⟩
 choose ψ hψ using hmk24
 have hψ_rel : ∀ (r : Fin 24) (x y : M),RH E (ψ r) x y ↔
  E x S_lim/\∃ z,RH E BMap x z/\ISP E S_lim R_lim r.val z y := by
  intro r x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hψ r p).mp hm with ⟨x',y',z,hx',hp',hbm,hsp⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',z,hbm,hsp⟩
  · rintro ⟨hx,z,hbm,hsp⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hψ r p).mpr ⟨x,y,z,hx,hp,hbm,hsp⟩⟩
 have hψ_tot : ∀ (r : Fin 24) (x : M),E x S_lim->∃! y,RH E (ψ r) x y := by
  intro r x hx; rcases hBMap_fn x hx with ⟨z,⟨hzsb,hbm⟩,huniq_z⟩; rcases hLim_has_succPow r.val z hzsb.1 with ⟨y,hsp⟩; refine ⟨y,(hψ_rel r x y).mpr ⟨hx,z,hbm,hsp⟩,fun y' hy'=>?_⟩; rcases (hψ_rel r x y').mp hy' with ⟨_,z',hbm',hsp'⟩
  have hz'sb : SameBlock E S_lim R_lim z' x := by
   rcases (hBMap_rel x z').mp hbm' with ⟨_,_,f,hf,hrel⟩; rcases hrel with ⟨p,hp,hm⟩; rcases hf.2.1 p hm with ⟨_,_,_,_,hsb,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hsb
  have hzeq : z' = z := huniq_z z' ⟨hz'sb,hbm'⟩; subst hzeq; exact sp_uq hwoLim.1 hsp' hsp
 have hψ_disj : ∀ (r_1 r_2 : Fin 24) (x_1 x_2 y : M),
  RH E (ψ r_1) x_1 y->RH E (ψ r_2) x_2 y->r_1 = r_2/\x_1 = x_2 := by
  intro r_1 r_2 x_1 x_2 y h1 h2; rcases (hψ_rel r_1 x_1 y).mp h1 with ⟨hx_1,z_1,hbm1,hsp1⟩; rcases (hψ_rel r_2 x_2 y).mp h2 with ⟨hx_2,z_2,hbm2,hsp2⟩
  have hz1_sb : SameBlock E S_lim R_lim z_1 x_1 := by
   rcases (hBMap_rel x_1 z_1).mp hbm1 with ⟨_,_,f,hf,hrel⟩; rcases hrel with ⟨p,hp,hm⟩; rcases hf.2.1 p hm with ⟨_,_,_,_,hsb,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hsb
  have hz2_sb : SameBlock E S_lim R_lim z_2 x_2 := by
   rcases (hBMap_rel x_2 z_2).mp hbm2 with ⟨_,_,f,hf,hrel⟩; rcases hrel with ⟨p,hp,hm⟩; rcases hf.2.1 p hm with ⟨_,_,_,_,hsb,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hsb
  have hsb12 : SameBlock E S_lim R_lim x_1 x_2 := hlb_trans x_1 y x_2 (hlb_trans x_1 z_1 y (hlb_symm z_1 x_1 hz1_sb) (hsuccPow_sb r_1.val z_1 y hsp1))
   (hlb_trans y z_2 x_2 (hlb_symm z_2 y (hsuccPow_sb r_2.val z_2 y hsp2)) hz2_sb)
  have hx_eq : x_1 = x_2 := by
   by_contra hne; rcases hwoLim.2.1 x_1 x_2 hx_1 hx_2 with h | h
   · rcases hBMap_gap x_1 x_2 z_1 z_2 hsb12 ⟨h,hne⟩ hbm1 hbm2 with ⟨w,hw24,hwle⟩; obtain ⟨d,hd,h24eq⟩ : ∃ d,0 < d/\24 = r_1.val + d := ⟨24 - r_1.val,by omega,by omega⟩; rw [h24eq] at hw24; rcases sp_add.mp hw24 with ⟨y',hy',hd_sp⟩; have hyeq := sp_uq hwoLim.1 hsp1 hy'; subst hyeq; have hy_lt_w := sp_st hwoLim.1 hd hd_sp; have hz2_le_y := sp_le hwoLim.1 hsp2; have hw_le_y := hwoLim.1.2.2.2 w z_2 y (sp_mr hd_sp) hz2_sb.1 (sp_mr hsp1) hwle hz2_le_y; exact hy_lt_w.2 (hwoLim.1.2.2.1 y w (sp_mr hsp1) (sp_mr hd_sp) hy_lt_w.1 hw_le_y)
   · rcases hBMap_gap x_2 x_1 z_2 z_1 (hlb_symm x_1 x_2 hsb12) ⟨h,fun heq=>hne heq.symm⟩ hbm2 hbm1 with ⟨w,hw24,hwle⟩; obtain ⟨d,hd,h24eq⟩ : ∃ d,0 < d/\24 = r_2.val + d := ⟨24 - r_2.val,by omega,by omega⟩; rw [h24eq] at hw24; rcases sp_add.mp hw24 with ⟨y',hy',hd_sp⟩; have hyeq := sp_uq hwoLim.1 hsp2 hy'; subst hyeq; have hy_lt_w := sp_st hwoLim.1 hd hd_sp; have hz1_le_y := sp_le hwoLim.1 hsp1; have hw_le_y := hwoLim.1.2.2.2 w z_1 y (sp_mr hd_sp) hz1_sb.1 (sp_mr hsp2) hwle hz1_le_y; exact hy_lt_w.2 (hwoLim.1.2.2.1 y w (sp_mr hsp2) (sp_mr hd_sp) hy_lt_w.1 hw_le_y)
  subst hx_eq; have hz_eq : z_1 = z_2 := (hBMap_fn x_1 hx_1).unique ⟨hz1_sb,hbm1⟩ ⟨hz2_sb,hbm2⟩; subst hz_eq; exact ⟨Fin.ext (isSuccPow_eq_index hwoLim.1 hsp1 hsp2),rfl⟩
 rcases nfu_sg hN b with ⟨sb,hsb⟩; rcases nfu_un hN T_tail sb with ⟨T_top,hT_top_u⟩
 have hT_top : ∀ x,E x T_top↔E x T_tail\/x = b := fun x=>by rw [hT_top_u,hsb]
 rcases hRlimP.cp hN ![T_top,rWs] with ⟨R_top,hRtop_p0⟩
 have hRtop_p : ∀ p : M,E p R_top ↔ ∃ x y : M,E x T_top/\E y T_top/\IP E x y p/\RH E rWs x y :=
  fun p=>by simpa using hRtop_p0 p
 have hRtop : ∀ x y,RH E R_top x y↔E x T_top/\E y T_top/\RH E rWs x y := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRtop_p p).mp hm with ⟨x',y',hx',hy',hp',hle⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy',hle⟩
  · rintro ⟨hx,hy,hle⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hRtop_p p).mpr ⟨x,y,hx,hy,hp,hle⟩⟩
 have hTtop_Wstar : IS E T_top Ws := fun x hx=>by
  rcases (hT_top x).mp hx with hT | rfl
  · exact (hWstar x).mpr (o1 ((hT_tail x).mp hT).1)
  · exact (hWstar x).mpr (o2 rfl)
 have hwoTop : IWO E T_top R_top := by
  refine ⟨⟨fun p hp=>by
   rcases (hRtop_p p).mp hp with ⟨x,y,hx,hy,hp',_⟩; exact ⟨x,y,hx,hy,hp'⟩,
   fun x hx=>(hRtop x x).mpr ⟨hx,hx,hwoWstar.1.2.1 x (hTtop_Wstar x hx)⟩,
   fun x y hx hy h1 h2=>hwoWstar.1.2.2.1 x y (hTtop_Wstar x hx) (hTtop_Wstar y hy) ((hRtop x y).mp h1).2.2 ((hRtop y x).mp h2).2.2,
   fun x y z hx hy hz h1 h2=>(hRtop x z).mpr ⟨hx,hz, hwoWstar.1.2.2.2 x y z (hTtop_Wstar x hx) (hTtop_Wstar y hy) (hTtop_Wstar z hz) ((hRtop x y).mp h1).2.2 ((hRtop y z).mp h2).2.2⟩⟩,
   fun x y hx hy=>by
    rcases hwoWstar.2.1 x y (hTtop_Wstar x hx) (hTtop_Wstar y hy) with h | h
    · exact o1 ((hRtop x y).mpr ⟨hx,hy,h⟩)
    · exact o2 ((hRtop y x).mpr ⟨hy,hx,h⟩),
   fun A hA hne=>by
    rcases hwoWstar.2.2 A (fun x hx=>hTtop_Wstar x (hA x hx)) hne with ⟨m,hmA,hleast⟩
    exact ⟨m,hmA,fun x hxA=>(hRtop m x).mpr ⟨hA m hmA,hA x hxA,hleast x hxA⟩⟩⟩
 rcases nfu_woc hN hwoTop hwoLim with ⟨π,hdom,hfunc,hinj,hord,hdown1,hdown2,hcov⟩
 have hcovTop : ∀ x,E x T_top->∃ y,E y S_lim/\RH E π x y := by
  rcases hcov with h1 | h2
  · exact h1
  · exfalso
    have hIP : SP E ![0,1,1,3] (fun ρ =>
     E (ρ 0) (ρ 1)/\∃ y : M,E y (ρ 2)/\RH E (ρ 3) (ρ 0) y) :=
     SP.and (SP.ma 0 1 (by decide))
      (SP.ex 0 (SP.and (SP.ma 0 (fs 2) (by decide))
       (SP.rh (fs 3) (fs 0) 0 (by decide) (by decide))))
    rcases hIP.cp hN ![T_top,S_lim,π] with ⟨I,hI⟩
    have hI' : ∀ x,E x I↔E x T_top/\∃ y,E y S_lim/\RH E π x y := fun x=>by simpa using hI x
    have hb_in_I : E b I := by
     by_contra hb_no
     have hP : SP E ![0,1] (fun ρ=>¬ E (ρ 0) (ρ 1)) :=
      SP.not (SP.ma 0 1 (by decide))
     rcases nfu_min hN hwoTop hP ![I] (by simpa using ⟨b,(hT_top b).mpr (o2 rfl),hb_no⟩) with
      ⟨x_0,hx0Top,hx0_noI,hx0_least⟩
     have hx0_noI' : ¬ E x_0 I := by simpa using hx0_noI
     rcases hwoLim.2.2 S_lim (fun _ h=>h) hne_lim with ⟨y0,hy0Lim,hy0_least⟩; rcases h2 y0 hy0Lim with ⟨x_min,hx_minTop,hpi_min⟩
     have hx_min_least : ∀ x,E x T_top->RH E R_top x_min x := fun x hxTop=>by
      rcases hwoTop.2.1 x_min x hx_minTop hxTop with h | h
      · exact h
      · rcases hdown1 x x_min y0 hxTop h hpi_min with ⟨y,hyLim,hpi_y⟩; exact (hord x_min x y0 y hpi_min hpi_y).mpr (hy0_least y hyLim)
     have hx0_ne_min : x_0 ≠ x_min := fun heq=>hx0_noI' (heq ▸ (hI' x_min).mpr ⟨hx_minTop,y0,hy0Lim,hpi_min⟩)
     have hpred_x0 : ∃ p,IM E T_top R_top p x_0 := by
      rcases (hT_top x_0).mp hx0Top with hx0T | rfl
      · rcases (hT_tail x_0).mp hx0T with ⟨hx0S,m,hmS,hmax,hx0m⟩; rcases (hT_top x_min).mp hx_minTop with hx_minT | hmin_b
        · rcases (hT_tail x_min).mp hx_minT with ⟨hx_minS,m',hm'S,hmax',hx_min_m'⟩; have hm_eq : m' = m := hwoS.1.2.2.1 m' m hm'S hmS (hmax m' hm'S) (hmax' m hmS); subst hm_eq
          have hltS : RS E rS x_min x_0 := by
           have hleW := ((hRtop x_min x_0).mp (hx_min_least x_0 hx0Top)).2.2; rcases (hRW_rel x_min x_0).mp hleW with ⟨_,_,hleS⟩ | ⟨_,hxb⟩
           · exact ⟨hleS,fun h=>hx0_ne_min h.symm⟩
           · exact (hb_not_S (hxb ▸ hx0S)).elim
          rcases hsb_pred x_min x_0 (hsb_trans x_min m' x_0 hx_min_m' (hsb_symm x_0 m' hx0m)) hltS with ⟨p,hpsb,hisS⟩; have hpT : E p T_tail := (hT_tail p).mpr ⟨hisS.1,m',hm'S,hmax',hsb_trans p x_min m' hpsb hx_min_m'⟩; have hpTop : E p T_top := (hT_top p).mpr (o1 hpT); refine ⟨p,hpTop,hx0Top,⟨(hRtop p x_0).mpr ⟨hpTop,hx0Top,(hRW_rel p x_0).mpr (o1 ⟨hisS.1,hx0S,hisS.2.2.1.1⟩)⟩,hisS.2.2.1.2⟩,fun w hwTop hwst=>?_⟩; rcases (hT_top w).mp hwTop with hwT | rfl
          · have hwS := ((hT_tail w).mp hwT).1
            have hp_lt_w : RS E rS p w := by
             rcases (hRW_rel p w).mp ((hRtop p w).mp hwst.1).2.2 with ⟨_,_,hle⟩ | ⟨_,hwb⟩
             · exact ⟨hle,hwst.2⟩
             · exact (hb_not_S (hwb ▸ hwS)).elim
            exact (hRtop x_0 w).mpr ⟨hx0Top,hwTop,(hRW_rel x_0 w).mpr (o1 ⟨hx0S,hwS,hisS.2.2.2 w hwS hp_lt_w⟩)⟩
          · exact (hRtop x_0 w).mpr ⟨hx0Top,hwTop,(hRW_rel x_0 w).mpr (o2 ⟨hTtop_Wstar x_0 hx0Top,rfl⟩)⟩
        · subst hmin_b; have hleW := ((hRtop x_min x_0).mp (hx_min_least x_0 hx0Top)).2.2; rcases (hRW_rel x_min x_0).mp hleW with ⟨hS,_,_⟩ | ⟨_,hxb⟩
          · exact (hb_not_S hS).elim
          · exact (hx0_ne_min hxb).elim
      ·
       have hx_minT : E x_min T_tail := Or.resolve_right ((hT_top x_min).mp hx_minTop) (fun h=>hx0_ne_min h.symm); rcases (hT_tail x_min).mp hx_minT with ⟨_,m,hmS,hmax,_⟩; have hmTop : E m T_top := (hT_top m).mpr (o1 ((hT_tail m).mpr ⟨hmS,m,hmS,hmax,hsb_refl m hmS⟩)); refine ⟨m,hmTop,hx0Top,⟨(hRtop m x_0).mpr ⟨hmTop,hx0Top,(hRW_rel m x_0).mpr (o2 ⟨hTtop_Wstar m hmTop,rfl⟩)⟩,fun h=>hb_not_S (h ▸ hmS)⟩,fun w hwTop hwst=>?_⟩; rcases (hT_top w).mp hwTop with hwT | rfl
       · have hwS := ((hT_tail w).mp hwT).1
         have hmw : RH E rS m w := by
          rcases (hRW_rel m w).mp ((hRtop m w).mp hwst.1).2.2 with ⟨_,_,hle⟩ | ⟨_,hwb⟩
          · exact hle
          · exact (hb_not_S (hwb ▸ hwS)).elim
         exact (hwst.2 (hwoS.1.2.2.1 m w hmS hwS hmw (hmax w hwS))).elim
       · exact hwoTop.1.2.1 w hx0Top
     rcases hpred_x0 with ⟨p,his_p⟩
     have hpI : E p I := by
      by_contra hpno; exact his_p.2.2.1.2 (hwoTop.1.2.2.1 p x_0 his_p.1 hx0Top his_p.2.2.1.1 (hx0_least p his_p.1 (by simpa using hpno)))
     rcases ((hI' p).mp hpI).2 with ⟨yp,hypLim,hpi_p⟩; rcases hLim_has_succ yp hypLim with ⟨yp',his_yp⟩; rcases h2 yp' his_yp.2.1 with ⟨x',hx'Top,hpi_x'⟩; have hp_lt_x' : RS E R_top p x' := ⟨(hord p x' yp yp' hpi_p hpi_x').mpr his_yp.2.2.1.1,fun heq=>his_yp.2.2.1.2 (hfunc p yp yp' hpi_p (heq ▸ hpi_x'))⟩; have hx0_le_x' := his_p.2.2.2 x' hx'Top hp_lt_x'; rcases hdown1 x_0 x' yp' hx0Top hx0_le_x' hpi_x' with ⟨y0',hy_0'Lim,hpi_x0⟩; exact hx0_noI' ((hI' x_0).mpr ⟨hx0Top,y0',hy_0'Lim,hpi_x0⟩)
    rcases ((hI' b).mp hb_in_I).2 with ⟨yb,hybLim,hpi_b⟩; rcases hLim_has_succ yb hybLim with ⟨yb',his_yb⟩; rcases h2 yb' his_yb.2.1 with ⟨x',hx'Top,hpi_x'⟩; have hb_lt_x' : RS E R_top b x' := ⟨(hord b x' yb yb' hpi_b hpi_x').mpr his_yb.2.2.1.1,fun heq=>his_yb.2.2.1.2 (hfunc b yb yb' hpi_b (heq ▸ hpi_x'))⟩; have hx'_le_b : RH E R_top x' b := (hRtop x' b).mpr ⟨hx'Top,(hT_top b).mpr (o2 rfl),(hRW_rel x' b).mpr (o2 ⟨hTtop_Wstar x' hx'Top,rfl⟩)⟩; exact hb_lt_x'.2 (hwoTop.1.2.2.1 b x' ((hT_top b).mpr (o2 rfl)) hx'Top hb_lt_x'.1 hx'_le_b)
 have hmk11 : ∀ r : Fin 11,∃ g : M,∀ p : M,E p g ↔ ∃ x y : M,IP E x y p ∧
  ((E x S_lim/\RH E (ψ ⟨2 * r.val,by omega⟩) x y) ∨
   (E x T_top/\∃ u : M,E u S_lim/\RH E π x u/\RH E (ψ ⟨2 * r.val + 1,by omega⟩) u y)) := by
  intro r
  have hP : SP E ![2,1,1,3,3,3] (fun ρ =>
   ∃ x y : M,IP E x y (ρ 0) ∧
    ((E x (ρ 1)/\RH E (ρ 4) x y) ∨ (E x (ρ 2)/\∃ u : M,E u (ρ 1)/\RH E (ρ 3) x u/\RH E (ρ 5) u y))) :=
   SP.ex 0 (SP.ex 0 (SP.and
    (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
    (SP.or
     (SP.and (SP.ma (fs 0) (f2 1) (by decide))
      (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide)))
     (SP.and (SP.ma (fs 0) (f2 2) (by decide))
      (SP.ex 0 (SP.and (SP.ma 0 (f3 1) (by decide))
       (SP.and (SP.rh (f3 3) (f2 0) 0 (by decide) (by decide))
        (SP.rh (f3 5) 0 (fs 0) (by decide) (by decide)))))))))
  rcases hP.cp hN ![S_lim,T_top,π,ψ ⟨2 * r.val,by omega⟩,ψ ⟨2 * r.val + 1,by omega⟩] with ⟨g,hg⟩; exact ⟨g,fun p=>by simpa using hg p⟩
 choose φ hφ using hmk11
 have hφ_rel : ∀ (r : Fin 11) (x y : M),RH E (φ r) x y ↔
  (E x S_lim/\RH E (ψ ⟨2 * r.val,by omega⟩) x y) ∨
  (E x T_top/\∃ u,E u S_lim/\RH E π x u/\RH E (ψ ⟨2 * r.val + 1,by omega⟩) u y) := by
  intro r x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hφ r p).mp hm with ⟨x',y',hp',hb⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hb
  · intro hb; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hφ r p).mpr ⟨x,y,hp,hb⟩⟩
 have hdisj_Lim_Top : ∀ x,E x S_lim->E x T_top->False := by
  intro x hxL hxT; rcases (hT_top x).mp hxT with hT | rfl
  · exact ((hS_lim x).mp hxL).2 hT
  · exact hb_not_S ((hS_lim x).mp hxL).1
 rcases hne_lim with ⟨u_lim,hu_lim⟩; rcases hψ_tot ⟨22,by omega⟩ u_lim hu_lim with ⟨z0,hz0,_⟩; refine ⟨φ,z0,?_,?_,?_,?_⟩
 · intro r p hp; rcases (hφ r p).mp hp with ⟨x,y,hpxy,⟨hxL,_⟩ | ⟨hxT,_⟩⟩
   · exact ⟨x,y,(hWstar x).mpr (o1 ((hS_lim x).mp hxL).1),hpxy⟩
   · exact ⟨x,y,hTtop_Wstar x hxT,hpxy⟩
 · intro r x hxW
   by_cases hxL : E x S_lim
   · rcases hψ_tot ⟨2 * r.val,by omega⟩ x hxL with ⟨y,hy,huniq⟩; refine ⟨y,(hφ_rel r x y).mpr (o1 ⟨hxL,hy⟩),fun y' hy'=>?_⟩; rcases (hφ_rel r x y').mp hy' with ⟨_,hy'1⟩ | ⟨hxT,_⟩
     · exact huniq y' hy'1
     · exact (hdisj_Lim_Top x hxL hxT).elim
   · have hxT : E x T_top := by
      rcases (hWstar x).mp hxW with hxS | rfl
      · by_cases hT : E x T_tail
        · exact (hT_top x).mpr (o1 hT)
        · exact (hxL ((hS_lim x).mpr ⟨hxS,hT⟩)).elim
      · exact (hT_top x).mpr (o2 rfl)
     rcases hcovTop x hxT with ⟨u,huLim,hpi⟩; rcases hψ_tot ⟨2 * r.val + 1,by omega⟩ u huLim with ⟨y,hy,huniq⟩; refine ⟨y,(hφ_rel r x y).mpr (o2 ⟨hxT,u,huLim,hpi,hy⟩),fun y' hy'=>?_⟩; rcases (hφ_rel r x y').mp hy' with ⟨hxL',_⟩ | ⟨_,u',_,hpi',hy'1⟩
     · exact (hxL hxL').elim
     · have hueq : u' = u := hfunc x u' u hpi' hpi; subst hueq; exact huniq y' hy'1
 · intro r_1 r_2 x_1 x_2 y h1 h2
   rcases (hφ_rel r_1 x_1 y).mp h1 with ⟨_,h1'⟩ | ⟨_,u_1,_,hpi1,h1'⟩ <;>
   rcases (hφ_rel r_2 x_2 y).mp h2 with ⟨_,h2'⟩ | ⟨_,u_2,_,hpi2,h2'⟩
   · rcases hψ_disj _ _ x_1 x_2 y h1' h2' with ⟨hr,rfl⟩; exact ⟨Fin.ext (by have := congrArg Fin.val hr; dsimp at this; omega),rfl⟩
   · rcases hψ_disj _ _ x_1 u_2 y h1' h2' with ⟨hr,_⟩; have := congrArg Fin.val hr; dsimp at this; omega
   · rcases hψ_disj _ _ u_1 x_2 y h1' h2' with ⟨hr,_⟩; have := congrArg Fin.val hr; dsimp at this; omega
   · rcases hψ_disj _ _ u_1 u_2 y h1' h2' with ⟨hr,rfl⟩; exact ⟨Fin.ext (by have := congrArg Fin.val hr; dsimp at this; omega),hinj x_1 x_2 u_1 hpi1 hpi2⟩
 · intro r x hx; rcases (hφ_rel r x z0).mp hx with ⟨_,h1⟩ | ⟨_,u,_,_,h1⟩
   · rcases hψ_disj _ ⟨22,by omega⟩ x u_lim z0 h1 hz0 with ⟨hr,_⟩; have := congrArg Fin.val hr; dsimp at this; omega
   · rcases hψ_disj _ ⟨22,by omega⟩ u u_lim z0 h1 hz0 with ⟨hr,_⟩; have := congrArg Fin.val hr; dsimp at this; omega
private lemma SP.fal {n k : ℕ} {τ : Fin n->ℤ} {P : Fin k->(Fin n->M)->Prop}
 (hP : ∀ i : Fin k,SP E τ (P i)) :
 SP E τ (fun ρ=>∀ i : Fin k,P i ρ) := by
 refine SP.congr (fun ρ=>?_)
  (SP.not (SP.fex (fun i=>SP.not (hP i))))
 simp only [not_exists,Classical.not_not]
private lemma isCompleteLatticeHom_dual
 (hwe : ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y)
 {L rL R_L_op K rK R_K_op F : M}
 (hRL_op : ∀ x y : M,RH E R_L_op x y↔E x L/\E y L/\RH E rL y x)
 (hRK_op : ∀ x y : M,RH E R_K_op x y↔E x K/\E y K/\RH E rK y x)
 (hhom : IsCompleteLatticeHom E L rL K R_K_op F) :
 IsCompleteLatticeHom E L R_L_op K rK F := by
 refine ⟨hhom.1,?_,?_⟩
 · intro A u hAL hlub fu hFu; have hglb : IsGlb E L rL A u := ⟨hlub.1,fun x hx=>((hRL_op x u).mp (hlub.2.1 x hx)).2.2, fun v hv hvb=>((hRL_op u v).mp (hlub.2.2 v hv fun x hx=>(hRL_op x v).mpr ⟨hAL x hx,hv,hvb x hx⟩)).2.2⟩; rcases hhom.2.2 A u hAL hglb fu hFu with ⟨h1,h2⟩; refine ⟨fun x hx fx hFx=>((hRK_op fu fx).mp (h1 x hx fx hFx)).2.2,fun v hv hvb=>?_⟩
   exact ((hRK_op v fu).mp (h2 v hv fun x hx fx hFx =>
    (hRK_op v fx).mpr ⟨hv,(rh_cod hwe hhom.1 hFx).2,hvb x hx fx hFx⟩)).2.2
 · intro A u hAL hglb fu hFu; have hlub : IsLub E L rL A u := ⟨hglb.1,fun x hx=>((hRL_op u x).mp (hglb.2.1 x hx)).2.2, fun v hv hvb=>((hRL_op v u).mp (hglb.2.2 v hv fun x hx=>(hRL_op v x).mpr ⟨hv,hAL x hx,hvb x hx⟩)).2.2⟩; rcases hhom.2.1 A u hAL hlub fu hFu with ⟨h1,h2⟩; refine ⟨fun x hx fx hFx=>((hRK_op fx fu).mp (h1 x hx fx hFx)).2.2,fun v hv hvb=>?_⟩
   exact ((hRK_op fu v).mp (h2 v hv fun x hx fx hFx =>
    (hRK_op fx v).mpr ⟨(rh_cod hwe hhom.1 hFx).2,hv,hvb x hx fx hFx⟩)).2.2
def M12U {M : Type u} (E : M->M->Prop) (S rS a u f : M) (d : Fin 12->M) : Prop := E u S ∧
 (∀ p : M,E p f->∃ x y : M,E x S/\RH E rS x u/\(∃ r : Fin 12,y = d r)/\IP E x y p) ∧
 (∀ x : M,E x S->RH E rS x u->∃! y : M,(∃ r : Fin 12,y = d r)/\RH E f x y) ∧
 RH E f a (d 0) ∧
 (∀ x x' : M,E x S->E x' S->RH E rS x' u->IM E S rS x x' →
  ∀ r : Fin 12,RH E f x (d r)->RH E f x' (d ⟨(r.val + 1) % 12,Nat.mod_lt _ (by decide)⟩))
lemma SP.im12 {n : ℕ} {τ : Fin n->ℤ}
 (s r a u f : Fin n) (d : Fin 12->Fin n)
 (ha : τ u = τ a) (hd : ∀ k : Fin 12,τ u = τ (d k))
 (hs : τ u + 1 = τ s) (hr : τ u + 3 = τ r) (hf : τ u + 3 = τ f) :
 SP E τ (fun ρ=>M12U E (ρ s) (ρ r) (ρ a) (ρ u) (ρ f) (fun k=>ρ (d k))) := by
 unfold M12U
 exact SP.and (SP.ma u s hs)
  (SP.and (SP.all (τ u + 2)
   (SP.imp (SP.ma 0 f.succ (by simp only [cz,cs]; omega))
    (SP.ex (τ u) (SP.ex (τ u)
     (SP.and (SP.ma (fs 0) s.succ.succ.succ (by simp only [cz,cs]; omega))
      (SP.and (SP.rh r.succ.succ.succ (fs 0) u.succ.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
       (SP.and (SP.fex fun k=>SP.eq 0 (d k).succ.succ.succ (by simp only [cz,cs]; exact hd k))
        (SP.ip (fs 0) 0 (f2 0) (by simp only [cz,cs]) (by simp only [cz,cs])))))))))
   (SP.and (SP.all (τ u)
    (SP.imp (SP.ma 0 s.succ (by simp only [cz,cs]; omega))
     (SP.imp (SP.rh r.succ 0 u.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
      (SP.ex (τ u) (SP.and
       (SP.and (SP.fex fun k=>SP.eq 0 (d k).succ.succ (by simp only [cz,cs]; exact hd k))
        (SP.rh f.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))
       (SP.all (τ u) (SP.imp
        (SP.and (SP.fex fun k=>SP.eq 0 (d k).succ.succ.succ (by simp only [cz,cs]; exact hd k))
         (SP.rh f.succ.succ.succ (f2 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega)))
        (SP.eq 0 (fs 0) (by simp only [cz,cs])))))))))
    (SP.and
     (SP.rh f a (d 0) (by have := hd 0; omega) (by omega))
     (SP.all (τ u) (SP.all (τ u)
      (SP.imp (SP.ma (fs 0) s.succ.succ (by simp only [cz,cs]; omega))
       (SP.imp (SP.ma 0 s.succ.succ (by simp only [cz,cs]; omega))
        (SP.imp (SP.rh r.succ.succ 0 u.succ.succ (by simp only [cz,cs]) (by simp only [cz,cs]; omega))
         (SP.imp (SP.iim s.succ.succ r.succ.succ (fs 0) 0 (by simp only [cz,cs]) (by simp only [cz,cs]; omega) (by simp only [cz,cs]; omega))
          (SP.fal fun k =>
           SP.imp (SP.rh f.succ.succ (fs 0) (d k).succ.succ (by simp only [cz,cs]; exact hd k) (by simp only [cz,cs]; omega))
            (SP.rh f.succ.succ 0 (d ⟨(k.val + 1) % 12,Nat.mod_lt _ (by decide)⟩).succ.succ
             (by simp only [cz,cs]; exact hd _)
             (by simp only [cz,cs]; omega))))))))))))
lemma nfu_11i (hN : IsNFUModel M E)
 {L rL a b c S rS Ws max_S : M}
 (hcl : ICL E L rL) (haL : E a L) (hbL : E b L) (hcL : E c L)
 (hfree : ∀ K rK x y z : M,ICL E K rK->E x K->E y K->E z K → ∃! F : M,IsCompleteLatticeHom E L rL K rK F ∧ RH E F a x/\RH E F b y/\RH E F c z)
 (haS : E a S) (hb_not_S : ¬ E b S)
 (hwoS : IWO E S rS) (hleast_a : ILe E S rS a)
 (hmaxS : E max_S S/\∀ x : M,E x S->RH E rS x max_S)
 (hno_lim : ∀ u : M,E u S->u ≠ a->∃ p : M,IM E S rS p u)
 (hhas_succ : ∀ u : M,E u S->u ≠ max_S->∃ v : M,IM E S rS u v)
 (hWstar : ∀ u : M,E u Ws↔E u S\/u = b)
 (hinfS : ¬ Finite {x : M // E x S}) :
 ∃ (φ : Fin 11->M) (z0 : M),HNC E 11 Ws φ z0 := by
 classical
 haveI : Infinite M := nfu_infinite hN
 let ι : ℕ ↪ M := Infinite.natEmbedding M; let d : Fin 12->M := fun r=>ι r.val; have hd_inj : Function.Injective d := fun i j hij=>Fin.ext (ι.injective hij)
 have hmod_agree : ∀ u_1 u_2 f_1 f_2,RH E rS u_1 u_2 →
  M12U E S rS a u_1 f_1 d->M12U E S rS a u_2 f_2 d →
  ∀ x y_1 y_2,E x S->RH E rS x u_1 →
   RH E f_1 x y_1->RH E f_2 x y_2->y_1 = y_2 := by
  intro u_1 u_2 f_1 f_2 h12 hf1 hf2; by_contra hbad; push Not at hbad
  have hP : SP E ![0,3,0,3,3] (fun ρ =>
   RH E (ρ 1) (ρ 0) (ρ 2)/\∃ y_1 y_2 : M,
    RH E (ρ 3) (ρ 0) y_1/\RH E (ρ 4) (ρ 0) y_2/\y_1 ≠ y_2) :=
   SP.and (SP.rh 1 0 2 (by decide) (by decide))
    (SP.ex 0 (SP.ex 0 (SP.and
     (SP.rh (f2 3) (f2 0) (fs 0) (by decide) (by decide))
     (SP.and (SP.rh (f2 4) (f2 0) 0 (by decide) (by decide))
      (SP.not (SP.eq (fs 0) 0 (by decide)))))))
  have hne : ∃ x,E x S/\RH E rS x u_1 ∧
   ∃ y_1 y_2,RH E f_1 x y_1/\RH E f_2 x y_2/\y_1 ≠ y_2 := by
   rcases hbad with ⟨x,y_1,y_2,hx,hle,h1,h2,hne⟩; exact ⟨x,hx,hle,y_1,y_2,h1,h2,hne⟩
  rcases nfu_min hN hwoS hP ![rS,u_1,f_1,f_2] (by simpa using hne) with ⟨x,hxS,hm,hleast⟩
  rcases (by simpa using hm : RH E rS x u_1/\∃ y_1 y_2,RH E f_1 x y_1/\RH E f_2 x y_2/\y_1 ≠ y_2) with
   ⟨hle1,y_1,y_2,h1,h2,hne_y⟩
  have hle2 := hwoS.1.2.2.2 x u_1 u_2 hxS hf1.1 hf2.1 hle1 h12
  have hmem_d : ∀ f u y,M12U E S rS a u f d->RH E f x y->∃ r : Fin 12,y = d r := by
   intro f u y hf ⟨p,hp,hm⟩; rcases hf.2.1 p hm with ⟨_,_,_,_,hr,hp'⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hr
  by_cases hxa : x = a
  · subst hxa; have hy1 := (hf1.2.2.1 x hxS hle1).unique ⟨hmem_d f_1 u_1 y_1 hf1 h1,h1⟩ ⟨⟨0,rfl⟩,hf1.2.2.2.1⟩; have hy2 := (hf2.2.2.1 x hxS hle2).unique ⟨hmem_d f_2 u_2 y_2 hf2 h2,h2⟩ ⟨⟨0,rfl⟩,hf2.2.2.2.1⟩; exact hne_y (hy1.trans hy2.symm)
  · rcases hno_lim x hxS hxa with ⟨p,his⟩; have hple1 := hwoS.1.2.2.2 p x u_1 his.1 hxS hf1.1 his.2.2.1.1 hle1; have hple2 := hwoS.1.2.2.2 p u_1 u_2 his.1 hf1.1 hf2.1 hple1 h12; rcases hf1.2.2.1 p his.1 hple1 with ⟨yp1,⟨⟨r,rfl⟩,hyp1⟩,_⟩; rcases hf2.2.2.1 p his.1 hple2 with ⟨yp2,⟨_,hyp2⟩,_⟩
    have hpeq : d r = yp2 := by
     by_contra hpne
     exact his.2.2.1.2 (hwoS.1.2.2.1 p x his.1 hxS his.2.2.1.1
      (hleast p his.1 (by dsimp; exact ⟨hple1,d r,yp2,hyp1,hyp2,hpne⟩)))
    subst hpeq; have hnext1 := hf1.2.2.2.2 p x his.1 hxS hle1 his r hyp1; have hnext2 := hf2.2.2.2.2 p x his.1 hxS hle2 his r hyp2; have hy1 := (hf1.2.2.1 x hxS hle1).unique ⟨hmem_d f_1 u_1 y_1 hf1 h1,h1⟩ ⟨⟨_,rfl⟩,hnext1⟩; have hy2 := (hf2.2.2.1 x hxS hle2).unique ⟨hmem_d f_2 u_2 y_2 hf2 h2,h2⟩ ⟨⟨_,rfl⟩,hnext2⟩; exact hne_y (hy1.trans hy2.symm)
 have hmod_ex : ∀ u,E u S->∃ f,M12U E S rS a u f d := by
  by_contra hbad; push Not at hbad; let τM : Fin 16->ℤ := Fin.cons 0 (Fin.cons 1 (Fin.cons 3 (Fin.cons 0 (fun _ : Fin 12=>(0 : ℤ)))))
  have hP : SP E τM (fun ρ =>
   ¬ ∃ f : M,M12U E (ρ (fs 0)) (ρ (f2 0))
    (ρ (f3 0)) (ρ 0) f (fun k=>ρ k.succ.succ.succ.succ)) :=
   SP.not (SP.ex 3 (SP.im12 (f2 0) (f3 0) (f4 0) (fs 0) 0 (fun k=>k.succ.succ.succ.succ.succ) rfl (fun _=>rfl) rfl rfl rfl))
  rcases nfu_min hN hwoS hP (Fin.cons S (Fin.cons rS (Fin.cons a d)))
   (by simpa only [cz,cs,not_exists] using hbad) with ⟨u,huS,hu_no,hu_least⟩
  have hu_no' : ∀ f,¬ M12U E S rS a u f d := by
   simpa only [cz,cs,not_exists] using hu_no
  by_cases hua : u = a
  · subst hua; rcases nfu_pr hN u (d 0) with ⟨p0,hp0⟩; rcases nfu_sg hN p0 with ⟨f0,hf0⟩
    have hf0_rel : ∀ x y,RH E f0 x y↔x = u/\y = d 0 := by
     intro x y; constructor
     · rintro ⟨p,hp,hm⟩; exact ip_inj hN.1 hp ((hf0 p).mp hm ▸ hp0)
     · rintro ⟨rfl,rfl⟩; exact ⟨p0,hp0,(hf0 p0).mpr rfl⟩
    refine hu_no' f0 ⟨huS, fun p hp=>⟨u,d 0,huS,hwoS.1.2.1 u huS,⟨0,rfl⟩,(hf0 p).mp hp ▸ hp0⟩, fun x hxS hle=>?_,(hf0_rel u (d 0)).mpr ⟨rfl,rfl⟩,fun x x' hxS hx'S hle' his _ _=>?_⟩
    · have hxe := hwoS.1.2.2.1 x u hxS huS hle (hleast_a.2 x hxS); subst hxe; exact ⟨d 0,⟨⟨0,rfl⟩,(hf0_rel x (d 0)).mpr ⟨rfl,rfl⟩⟩,fun y ⟨_,hy⟩=>((hf0_rel x y).mp hy).2⟩
    · have hx'e := hwoS.1.2.2.1 x' u hx'S huS hle' (hleast_a.2 x' hx'S); subst hx'e; exact (his.2.2.1.2 (hwoS.1.2.2.1 x x' hxS huS his.2.2.1.1 (hleast_a.2 x hxS))).elim
  · rcases hno_lim u huS hua with ⟨p,his⟩
    have hexp : ∃ fp,M12U E S rS a p fp d := by
     by_contra hno
     exact his.2.2.1.2 (hwoS.1.2.2.1 p u his.1 huS his.2.2.1.1
      (hu_least p his.1 (by simpa only [cz,cs] using hno)))
    rcases hexp with ⟨fp,hfp⟩; rcases hfp.2.2.1 p his.1 (hwoS.1.2.1 p his.1) with ⟨yp,⟨⟨r0,rfl⟩,hyp⟩,_⟩; let r1 : Fin 12 := ⟨(r0.val + 1) % 12,Nat.mod_lt _ (by decide)⟩; rcases nfu_pr hN u (d r1) with ⟨pu,hpu⟩; rcases nfu_sg hN pu with ⟨spu,hspu⟩; rcases nfu_un hN fp spu with ⟨fu,hfu⟩
    have hfu_rel : ∀ x y,RH E fu x y↔RH E fp x y\/(x = u/\y = d r1) := by
     intro x y; constructor
     · rintro ⟨q,hq,hm⟩; rcases (hfu q).mp hm with h1 | h2
       · exact o1 ⟨q,hq,h1⟩
       · exact o2 (ip_inj hN.1 hq ((hspu q).mp h2 ▸ hpu))
     · rintro (⟨q,hq,h1⟩ | ⟨rfl,rfl⟩)
       · exact ⟨q,hq,(hfu q).mpr (o1 h1)⟩
       · exact ⟨pu,hpu,(hfu pu).mpr (o2 ((hspu pu).mpr rfl))⟩
    have hle_p : ∀ x,E x S->RH E rS x u->x ≠ u->RH E rS x p := by
     intro x hx hxu hne; rcases hwoS.2.1 x p hx his.1 with h | h
     · exact h
     · by_cases hxp : p = x
       · rw [hxp]; exact hwoS.1.2.1 x hx
       · exact (hne (hwoS.1.2.2.1 x u hx huS hxu (his.2.2.2 x hx ⟨h,hxp⟩))).elim
    refine hu_no' fu ⟨huS,?_,?_,(hfu_rel a (d 0)).mpr (o1 hfp.2.2.2.1),?_⟩
    · intro q hq; rcases (hfu q).mp hq with h1 | h2
      · rcases hfp.2.1 q h1 with ⟨x,y,hx,hle,hr,hqxy⟩; exact ⟨x,y,hx,hwoS.1.2.2.2 x p u hx his.1 huS hle his.2.2.1.1,hr,hqxy⟩
      · exact ⟨u,d r1,huS,hwoS.1.2.1 u huS,⟨r1,rfl⟩,(hspu q).mp h2 ▸ hpu⟩
    · intro x hxS hxu
      by_cases hxe : x = u
      · subst hxe; refine ⟨d r1,⟨⟨r1,rfl⟩,(hfu_rel x (d r1)).mpr (o2 ⟨rfl,rfl⟩)⟩,?_⟩; rintro y ⟨_,hy⟩; rcases (hfu_rel x y).mp hy with ⟨q,hq,hmq⟩ | ⟨_,rfl⟩
        · rcases hfp.2.1 q hmq with ⟨x',_,_,hx'le,_,hq'⟩; rcases ip_inj hN.1 hq hq' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hwoS.1.2.2.1 p x his.1 huS his.2.2.1.1 hx'le)).elim
        · rfl
      · have hxp := hle_p x hxS hxu hxe; rcases hfp.2.2.1 x hxS hxp with ⟨y,⟨hr,hy⟩,huniq⟩; refine ⟨y,⟨hr,(hfu_rel x y).mpr (o1 hy)⟩,fun y' ⟨hr',hy'⟩=>?_⟩; rcases (hfu_rel x y').mp hy' with h1 | ⟨heq,_⟩
        · exact huniq y' ⟨hr',h1⟩
        · exact (hxe heq).elim
    · intro x x' hxS hx'S hx'u his' r hfx
      by_cases hx'e : x' = u
      · subst hx'e; have hxp : x = p := is_inj hwoS his' his; subst hxp
        have hreq : r = r0 := by
         rcases (hfu_rel x (d r)).mp hfx with h1 | ⟨heq,_⟩
         · exact hd_inj ((hfp.2.2.1 x his.1 (hwoS.1.2.1 x his.1)).unique ⟨⟨r,rfl⟩,h1⟩ ⟨⟨r0,rfl⟩,hyp⟩)
         · exact (his.2.2.1.2 heq).elim
        subst hreq; exact (hfu_rel x' (d r1)).mpr (o2 ⟨rfl,rfl⟩)
      · have hx'p := hle_p x' hx'S hx'u hx'e; have hxn : x ≠ u := fun heq=>his'.2.2.1.2 (hwoS.1.2.2.1 x x' hxS hx'S his'.2.2.1.1 (heq ▸ hx'u)); rcases (hfu_rel x (d r)).mp hfx with h1 | ⟨heq,_⟩
        · exact (hfu_rel x' _).mpr (o1 (hfp.2.2.2.2 x x' hxS hx'S hx'p his' r h1))
        · exact (hxn heq).elim
 let τG : Fin 16->ℤ := Fin.cons 2 (Fin.cons 1 (Fin.cons 3 (Fin.cons 0 (fun _ : Fin 12=>(0 : ℤ)))))
 have hmodP : SP E τG (fun ρ =>
  ∃ x y : M,E x (ρ (fs 0))/\IP E x y (ρ 0) ∧
   ∃ f : M,M12U E (ρ (fs 0)) (ρ (f2 0))
    (ρ (f3 0)) x f (fun k=>ρ k.succ.succ.succ.succ) ∧
    RH E f x y) :=
  SP.ex 0 (SP.ex 0 (SP.and (SP.ma (fs 0) (f3 0) rfl) (SP.and (SP.ip (fs 0) 0 (f2 0) rfl rfl) (SP.ex 3 (SP.and (SP.im12 (f4 0) (f5 0) (f6 0) (f2 0) 0 (fun k=>k.succ.succ.succ.succ.succ.succ.succ) rfl (fun _=>rfl) rfl rfl rfl) (SP.rh 0 (f2 0) (fs 0) rfl rfl))))))
 rcases hmodP.cp hN (Fin.cons S (Fin.cons rS (Fin.cons a d))) with ⟨mod12,hmod12_0⟩
 have hmod12_p : ∀ p,E p mod12↔∃ x y,E x S/\IP E x y p ∧
  ∃ f,M12U E S rS a x f d/\RH E f x y := fun p=>by
  simpa only [cz,cs] using hmod12_0 p
 have hmod12_rel : ∀ x y,RH E mod12 x y ↔
  E x S/\∃ f,M12U E S rS a x f d/\RH E f x y := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hmod12_p p).mp hm with ⟨x',y',hx',hp',f,hf,hrel⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',f,hf,hrel⟩
  · rintro ⟨hx,f,hf,hrel⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hmod12_p p).mpr ⟨x,y,hx,hp,f,hf,hrel⟩⟩
 have hmod12_tot : ∀ x,E x S->∃! r : Fin 12,RH E mod12 x (d r) := by
  intro x hx; rcases hmod_ex x hx with ⟨f,hf⟩; rcases hf.2.2.1 x hx (hwoS.1.2.1 x hx) with ⟨y,⟨⟨r,rfl⟩,hy⟩,_⟩; refine ⟨r,(hmod12_rel x (d r)).mpr ⟨hx,f,hf,hy⟩,fun r' hr'=>?_⟩; rcases (hmod12_rel x (d r')).mp hr' with ⟨_,f',hf',hy'⟩; exact hd_inj (hmod_agree x x f' f (hwoS.1.2.1 x hx) hf' hf x (d r') (d r) hx (hwoS.1.2.1 x hx) hy' hy)
 have hmod12_a : RH E mod12 a (d 0) := by
  rcases hmod_ex a haS with ⟨f,hf⟩; exact (hmod12_rel a (d 0)).mpr ⟨haS,f,hf,hf.2.2.2.1⟩
 have hmod12_step : ∀ x x' (r : Fin 12),IM E S rS x x'->RH E mod12 x (d r) →
  RH E mod12 x' (d ⟨(r.val + 1) % 12,Nat.mod_lt _ (by decide)⟩) := by
  intro x x' r his hfx; rcases (hmod12_rel x (d r)).mp hfx with ⟨_,fx,hfx_u,hfx_r⟩; rcases hmod_ex x' his.2.1 with ⟨fx',hfx'_u⟩; rcases hfx'_u.2.2.1 x his.1 his.2.2.1.1 with ⟨yx,⟨_,hyx⟩,_⟩; have hyeq := hmod_agree x x' fx fx' his.2.2.1.1 hfx_u hfx'_u x (d r) yx his.1 (hwoS.1.2.1 x his.1) hfx_r hyx; rw [← hyeq] at hyx; exact (hmod12_rel x' _).mpr ⟨his.2.1,fx',hfx'_u,hfx'_u.2.2.2.2 x x' his.1 his.2.1 (hwoS.1.2.1 x' his.2.1) his r hyx⟩
 have hmod12_pow : ∀ (k : ℕ) (hk : k < 12) (q x : M),
  RH E mod12 q (d 0)->ISP E S rS k q x->RH E mod12 x (d ⟨k,hk⟩) := by
  intro k; induction k with
  | zero=>intro _ q x hq ⟨_,rfl⟩; exact hq
  | succ m ih =>
   intro hk q x hq ⟨w,hw,his⟩; have hmw := ih (by omega) q w hq hw; have hst := hmod12_step w x ⟨m,by omega⟩ his hmw; convert hst using 2; ext; dsimp; omega
 have hmod12_back : ∀ (k : ℕ) (hk : k < 12) (x : M),
  E x S->RH E mod12 x (d ⟨k,hk⟩) →
  ∃ q : M,E q S/\RH E mod12 q (d 0)/\ISP E S rS k q x := by
  intro k; induction k with
  | zero=>intro _ x hx hmod; exact ⟨x,hx,hmod,hx,rfl⟩
  | succ m ih =>
   intro hk x hx hmod
   have hxa : x ≠ a := by
    intro heq; subst heq; have h0 : (⟨m + 1,hk⟩ : Fin 12) = 0 := (hmod12_tot x hx).unique hmod hmod12_a; have := congrArg Fin.val h0; dsimp at this; omega
   rcases hno_lim x hx hxa with ⟨p,his⟩; rcases hmod12_tot p his.1 with ⟨rp,hrp,_⟩; have hst := hmod12_step p x rp his hrp; have hreq := (hmod12_tot x hx).unique hst hmod
   have hrp_val : rp.val = m := by
    have := congrArg Fin.val hreq; dsimp at this; have hlt := rp.isLt; omega
   have hrp_eq : rp = ⟨m,by omega⟩ := Fin.ext hrp_val; rw [hrp_eq] at hrp; rcases ih (by omega) p his.1 hrp with ⟨q,hqS,hq0,hqsp⟩; exact ⟨q,hqS,hq0,p,hqsp,his⟩
 have hQP : SP E ![0,1,3,3,0] (fun ρ =>
  E (ρ 0) (ρ 1)/\RH E (ρ 3) (ρ 0) (ρ 4) ∧
  ∃ q11 : M,ISP E (ρ 1) (ρ 2) 11 (ρ 0) q11) :=
  SP.and (SP.ma 0 1 (by decide))
   (SP.and (SP.rh 3 0 4 (by decide) (by decide))
    (SP.ex 0 (SP.isp (fs 1) (fs 2) (fs 0) 0 11 (by decide) (by decide) (by decide))))
 rcases hQP.cp hN ![S,rS,mod12,d 0] with ⟨Q,hQ0⟩
 have hQ : ∀ q,E q Q↔E q S/\RH E mod12 q (d 0)/\∃ q11,ISP E S rS 11 q q11 :=
  fun q=>by simpa using hQ0 q
 have hRQ_P : SP E ![2,1,3] (fun ρ =>
  ∃ x y : M,E x (ρ 1)/\E y (ρ 1)/\IP E x y (ρ 0)/\RH E (ρ 2) x y) :=
  SP.ex 0 (SP.ex 0 (SP.and
   (SP.ma (fs 0) (f2 1) (by decide))
   (SP.and (SP.ma 0 (f2 1) (by decide))
    (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
     (SP.rh (f2 2) (fs 0) 0 (by decide) (by decide))))))
 rcases hRQ_P.cp hN ![Q,rS] with ⟨R_Q,hRQ0⟩
 have hRQ_p : ∀ p,E p R_Q↔∃ x y,E x Q/\E y Q/\IP E x y p/\RH E rS x y :=
  fun p=>by simpa using hRQ0 p
 have hRQ : ∀ x y,RH E R_Q x y↔E x Q/\E y Q/\RH E rS x y := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRQ_p p).mp hm with ⟨x',y',hx',hy',hp',hle⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy',hle⟩
  · rintro ⟨hx,hy,hle⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hRQ_p p).mpr ⟨x,y,hx,hy,hp,hle⟩⟩
 have hwoQ : IWO E Q R_Q := by
  refine ⟨⟨fun p hp=>by rcases (hRQ_p p).mp hp with ⟨x,y,hx,hy,hp',_⟩; exact ⟨x,y,hx,hy,hp'⟩,
   fun x hx=>(hRQ x x).mpr ⟨hx,hx,hwoS.1.2.1 x ((hQ x).mp hx).1⟩,
   fun x y hx hy h1 h2=>hwoS.1.2.2.1 x y ((hQ x).mp hx).1 ((hQ y).mp hy).1 ((hRQ x y).mp h1).2.2 ((hRQ y x).mp h2).2.2,
   fun x y z hx hy hz h1 h2=>(hRQ x z).mpr ⟨hx,hz, hwoS.1.2.2.2 x y z ((hQ x).mp hx).1 ((hQ y).mp hy).1 ((hQ z).mp hz).1 ((hRQ x y).mp h1).2.2 ((hRQ y z).mp h2).2.2⟩⟩,
   fun x y hx hy=>by
    rcases hwoS.2.1 x y ((hQ x).mp hx).1 ((hQ y).mp hy).1 with h | h
    · exact o1 ((hRQ x y).mpr ⟨hx,hy,h⟩)
    · exact o2 ((hRQ y x).mpr ⟨hy,hx,h⟩),
   fun A hA hne=>by
    rcases hwoS.2.2 A (fun x hx=>((hQ x).mp (hA x hx)).1) hne with ⟨m,hmA,hleast⟩
    exact ⟨m,hmA,fun x hxA=>(hRQ m x).mpr ⟨hA m hmA,hA x hxA,hleast x hxA⟩⟩⟩
 have hsucc_or_near_max : ∀ (k : ℕ) (x : M),E x S →
  (∃ y,ISP E S rS k x y)\/(∃ j : ℕ,j < k/\ISP E S rS j x max_S) := by
  intro k; induction k with
  | zero=>intro x hx; exact o1 ⟨x,hx,rfl⟩
  | succ m ih =>
   intro x hx; rcases ih x hx with ⟨w,hw⟩ | ⟨j,hj,hsp⟩
   · by_cases hwm : w = max_S
     · exact o2 ⟨m,by omega,hwm ▸ hw⟩
     · rcases hhas_succ w (sp_mr hw) hwm with ⟨v,hv⟩; exact o1 ⟨v,w,hw,hv⟩
   · exact o2 ⟨j,by omega,hsp⟩
 have hS_decomp : ∀ x,E x S →
  (∃ r : Fin 12,∃ q,E q Q/\ISP E S rS r.val q x) ∨
  (∃ j : Fin 11,ISP E S rS j.val x max_S) := by
  intro x hx; rcases hmod12_tot x hx with ⟨r,hr,_⟩; rcases hmod12_back r.val r.isLt x hx hr with ⟨q,hqS,hq0,hqsp⟩; rcases hsucc_or_near_max 11 q hqS with ⟨q11,hq11⟩ | ⟨j,hj,hqm⟩
  · exact o1 ⟨r,q,(hQ q).mpr ⟨hqS,hq0,q11,hq11⟩,hqsp⟩
  ·
   have hrle : r.val<=j := by
    by_contra hgt; obtain ⟨t,ht,hreq⟩ : ∃ t,0 < t/\r.val = j + t := ⟨r.val - j,by omega,by omega⟩; rw [hreq] at hqsp; rcases sp_add.mp hqsp with ⟨w,hw,hwt⟩; have hwm := sp_uq hwoS.1 hw hqm; rw [hwm] at hwt; have hlt := sp_st hwoS.1 ht hwt; exact hlt.2 (hwoS.1.2.2.1 max_S x hmaxS.1 hx hlt.1 (hmaxS.2 x hx))
   obtain ⟨d0,hd0⟩ : ∃ d0,j = r.val + d0 := ⟨j - r.val,by omega⟩; rw [hd0] at hqm; rcases sp_add.mp hqm with ⟨w,hw,hwd⟩; have hwx := sp_uq hwoS.1 hw hqsp; subst hwx; exact o2 ⟨⟨d0,by omega⟩,hwd⟩
 have hQ_inf : Infinite {q : M // E q Q} := by
  rw [← not_finite_iff_infinite]; intro hfinQ
  haveI : Finite {q : M // E q Q} := hfinQ
  let f : {x : M // E x S}->(Fin 12 × {q : M // E q Q}) ⊕ Fin 11 := fun x =>
   if h : ∃ r : Fin 12,∃ q,E q Q/\ISP E S rS r.val q x.1 then
    let r := Classical.choose h; let q := Classical.choose (Classical.choose_spec h)
    .inl (r,⟨q,(Classical.choose_spec (Classical.choose_spec h)).1⟩)
   else
    .inr (Classical.choose ((hS_decomp x.1 x.2).resolve_left h))
  have hfinj : Function.Injective f := by
   intro x_1 x_2 heq; dsimp only [f] at heq
   by_cases h1 : ∃ r : Fin 12,∃ q,E q Q/\ISP E S rS r.val q x_1.1 <;>
   by_cases h2 : ∃ r : Fin 12,∃ q,E q Q/\ISP E S rS r.val q x_2.1 <;>
   simp only [h1,h2,↓reduceDIte] at heq
   · have hpair := Sum.inl.inj heq; have hreq : (Classical.choose h1).val = (Classical.choose h2).val := congrArg (fun p=>p.1.val) hpair; have hqeq : Classical.choose (Classical.choose_spec h1) = Classical.choose (Classical.choose_spec h2) := congrArg (fun p=>p.2.1) hpair; have hsp1 := (Classical.choose_spec (Classical.choose_spec h1)).2; have hsp2 := (Classical.choose_spec (Classical.choose_spec h2)).2; rw [hqeq,hreq] at hsp1; exact Subtype.ext (sp_uq hwoS.1 hsp1 hsp2)
   · cases heq
   · cases heq
   · have hj := Sum.inr.inj heq; have hsp1 := Classical.choose_spec ((hS_decomp x_1.1 x_1.2).resolve_left h1); have hsp2 := Classical.choose_spec ((hS_decomp x_2.1 x_2.2).resolve_left h2); rw [hj] at hsp1; exact Subtype.ext (sp_inj hwoS hsp1 hsp2)
  exact hinfS (Finite.of_injective f hfinj)
 have haQ : E a Q := by
  rcases hsucc_or_near_max 11 a haS with ⟨a11,ha11⟩ | ⟨j,hj,ham⟩
  · exact (hQ a).mpr ⟨haS,hmod12_a,a11,ha11⟩
  · exfalso
    have hbad : ∀ x,E x S->∃ k : Fin 11,ISP E S rS k.val a x := by
     by_contra hno; push Not at hno
     have hP : SP E ![0,1,3,0] (fun ρ=>¬ ∃ k : Fin 11,ISP E (ρ 1) (ρ 2) k.val (ρ 3) (ρ 0)) :=
      SP.not (SP.fex fun k=>SP.isp 1 2 3 0 k.val (by decide) (by decide) (by decide))
     rcases nfu_min hN hwoS hP ![S,rS,a] (by simpa using hno) with ⟨u,huS,hu_no,hu_least⟩
     have hu_no' : ∀ k : Fin 11,¬ ISP E S rS k.val a u := by simpa using hu_no
     have hua : u ≠ a := fun h=>hu_no' 0 ⟨haS,h.symm⟩; rcases hno_lim u huS hua with ⟨p,his⟩
     have hexp : ∃ k : Fin 11,ISP E S rS k.val a p := by
      by_contra hnop; exact his.2.2.1.2 (hwoS.1.2.2.1 p u his.1 huS his.2.2.1.1 (hu_least p his.1 (by simpa using hnop)))
     rcases hexp with ⟨k,hk⟩
     by_cases hkj : k.val < j
     · exact hu_no' ⟨k.val + 1,by omega⟩ ⟨p,hk,his⟩
     · obtain ⟨t,hkeq⟩ : ∃ t,k.val = j + t := ⟨k.val - j,by omega⟩; rw [hkeq] at hk; rcases sp_add.mp hk with ⟨w,hw,hwt⟩; have hwm := sp_uq hwoS.1 hw ham; rw [hwm] at hwt; have hle_m := sp_le hwoS.1 hwt; have hmp := hwoS.1.2.2.1 max_S p hmaxS.1 his.1 hle_m (hmaxS.2 p his.1); rw [← hmp] at his; exact his.2.2.1.2 (hwoS.1.2.2.1 max_S u hmaxS.1 huS his.2.2.1.1 (hmaxS.2 u huS))
    let g : {x : M // E x S}->Fin 11 := fun x=>Classical.choose (hbad x.1 x.2)
    have hginj : Function.Injective g := fun x_1 x_2 heq=>by
     have h1 := Classical.choose_spec (hbad x_1.1 x_1.2); have h2 := Classical.choose_spec (hbad x_2.1 x_2.2); dsimp only [g] at heq; rw [heq] at h1; exact Subtype.ext (sp_uq hwoS.1 h1 h2)
    exact hinfS (Finite.of_injective g hginj)
 have hQ_max_ex : ∃ q_max,E q_max Q/\∀ q,E q Q->RH E R_Q q q_max := by
  have hP : SP E ![0,1,3] (fun ρ=>∀ q : M,E q (ρ 1)->RH E (ρ 2) q (ρ 0)) :=
   SP.all 0 (SP.imp (SP.ma 0 (fs 1) (by decide))
    (SP.rh (fs 2) 0 (fs 0) (by decide) (by decide)))
  rcases nfu_min hN hwoS hP ![Q,rS] (by simpa using ⟨max_S,hmaxS.1,fun q hq=>hmaxS.2 q ((hQ q).mp hq).1⟩) with
   ⟨m,hmS,hm_ub,hm_least⟩
  have hm_ub' : ∀ q,E q Q->RH E rS q m := by simpa using hm_ub
  have hmQ : E m Q := by
   by_cases hma : m = a
   · exact hma ▸ haQ
   · rcases hno_lim m hmS hma with ⟨p,his⟩
     have hnot_ub : ¬ ∀ q,E q Q->RH E rS q p := fun hub =>
      his.2.2.1.2 (hwoS.1.2.2.1 p m his.1 hmS his.2.2.1.1 (hm_least p his.1 (by simpa using hub)))
     push Not at hnot_ub; rcases hnot_ub with ⟨q,hqQ,hnqp⟩
     have hp_lt_q : RS E rS p q := by
      rcases hwoS.2.1 p q his.1 ((hQ q).mp hqQ).1 with h | h
      · exact ⟨h,fun heq=>hnqp (heq ▸ hwoS.1.2.1 p his.1)⟩
      · exact (hnqp h).elim
     have hmq := hwoS.1.2.2.1 m q hmS ((hQ q).mp hqQ).1 (his.2.2.2 q ((hQ q).mp hqQ).1 hp_lt_q) (hm_ub' q hqQ); exact hmq ▸ hqQ
  exact ⟨m,hmQ,fun q hq=>(hRQ q m).mpr ⟨hq,hmQ,hm_ub' q hq⟩⟩
 rcases hQ_max_ex with ⟨q_max,hqmaxQ,hqmax_ge⟩
 have hseg_S : ∀ (m : ℕ) (q w x : M),ISP E S rS m q w->E x S →
  RH E rS q x->RH E rS x w->∃ k : ℕ,k<=m/\ISP E S rS k q x := by
  intro m; induction m with
  | zero =>
   intro q w x ⟨hq,rfl⟩ hx hqx hxw; exact ⟨0,le_rfl,hq,hwoS.1.2.2.1 q x hq hx hqx hxw⟩
  | succ m' ih =>
   intro q w x ⟨w',hw',his'⟩ hx hqx hxw
   by_cases hxw_eq : x = w
   · subst hxw_eq; exact ⟨m' + 1,le_rfl,w',hw',his'⟩
   · have hx_le_w' : RH E rS x w' := by
      rcases hwoS.2.1 x w' hx his'.1 with h1 | h1
      · exact h1
      · by_cases hxw' : w' = x
        · rw [hxw']; exact hwoS.1.2.1 x hx
        · exact (hxw_eq (hwoS.1.2.2.1 x w hx his'.2.1 hxw (his'.2.2.2 x hx ⟨h1,hxw'⟩))).elim
     rcases ih q w' x hw' hx hqx hx_le_w' with ⟨k,hk,hsp⟩; exact ⟨k,by omega,hsp⟩
 have hq12_le_of_gt : ∀ q q12 u,E q Q->E u Q->RS E rS q u →
  ISP E S rS 12 q q12->RH E rS q12 u := by
  intro q q12 u hqQ huQ hqu hq12; have huS := ((hQ u).mp huQ).1; rcases hwoS.2.1 q12 u (sp_mr hq12) huS with h | h
  · exact h
  · rcases hseg_S 12 q q12 u hq12 huS hqu.1 h with ⟨k,hkle,hsp⟩
    have hkpos : 0 < k := by cases k with | zero=>exact (hqu.2 hsp.2).elim | succ _=>omega
    by_cases hk12 : k = 12
    · subst hk12; rw [sp_uq hwoS.1 hq12 hsp]; exact hwoS.1.2.1 u huS
    · have hmod_u := hmod12_pow k (by omega) q u ((hQ q).mp hqQ).2.1 hsp; have hkeq := (hmod12_tot u huS).unique hmod_u ((hQ u).mp huQ).2.1; have := congrArg Fin.val hkeq; dsimp at this; omega
 have hQ_succ : ∀ q,E q Q->q ≠ q_max->∃ q',ISP E S rS 12 q q'/\IM E Q R_Q q q' := by
  intro q hqQ hne; rcases ((hQ q).mp hqQ).2.2 with ⟨q11,hq11⟩
  have hq11_ne_max : q11 ≠ max_S := by
   intro heq; have hq_lt_qm : RS E rS q q_max := ⟨((hRQ q q_max).mp (hqmax_ge q hqQ)).2.2,hne⟩; rcases ((hQ q_max).mp hqmaxQ).2.2 with ⟨qm11,hqm11⟩; have hst := isSuccPow_mono_lt hwoS hq11 hqm11 hq_lt_qm; rw [heq] at hst; exact hst.2 (hwoS.1.2.2.1 max_S qm11 hmaxS.1 (sp_mr hqm11) hst.1 (hmaxS.2 qm11 (sp_mr hqm11)))
  rcases hhas_succ q11 (sp_mr hq11) hq11_ne_max with ⟨q12,his12⟩; have hq12_sp : ISP E S rS 12 q q12 := ⟨q11,hq11,his12⟩
  have hq12_mod : RH E mod12 q12 (d 0) := by
   have h11m := hmod12_pow 11 (by decide) q q11 ((hQ q).mp hqQ).2.1 hq11; have := hmod12_step q11 q12 ⟨11,by decide⟩ his12 h11m; convert this using 2; decide
  have hq12_le_qm : RH E rS q12 q_max := hq12_le_of_gt q q12 q_max hqQ hqmaxQ ⟨((hRQ q q_max).mp (hqmax_ge q hqQ)).2.2,hne⟩ hq12_sp
  have hq12_Q : E q12 Q := by
   refine (hQ q12).mpr ⟨his12.2.1,hq12_mod,?_⟩; rcases hsucc_or_near_max 11 q12 his12.2.1 with h11 | ⟨j,hj,hspj⟩
   · exact h11
   · exfalso; rcases ((hQ q_max).mp hqmaxQ).2.2 with ⟨qm11,hqm11⟩; obtain ⟨t,ht,h11eq⟩ : ∃ t,0 < t/\11 = j + t := ⟨11 - j,by omega,by omega⟩; rw [h11eq] at hqm11; rcases sp_add.mp hqm11 with ⟨w,hwj,hwt⟩
     by_cases heq : q12 = q_max
     · subst heq; have := sp_uq hwoS.1 hspj hwj; subst this; have hlt := sp_st hwoS.1 ht hwt; exact hlt.2 (hwoS.1.2.2.1 max_S qm11 hmaxS.1 (sp_mr hwt) hlt.1 (hmaxS.2 qm11 (sp_mr hwt)))
     · have hst := isSuccPow_mono_lt hwoS hspj hwj ⟨hq12_le_qm,heq⟩; exact hst.2 (hwoS.1.2.2.1 max_S w hmaxS.1 (sp_mr hwj) hst.1 (hmaxS.2 w (sp_mr hwj)))
  refine ⟨q12,hq12_sp,hqQ,hq12_Q,⟨(hRQ q q12).mpr ⟨hqQ,hq12_Q,(sp_st hwoS.1 (by omega) hq12_sp).1⟩,
   (sp_st hwoS.1 (by omega) hq12_sp).2⟩,fun u huQ hqu =>
   (hRQ q12 u).mpr ⟨hq12_Q,huQ,hq12_le_of_gt q q12 u hqQ huQ ⟨((hRQ q u).mp hqu.1).2.2,hqu.2⟩ hq12_sp⟩⟩
 have hQ_no_lim : ∀ q,E q Q->¬ IL E Q R_Q q := by
  intro q hqQ hlim; have hqS := ((hQ q).mp hqQ).1
  have hqa : q ≠ a := by
   intro heq; subst heq; rcases hlim.2.1 with ⟨v,hvQ,hvst⟩; exact hvst.2 (hwoQ.1.2.2.1 v q hvQ hqQ hvst.1 ((hRQ q v).mpr ⟨hqQ,hvQ,hleast_a.2 v ((hQ v).mp hvQ).1⟩))
  rcases hno_lim q hqS hqa with ⟨p1,his1⟩; rcases hmod12_tot p1 his1.1 with ⟨rp,hrp,_⟩; have hst1 := hmod12_step p1 q rp his1 hrp; have hreq := (hmod12_tot q hqS).unique hst1 ((hQ q).mp hqQ).2.1
  have hrp11 : rp = ⟨11,by decide⟩ := by
   ext
   have hval : (rp.val + 1) % 12 = 0 := by simpa using congrArg Fin.val hreq
   have hlt := rp.isLt; dsimp; omega
  rw [hrp11] at hrp; rcases hmod12_back 11 (by decide) p1 his1.1 hrp with ⟨p,hpS,hp0,hpsp⟩; have hpQ : E p Q := (hQ p).mpr ⟨hpS,hp0,p1,hpsp⟩; have hp12 : ISP E S rS 12 p q := ⟨p1,hpsp,his1⟩
  have hp_lt_q : RS E R_Q p q :=
   ⟨(hRQ p q).mpr ⟨hpQ,hqQ,(sp_st hwoS.1 (by omega) hp12).1⟩,
    (sp_st hwoS.1 (by omega) hp12).2⟩
  have hisQ : IM E Q R_Q p q :=
   ⟨hpQ,hqQ,hp_lt_q,fun u huQ hpu =>
    (hRQ q u).mpr ⟨hqQ,huQ,hq12_le_of_gt p q u hpQ huQ ⟨((hRQ p u).mp hpu.1).2.2,hpu.2⟩ hp12⟩⟩
  exact hlim.2.2 p hpQ hp_lt_q hisQ
 have hmk11Q : ∀ r : Fin 11,∃ g : M,∀ p : M,E p g ↔
  ∃ q y : M,E q Q/\IP E q y p/\ISP E S rS r.val q y := by
  intro r
  have hP : SP E ![2,1,1,3] (fun ρ =>
   ∃ q y : M,E q (ρ 1)/\IP E q y (ρ 0)/\ISP E (ρ 2) (ρ 3) r.val q y) :=
   SP.ex 0 (SP.ex 0 (SP.and
    (SP.ma (fs 0) (f2 1) (by decide))
    (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
     (SP.isp (f2 2) (f2 3) (fs 0) 0 r.val (by decide) (by decide) (by decide)))))
  rcases hP.cp hN ![Q,S,rS] with ⟨g,hg⟩; exact ⟨g,fun p=>by simpa using hg p⟩
 choose φQ hφQ using hmk11Q
 have hφQ_rel : ∀ (r : Fin 11) (q y : M),RH E (φQ r) q y↔E q Q/\ISP E S rS r.val q y := by
  intro r q y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hφQ r p).mp hm with ⟨q',y',hq',hp',hsp⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hq',hsp⟩
  · rintro ⟨hq,hsp⟩; rcases nfu_pr hN q y with ⟨p,hp⟩; exact ⟨p,hp,(hφQ r p).mpr ⟨q,y,hq,hp,hsp⟩⟩
 rcases ((hQ a).mp haQ).2.2 with ⟨a11,ha11⟩
 have h11Q : HNC E 11 Q φQ a11 := by
  refine ⟨fun r p hp=>by rcases (hφQ r p).mp hp with ⟨q,y,hq,hp',_⟩; exact ⟨q,y,hq,hp'⟩,
   fun r q hq=>?_,fun r_1 r_2 q1 q2 y h1 h2=>?_,fun r q h=>?_⟩
  · rcases ((hQ q).mp hq).2.2 with ⟨q11,hq11⟩; obtain ⟨d0,hd0⟩ : ∃ d0,11 = r.val + d0 := ⟨11 - r.val,by omega⟩; rw [hd0] at hq11; rcases sp_add.mp hq11 with ⟨y,hy,_⟩; exact ⟨y,(hφQ_rel r q y).mpr ⟨hq,hy⟩,fun y' hy'=>sp_uq hwoS.1 ((hφQ_rel r q y').mp hy').2 hy⟩
  · rcases (hφQ_rel r_1 q1 y).mp h1 with ⟨hq1,hsp1⟩; rcases (hφQ_rel r_2 q2 y).mp h2 with ⟨hq2,hsp2⟩; have hm1 := hmod12_pow r_1.val (by omega) q1 y ((hQ q1).mp hq1).2.1 hsp1; have hm2 := hmod12_pow r_2.val (by omega) q2 y ((hQ q2).mp hq2).2.1 hsp2
    have hreq : r_1 = r_2 := Fin.ext (by
     have := congrArg Fin.val ((hmod12_tot y (sp_mr hsp1)).unique hm1 hm2)
     dsimp at this; exact this)
    subst hreq; exact ⟨rfl,sp_inj hwoS hsp1 hsp2⟩
  · rcases (hφQ_rel r q a11).mp h with ⟨hq,hsp⟩; have hm1 := hmod12_pow r.val (by omega) q a11 ((hQ q).mp hq).2.1 hsp; have hm2 := hmod12_pow 11 (by decide) a a11 hmod12_a ha11; have := congrArg Fin.val ((hmod12_tot a11 (sp_mr ha11)).unique hm1 hm2); dsimp at this; omega
 rcases nfu_PW hN hwoQ h11Q with ⟨K_Q,R_KQ,e_Q,hclQ,hordQ,hbotQ,hpureQ,_⟩; rcases nfu_dual_order hN K_Q R_KQ with ⟨R_KQ_op,hRKQ_op_p⟩
 have hRKQ_op : ∀ x y,RH E R_KQ_op x y↔E x K_Q/\E y K_Q/\RH E R_KQ y x := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRKQ_op_p p).mp hm with ⟨x',y',hx',hy',hp',hle⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy',hle⟩
  · rintro ⟨hx,hy,hle⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hRKQ_op_p p).mpr ⟨x,y,hx,hy,hp,hle⟩⟩
 have hclQ_op : ICL E K_Q R_KQ_op := isCompleteLattice_dual hclQ (nfu_pr hN) hN.1 hRKQ_op_p
 have hmk_fin_wo : ∀ N : ℕ,∃ (WN RN : M) (wN : Fin N->M),
  Function.Injective wN ∧
  (∀ x,E x WN↔∃ i : Fin N,x = wN i) ∧
  (∀ x y,RH E RN x y↔∃ i j : Fin N,x = wN i/\y = wN j/\i.val<=j.val) ∧
  IWO E WN RN/\Finite {x : M // E x WN} := by
  intro N; let wN : Fin N->M := fun i=>ι (12 + i.val); have hwN_inj : Function.Injective wN := fun i j hij=>Fin.ext (by have := ι.injective hij; omega); rcases nfu_finset hN (Finset.univ.image wN) with ⟨WN,hWN_f⟩
  have hWN : ∀ x,E x WN↔∃ i : Fin N,x = wN i := fun x=>by
   rw [hWN_f,Finset.mem_image]; constructor
   · rintro ⟨i,_,rfl⟩; exact ⟨i,rfl⟩
   · rintro ⟨i,rfl⟩; exact ⟨i,Finset.mem_univ i,rfl⟩
  have hprN : ∀ ij : Fin N × Fin N,∃ p : M,IP E (wN ij.1) (wN ij.2) p := fun ij=>nfu_pr hN _ _
  choose prN hprN_spec using hprN
  rcases nfu_finset hN ((Finset.univ.filter (fun ij : Fin N × Fin N=>ij.1.val<=ij.2.val)).image prN) with ⟨RN,hRN_f⟩
  have hRN_rel : ∀ x y,RH E RN x y↔∃ i j : Fin N,x = wN i/\y = wN j/\i.val<=j.val := by
   intro x y; constructor
   · rintro ⟨p,hp,hm⟩; rw [hRN_f,Finset.mem_image] at hm; rcases hm with ⟨⟨i,j⟩,hij,rfl⟩; rw [Finset.mem_filter] at hij; rcases ip_inj hN.1 hp (hprN_spec (i,j)) with ⟨rfl,rfl⟩; exact ⟨i,j,rfl,rfl,hij.2⟩
   · rintro ⟨i,j,rfl,rfl,hle⟩; refine ⟨prN (i,j),hprN_spec (i,j),?_⟩; rw [hRN_f,Finset.mem_image]; exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,rfl⟩
  have hwoN : IWO E WN RN := by
   refine ⟨⟨fun p hp=>by
    rw [hRN_f,Finset.mem_image] at hp; rcases hp with ⟨⟨i,j⟩,_,rfl⟩
    exact ⟨wN i,wN j,(hWN _).mpr ⟨i,rfl⟩,(hWN _).mpr ⟨j,rfl⟩,hprN_spec (i,j)⟩,
    fun x hx=>by rcases (hWN x).mp hx with ⟨i,rfl⟩; exact (hRN_rel _ _).mpr ⟨i,i,rfl,rfl,le_rfl⟩,
    fun x y hx hy h1 h2=>by
     rcases (hRN_rel x y).mp h1 with ⟨i,j,rfl,rfl,h12⟩; rcases (hRN_rel _ _).mp h2 with ⟨j',i',hj,hi,h21⟩; have hje := hwN_inj hj; have hie := hwN_inj hi; subst hje; subst hie
     exact congrArg wN (Fin.ext (by omega)),
    fun x y z hx hy hz h1 h2=>by
     rcases (hRN_rel x y).mp h1 with ⟨i,j,rfl,rfl,h12⟩; rcases (hRN_rel _ z).mp h2 with ⟨j',k,hj,rfl,h23⟩; have hje := hwN_inj hj; subst hje
     exact (hRN_rel _ _).mpr ⟨i,k,rfl,rfl,by omega⟩⟩,
    fun x y hx hy=>by
     rcases (hWN x).mp hx with ⟨i,rfl⟩; rcases (hWN y).mp hy with ⟨j,rfl⟩; rcases le_total i.val j.val with h | h
     · exact o1 ((hRN_rel _ _).mpr ⟨i,j,rfl,rfl,h⟩)
     · exact o2 ((hRN_rel _ _).mpr ⟨j,i,rfl,rfl,h⟩),
    fun A hA ⟨x_0,hx_0A⟩=>by
     have hex : ∃ n : ℕ,∃ h : n < N,E (wN ⟨n,h⟩) A := by
      rcases (hWN x_0).mp (hA x_0 hx_0A) with ⟨i,rfl⟩; exact ⟨i.val,i.isLt,hx_0A⟩
     let n0 := Nat.find hex; rcases Nat.find_spec hex with ⟨hn0lt,hmem0⟩; refine ⟨wN ⟨n0,hn0lt⟩,hmem0,fun y hyA=>?_⟩; rcases (hWN y).mp (hA y hyA) with ⟨j,rfl⟩
     exact (hRN_rel _ _).mpr ⟨⟨n0,hn0lt⟩,j,rfl,rfl,Nat.find_min' hex ⟨j.isLt,hyA⟩⟩⟩
  have hfinN : Finite {x : M // E x WN} :=
   Finite.of_surjective (fun i : Fin N=>(⟨wN i,(hWN _).mpr ⟨i,rfl⟩⟩ : {x : M // E x WN})) fun ⟨x,hx⟩=>by
    rcases (hWN x).mp hx with ⟨i,rfl⟩; exact ⟨i,rfl⟩
  exact ⟨WN,RN,wN,hwN_inj,hWN,hRN_rel,hwoN,hfinN⟩
 rcases hmk_fin_wo 144 with ⟨W144,R144,w144,hw144_inj,hW144,hR144_rel,hwo144,hfin144⟩; rcases nfu_cpf hN 11 hfin144 with ⟨φ144,z0_144,h11_144⟩; rcases nfu_PW hN hwo144 h11_144 with ⟨K144,R_K144,e144,hcl144,hord144,hbot144,_,_⟩; have hw0_144 : E (w144 0) W144 := (hW144 _).mpr ⟨0,rfl⟩
 rcases hfree K144 R_K144 (e144 (.pure 0 ⟨w144 0,hw0_144⟩)).1 (e144 (.pure 1 ⟨w144 0,hw0_144⟩)).1
  (e144 (.pure 2 ⟨w144 0,hw0_144⟩)).1 hcl144 (e144 _).2 (e144 _).2 (e144 _).2 with
  ⟨F1,⟨hhom1,hF1a,hF1b,hF1c⟩,_⟩
 rcases hfree K_Q R_KQ_op (e_Q (.pure 0 ⟨a,haQ⟩)).1 (e_Q (.pure 1 ⟨a,haQ⟩)).1
  (e_Q (.pure 2 ⟨a,haQ⟩)).1 hclQ_op (e_Q _).2 (e_Q _).2 (e_Q _).2 with
  ⟨F_2,⟨hhom2,hF2a,hF2b,hF2c⟩,_⟩
 rcases nfu_dse hN hcl haL hbL hcL hwo144 with ⟨dx,dy,dz,hsp144⟩; rcases nfu_dual_order hN L rL with ⟨R_L_op,hRL_op_p⟩
 have hRL_op : ∀ x y,RH E R_L_op x y↔E x L/\E y L/\RH E rL y x := by
  intro x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hRL_op_p p).mp hm with ⟨x',y',hx',hy',hp',hle⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hy',hle⟩
  · rintro ⟨hx,hy,hle⟩; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hRL_op_p p).mpr ⟨x,y,hx,hy,hp,hle⟩⟩
 have hclL_op : ICL E L R_L_op := isCompleteLattice_dual hcl (nfu_pr hN) hN.1 hRL_op_p; rcases nfu_dse hN hclL_op haL hbL hcL hwoQ with ⟨ux,uy,uz,hspQ⟩
 have hF1_step_bot : ∀ (x y z x' : M) (c0 c1 c2 : Fin 3) (h12 : c1 ≠ c2),
  E x L->E y L->E z L →
  RH E F1 x (e144 (.pure c0 ⟨w144 0,hw0_144⟩)).1 →
  RH E F1 y (e144 (.pure c1 ⟨w144 0,hw0_144⟩)).1 →
  RH E F1 z (e144 (.pure c2 ⟨w144 0,hw0_144⟩)).1 →
  (∃ u,IMe E L rL y z u/\IJ E L rL x u x') →
  RH E F1 x' (e144 (.pure c0 ⟨w144 0,hw0_144⟩)).1 := by
  intro x y z x' c0 c1 c2 h12 hxL hyL hzL hFx hFy hFz ⟨u,hm,hj⟩; rcases hhom1.1.2 u hm.1 with ⟨fu,⟨hfuK,hFu⟩,_⟩; rcases hhom1.1.2 x' hj.1 with ⟨fx',⟨hfx'K,hFx'⟩,_⟩; have hFm := hom_m hN.1 hhom1 (nfu_up hN y z) hyL hzL hm hFy hFz hFu
  have hbot_m := spiral_meet_pure_ne (leW := fun a b : {w : M // E w W144}=>RH E R144 a.1 b.1)
   c1 c2 h12 ⟨w144 0,hw0_144⟩ ⟨w144 0,hw0_144⟩
  have hfu_eq : fu = (e144 .bot).1 := by
   have h1 : RH E R_K144 fu (e144 .bot).1 := by
    have := hbot_m.2.2 (e144.symm ⟨fu,hfuK⟩)
     ((hord144 _ _).mp (by simpa using hFm.1)) ((hord144 _ _).mp (by simpa using hFm.2.1))
    simpa using (hord144 (e144.symm ⟨fu,hfuK⟩) .bot).mpr this
   have h2 : RH E R_K144 (e144 .bot).1 fu := by
    simpa using (hord144 .bot (e144.symm ⟨fu,hfuK⟩)).mpr trivial
   exact hcl144.1.2.2.1 fu (e144 .bot).1 hfuK (e144 .bot).2 h1 h2
  rw [hfu_eq] at hFu; have hFj := hom_j hN.1 hhom1 (nfu_up hN x u) hxL hm.1 hj hFx hFu hFx'
  have hfx'_eq : fx' = (e144 (.pure c0 ⟨w144 0,hw0_144⟩)).1 := by
   have h1 : RH E R_K144 fx' (e144 (.pure c0 ⟨w144 0,hw0_144⟩)).1 := hFj.2.2 _ (e144 _).2 (hcl144.1.2.1 _ (e144 _).2) ((hord144 .bot _).mpr trivial); exact hcl144.1.2.2.1 _ _ hfx'K (e144 _).2 h1 hFj.1
  rw [← hfx'_eq]; exact hFx'
 have hF2_step_bot : ∀ (x y z x' : M) (c0 c1 c2 : Fin 3) (h12 : c1 ≠ c2),
  E x L->E y L->E z L →
  RH E F_2 x (e_Q (.pure c0 ⟨a,haQ⟩)).1 →
  RH E F_2 y (e_Q (.pure c1 ⟨a,haQ⟩)).1 →
  RH E F_2 z (e_Q (.pure c2 ⟨a,haQ⟩)).1 →
  (∃ u,IJ E L rL y z u/\IMe E L rL x u x') →
  RH E F_2 x' (e_Q (.pure c0 ⟨a,haQ⟩)).1 := by
  intro x y z x' c0 c1 c2 h12 hxL hyL hzL hFx hFy hFz ⟨u,hj,hm⟩; rcases hhom2.1.2 u hj.1 with ⟨fu,⟨hfuK,hFu⟩,_⟩; rcases hhom2.1.2 x' hm.1 with ⟨fx',⟨hfx'K,hFx'⟩,_⟩; have hFj := hom_j hN.1 hhom2 (nfu_up hN y z) hyL hzL hj hFy hFz hFu
  have hbot_m := spiral_meet_pure_ne (leW := fun a b : {w : M // E w Q}=>RH E R_Q a.1 b.1)
   c1 c2 h12 ⟨a,haQ⟩ ⟨a,haQ⟩
  have hfu_eq : fu = (e_Q .bot).1 := by
   have h1 : RH E R_KQ fu (e_Q .bot).1 := by
    have := hbot_m.2.2 (e_Q.symm ⟨fu,hfuK⟩)
     ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hFj.1).2.2))
     ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hFj.2.1).2.2))
    simpa using (hordQ (e_Q.symm ⟨fu,hfuK⟩) .bot).mpr this
   have h2 : RH E R_KQ (e_Q .bot).1 fu := by
    simpa using (hordQ .bot (e_Q.symm ⟨fu,hfuK⟩)).mpr trivial
   exact hclQ.1.2.2.1 fu (e_Q .bot).1 hfuK (e_Q .bot).2 h1 h2
  rw [hfu_eq] at hFu; have hFm := hom_m hN.1 hhom2 (nfu_up hN x u) hxL hj.1 hm hFx hFu hFx'
  have hfx'_eq : fx' = (e_Q (.pure c0 ⟨a,haQ⟩)).1 := by
   have h1 : RH E R_KQ (e_Q (.pure c0 ⟨a,haQ⟩)).1 fx' := ((hRKQ_op _ _).mp hFm.1).2.2; have h2 : RH E R_KQ fx' (e_Q (.pure c0 ⟨a,haQ⟩)).1 := ((hRKQ_op _ _).mp (hFm.2.2 _ (e_Q _).2 (hclQ_op.1.2.1 _ (e_Q _).2) ((hRKQ_op _ _).mpr ⟨(e_Q _).2,(e_Q .bot).2,(hordQ .bot _).mpr trivial⟩))).2.2; exact hclQ.1.2.2.1 _ _ hfx'K (e_Q _).2 h2 h1
  rw [← hfx'_eq]; exact hFx'
 have h144_on : ∀ (n : ℕ) (hn : n < 144),
  let wi := w144 ⟨n,hn⟩; let hwi : E wi W144 := (hW144 _).mpr ⟨⟨n,hn⟩,rfl⟩
  (∀ tx,RH E dx wi tx->RH E F1 tx (e144 (.pure 0 ⟨wi,hwi⟩)).1/\RH E F_2 tx (e_Q (.pure 0 ⟨a,haQ⟩)).1) ∧
  (∀ ty,RH E dy wi ty->RH E F1 ty (e144 (.pure 1 ⟨wi,hwi⟩)).1/\RH E F_2 ty (e_Q (.pure 1 ⟨a,haQ⟩)).1) ∧
  (∀ tz,RH E dz wi tz->RH E F1 tz (e144 (.pure 2 ⟨wi,hwi⟩)).1/\RH E F_2 tz (e_Q (.pure 2 ⟨a,haQ⟩)).1) := by
  intro n; induction n with
  | zero =>
   intro _
   have hleast0 : ILe E W144 R144 (w144 0) :=
    ⟨hw0_144,fun u hu=>by rcases (hW144 u).mp hu with ⟨j,rfl⟩; exact (hR144_rel _ _).mpr ⟨0,j,rfl,rfl,Nat.zero_le _⟩⟩
   rcases hsp144.2.2.2.1 (w144 0) hleast0 with ⟨ha0,hb0,hc0⟩
   refine ⟨fun tx htx=>by rw [rh_uq hN.1 hsp144.1 htx ha0]; exact ⟨hF1a,hF2a⟩,
    fun ty hty=>by rw [rh_uq hN.1 hsp144.2.1 hty hb0]; exact ⟨hF1b,hF2b⟩,
    fun tz htz=>by rw [rh_uq hN.1 hsp144.2.2.1 htz hc0]; exact ⟨hF1c,hF2c⟩⟩
  | succ m ih =>
   intro hlt; let wm := w144 ⟨m,by omega⟩; let hwm : E wm W144 := (hW144 _).mpr ⟨⟨m,by omega⟩,rfl⟩; let wn := w144 ⟨m + 1,hlt⟩; let hwn : E wn W144 := (hW144 _).mpr ⟨⟨m + 1,hlt⟩,rfl⟩
   have his : IM E W144 R144 wm wn := by
    refine ⟨hwm,hwn,⟨(hR144_rel _ _).mpr ⟨⟨m,by omega⟩,⟨m + 1,hlt⟩,rfl,rfl,by dsimp; omega⟩,
     fun heq=>by have := congrArg Fin.val (hw144_inj heq); dsimp at this; omega⟩,fun u hu hst=>?_⟩
    rcases (hW144 u).mp hu with ⟨j,rfl⟩; rcases (hR144_rel _ _).mp hst.1 with ⟨i1,i2,h1,h2,hle⟩; have hi1 := congrArg Fin.val (hw144_inj h1); have hi2 := congrArg Fin.val (hw144_inj h2); dsimp at hi1 hi2; have hne : m ≠ j.val := fun h=>hst.2 (congrArg w144 (Fin.ext h)); exact (hR144_rel _ _).mpr ⟨⟨m + 1,hlt⟩,j,rfl,rfl,by dsimp; omega⟩
   rcases hsp144.1.2 wm hwm with ⟨xm,⟨hxmL,hxm⟩,_⟩; rcases hsp144.2.1.2 wm hwm with ⟨ym,⟨hymL,hym⟩,_⟩; rcases hsp144.2.2.1.2 wm hwm with ⟨zm,⟨hzmL,hzm⟩,_⟩; rcases ih (by omega) with ⟨ihx,ihy,ihz⟩; rcases ihx xm hxm with ⟨hF1xm,hF2xm⟩; rcases ihy ym hym with ⟨hF1ym,hF2ym⟩; rcases ihz zm hzm with ⟨hF1zm,hF2zm⟩; rcases hsp144.1.2 wn hwn with ⟨xn,⟨_,hxn⟩,_⟩; rcases hsp144.2.1.2 wn hwn with ⟨yn,⟨_,hyn⟩,_⟩; rcases hsp144.2.2.1.2 wn hwn with ⟨zn,⟨_,hzn⟩,_⟩; have hst := hsp144.2.2.2.2.1 wm wn hwm hwn his xm ym zm xn yn zn hxm hym hzm hxn hyn hzn
   have hF1_step : ∀ (c0 c1 c2 : Fin 3),c1 ≠ c2->c0 ≠ c1->c0 ≠ c2 →
    ∀ (x y z x' : M),E x L->E y L->E z L →
    RH E F1 x (e144 (.pure c0 ⟨wm,hwm⟩)).1 →
    RH E F1 y (e144 (.pure c1 ⟨wm,hwm⟩)).1 →
    RH E F1 z (e144 (.pure c2 ⟨wm,hwm⟩)).1 →
    (∃ u,IJ E L rL y z u/\IMe E L rL x u x') →
    RH E F1 x' (e144 (.pure c0 ⟨wn,hwn⟩)).1 := by
    intro c0 c1 c2 h12 h01 h02 x y z x' hxL hyL hzL hFx hFy hFz ⟨u,hj,hm⟩; rcases hhom1.1.2 u hj.1 with ⟨fu,⟨hfuK,hFu⟩,_⟩; rcases hhom1.1.2 x' hm.1 with ⟨fx',⟨hfx'K,hFx'⟩,_⟩; have hFj := hom_j hN.1 hhom1 (nfu_up hN y z) hyL hzL hj hFy hFz hFu; let s : Fin 3->Bool := fun c=>decide (c = c1\/c = c2)
    have hbox := spiral_join_pure_ne (leW := fun a b : {w : M // E w W144}=>RH E R144 a.1 b.1)
     (fun w=>hwo144.1.2.1 w.1 w.2) (fun a b h1 h2=>Subtype.ext (hwo144.1.2.2.1 a.1 b.1 a.2 b.2 h1 h2))
     c1 c2 h12 ⟨wm,hwm⟩
    have hfu_eq : fu = (e144 (.box ⟨wm,hwm⟩ s)).1 := by
     have h1 : RH E R_K144 (e144 (.box ⟨wm,hwm⟩ s)).1 fu := by
      have := hbox.2.2 (e144.symm ⟨fu,hfuK⟩)
       ((hord144 _ _).mp (by simpa using hFj.1)) ((hord144 _ _).mp (by simpa using hFj.2.1))
      simpa using (hord144 (.box ⟨wm,hwm⟩ s) (e144.symm ⟨fu,hfuK⟩)).mpr this
     have h2 : RH E R_K144 fu (e144 (.box ⟨wm,hwm⟩ s)).1 := hFj.2.2 _ (e144 _).2 ((hord144 _ _).mpr hbox.1) ((hord144 _ _).mpr hbox.2.1); exact hcl144.1.2.2.1 _ _ hfuK (e144 _).2 h2 h1
    rw [hfu_eq] at hFu; have hFm := hom_m hN.1 hhom1 (nfu_up hN x u) hxL hj.1 hm hFx hFu hFx'
    have hsc0 : s c0 = false := by simp [s,h01,h02]
    have hm_sp := spiral_meet_pure_box_succ (leW := fun a b : {w : M // E w W144}=>RH E R144 a.1 b.1)
     (fun w=>hwo144.1.2.1 w.1 w.2) (fun a b h1 h2=>Subtype.ext (hwo144.1.2.2.1 a.1 b.1 a.2 b.2 h1 h2))
     (fun a b c h1 h2=>hwo144.1.2.2.2 a.1 b.1 c.1 a.2 b.2 c.2 h1 h2) (fun a b=>hwo144.2.1 a.1 b.1 a.2 b.2)
     c0 ⟨wm,hwm⟩ ⟨wn,hwn⟩ his.2.2.1.1 (fun h=>his.2.2.1.2 (congrArg Subtype.val h))
     (fun w' hle hne=>his.2.2.2 w'.1 w'.2 ⟨hle,fun h=>hne (Subtype.ext h.symm)⟩) s hsc0
    have hfx'_eq : fx' = (e144 (.pure c0 ⟨wn,hwn⟩)).1 := by
     have h1 : RH E R_K144 fx' (e144 (.pure c0 ⟨wn,hwn⟩)).1 := by
      have := hm_sp.2.2 (e144.symm ⟨fx',hfx'K⟩)
       ((hord144 _ _).mp (by simpa using hFm.1)) ((hord144 _ _).mp (by simpa using hFm.2.1))
      simpa using (hord144 (e144.symm ⟨fx',hfx'K⟩) (.pure c0 ⟨wn,hwn⟩)).mpr this
     have h2 : RH E R_K144 (e144 (.pure c0 ⟨wn,hwn⟩)).1 fx' := hFm.2.2 _ (e144 _).2 ((hord144 _ _).mpr hm_sp.1) ((hord144 _ _).mpr hm_sp.2.1); exact hcl144.1.2.2.1 _ _ hfx'K (e144 _).2 h1 h2
    rw [← hfx'_eq]; exact hFx'
   refine ⟨fun tx htx=>by
    rw [rh_uq hN.1 hsp144.1 htx hxn]
    exact ⟨hF1_step 0 1 2 (by decide) (by decide) (by decide) xm ym zm xn hxmL hymL hzmL hF1xm hF1ym hF1zm hst.1,
     hF2_step_bot xm ym zm xn 0 1 2 (by decide) hxmL hymL hzmL hF2xm hF2ym hF2zm hst.1⟩,
    fun ty hty=>by
     rw [rh_uq hN.1 hsp144.2.1 hty hyn]
     exact ⟨hF1_step 1 2 0 (by decide) (by decide) (by decide) ym zm xm yn hymL hzmL hxmL hF1ym hF1zm hF1xm hst.2.1,
      hF2_step_bot ym zm xm yn 1 2 0 (by decide) hymL hzmL hxmL hF2ym hF2zm hF2xm hst.2.1⟩,
    fun tz htz=>by
     rw [rh_uq hN.1 hsp144.2.2.1 htz hzn]
     exact ⟨hF1_step 2 0 1 (by decide) (by decide) (by decide) zm xm ym zn hzmL hxmL hymL hF1zm hF1xm hF1ym hst.2.2,
      hF2_step_bot zm xm ym zn 2 0 1 (by decide) hzmL hxmL hymL hF2zm hF2xm hF2ym hst.2.2⟩⟩
 have hhom2_op : IsCompleteLatticeHom E L R_L_op K_Q R_KQ F_2 := isCompleteLatticeHom_dual hN.1 hRL_op hRKQ_op hhom2
 have hF2_on_Q : ∀ (q : M) (hq : E q Q),
  (∀ tx,RH E ux q tx->RH E F_2 tx (e_Q (.pure 0 ⟨q,hq⟩)).1) ∧
  (∀ ty,RH E uy q ty->RH E F_2 ty (e_Q (.pure 1 ⟨q,hq⟩)).1) ∧
  (∀ tz,RH E uz q tz->RH E F_2 tz (e_Q (.pure 2 ⟨q,hq⟩)).1) := by
  refine hom_se hN.1 (nfu_up hN) hclL_op hclQ hwoQ.1 hwoQ.2.1 e_Q hordQ hhom2_op hspQ ?_ ?_ ?_
  · intro q0 hq0 hleast0; have heq : q0 = a := il_uq hwoQ.1 hleast0 ⟨haQ,fun u hu=>(hRQ a u).mpr ⟨haQ,hu,hleast_a.2 u ((hQ u).mp hu).1⟩⟩; subst heq; exact ⟨hF2a,hF2b,hF2c⟩
  · intro u hu hlim; exact (hQ_no_lim u hu hlim).elim
  · intro hex
    have hP : SP E ![0,3,3,3,3,3,3,3] (fun ρ =>
     (∃ tx y : M,RH E (ρ 1) (ρ 0) tx/\RH E (ρ 5) (ρ 0) y/\¬ RH E (ρ 4) tx y) ∨
     (∃ ty y : M,RH E (ρ 2) (ρ 0) ty/\RH E (ρ 6) (ρ 0) y/\¬ RH E (ρ 4) ty y) ∨
     (∃ tz y : M,RH E (ρ 3) (ρ 0) tz/\RH E (ρ 7) (ρ 0) y/\¬ RH E (ρ 4) tz y)) :=
     SP.or
      (SP.ex 0 (SP.ex 0 (SP.and
       (SP.rh (f2 1) (f2 0) (fs 0) (by decide) (by decide))
       (SP.and (SP.rh (f2 5) (f2 0) 0 (by decide) (by decide))
        (SP.not (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide)))))))
      (SP.or (SP.ex 0 (SP.ex 0 (SP.and
       (SP.rh (f2 2) (f2 0) (fs 0) (by decide) (by decide))
       (SP.and (SP.rh (f2 6) (f2 0) 0 (by decide) (by decide))
        (SP.not (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide)))))))
       (SP.ex 0 (SP.ex 0 (SP.and
        (SP.rh (f2 3) (f2 0) (fs 0) (by decide) (by decide))
        (SP.and (SP.rh (f2 7) (f2 0) 0 (by decide) (by decide))
         (SP.not (SP.rh (f2 4) (fs 0) 0 (by decide) (by decide))))))))
    have hiff : ∀ (w : M) (hw : E w Q),
     ((∃ tx,RH E ux w tx/\¬ RH E F_2 tx (e_Q (.pure 0 ⟨w,hw⟩)).1) ∨ (∃ ty,RH E uy w ty/\¬ RH E F_2 ty (e_Q (.pure 1 ⟨w,hw⟩)).1) ∨ (∃ tz,RH E uz w tz/\¬ RH E F_2 tz (e_Q (.pure 2 ⟨w,hw⟩)).1)) ↔
     ((∃ tx y,RH E ux w tx/\RH E (φQ 0) w y/\¬ RH E F_2 tx y) ∨ (∃ ty y,RH E uy w ty/\RH E (φQ 1) w y/\¬ RH E F_2 ty y) ∨
      (∃ tz y,RH E uz w tz/\RH E (φQ 2) w y/\¬ RH E F_2 tz y)) := by
     intro w hw; have h0 := hpureQ 0 w hw; have h1 := hpureQ 1 w hw; have h2 := hpureQ 2 w hw; constructor
     · rintro (⟨t,ht,hn⟩ | ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩)
       · exact o1 ⟨t,_,ht,h0,hn⟩
       · exact o2 (o1 ⟨t,_,ht,h1,hn⟩)
       · exact o2 (o2 ⟨t,_,ht,h2,hn⟩)
     · rintro (⟨t,y,ht,hy,hn⟩ | ⟨t,y,ht,hy,hn⟩ | ⟨t,y,ht,hy,hn⟩)
       · rw [(h11Q.2.1 0 w hw).unique hy h0] at hn; exact o1 ⟨t,ht,hn⟩
       · rw [(h11Q.2.1 1 w hw).unique hy h1] at hn; exact o2 (o1 ⟨t,ht,hn⟩)
       · rw [(h11Q.2.1 2 w hw).unique hy h2] at hn; exact o2 (o2 ⟨t,ht,hn⟩)
    rcases hex with ⟨w0,hw0,hb0⟩
    rcases nfu_min hN hwoQ hP ![ux,uy,uz,F_2,φQ 0,φQ 1,φQ 2]
     (by dsimp; exact ⟨w0,hw0,(hiff w0 hw0).mp hb0⟩) with
     ⟨w,hw,hm,hleast⟩
    exact ⟨w,hw,(hiff w hw).mpr (by simpa using hm),fun v hv hbv=>hleast v hv (by simpa using (hiff v hv).mp hbv)⟩
 have hF1_on_Q : ∀ q,E q Q →
  (∀ tx,RH E ux q tx->RH E F1 tx (e144 (.pure 0 ⟨w144 0,hw0_144⟩)).1) ∧
  (∀ ty,RH E uy q ty->RH E F1 ty (e144 (.pure 1 ⟨w144 0,hw0_144⟩)).1) ∧
  (∀ tz,RH E uz q tz->RH E F1 tz (e144 (.pure 2 ⟨w144 0,hw0_144⟩)).1) := by
  by_contra hbad; let p0 := (e144 (.pure 0 ⟨w144 0,hw0_144⟩)).1; let p1 := (e144 (.pure 1 ⟨w144 0,hw0_144⟩)).1; let p2 := (e144 (.pure 2 ⟨w144 0,hw0_144⟩)).1
  have hP : SP E ![0,3,3,3,3,0,0,0] (fun ρ =>
   (∃ tx : M,RH E (ρ 1) (ρ 0) tx/\¬ RH E (ρ 4) tx (ρ 5)) ∨
   (∃ ty : M,RH E (ρ 2) (ρ 0) ty/\¬ RH E (ρ 4) ty (ρ 6)) ∨
   (∃ tz : M,RH E (ρ 3) (ρ 0) tz/\¬ RH E (ρ 4) tz (ρ 7))) :=
   SP.or
    (SP.ex 0 (SP.and (SP.rh (fs 1) (fs 0) 0 (by decide) (by decide))
     (SP.not (SP.rh (fs 4) 0 (fs 5) (by decide) (by decide)))))
    (SP.or
     (SP.ex 0 (SP.and (SP.rh (fs 2) (fs 0) 0 (by decide) (by decide))
      (SP.not (SP.rh (fs 4) 0 (fs 6) (by decide) (by decide)))))
     (SP.ex 0 (SP.and (SP.rh (fs 3) (fs 0) 0 (by decide) (by decide))
      (SP.not (SP.rh (fs 4) 0 (fs 7) (by decide) (by decide))))))
  have hne : ∃ q,E q Q ∧
   ((∃ tx,RH E ux q tx/\¬ RH E F1 tx p0) ∨ (∃ ty,RH E uy q ty/\¬ RH E F1 ty p1) ∨
    (∃ tz,RH E uz q tz/\¬ RH E F1 tz p2)) := by
   by_contra hno; apply hbad; intro q hq; exact ⟨fun t ht=>by_contra fun hn=>hno ⟨q,hq,o1 ⟨t,ht,hn⟩⟩, fun t ht=>by_contra fun hn=>hno ⟨q,hq,o2 (o1 ⟨t,ht,hn⟩)⟩, fun t ht=>by_contra fun hn=>hno ⟨q,hq,o2 (o2 ⟨t,ht,hn⟩)⟩⟩
  rcases nfu_min hN hwoQ hP ![ux,uy,uz,F1,p0,p1,p2] (by simpa using hne) with ⟨q,hqQ,hm,hleast⟩
  rcases (by simpa using hm : (∃ tx,RH E ux q tx/\¬ RH E F1 tx p0) ∨
   (∃ ty,RH E uy q ty/\¬ RH E F1 ty p1) ∨
   (∃ tz,RH E uz q tz/\¬ RH E F1 tz p2)) with hcases
  rcases o_tri hwoQ.1 hwoQ.2.1 hqQ with h0 | ⟨v,hvQ,his⟩ | hlim
  · rcases hspQ.2.2.2.1 q h0 with ⟨ha0,hb0,hc0⟩; rcases hcases with ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩
    · rw [rh_uq hN.1 hspQ.1 ht ha0] at hn; exact hn hF1a
    · rw [rh_uq hN.1 hspQ.2.1 ht hb0] at hn; exact hn hF1b
    · rw [rh_uq hN.1 hspQ.2.2.1 ht hc0] at hn; exact hn hF1c
  · have hprev : (∀ tx,RH E ux v tx->RH E F1 tx p0) ∧
     (∀ ty,RH E uy v ty->RH E F1 ty p1) ∧
     (∀ tz,RH E uz v tz->RH E F1 tz p2) := by
     have hnot : ¬ ((∃ tx,RH E ux v tx/\¬ RH E F1 tx p0) ∨ (∃ ty,RH E uy v ty/\¬ RH E F1 ty p1) ∨
      (∃ tz,RH E uz v tz/\¬ RH E F1 tz p2)) := fun hb =>
      his.2.2.1.2 (hwoQ.1.2.2.1 v q hvQ hqQ his.2.2.1.1 (hleast v hvQ (by simpa using hb)))
     exact ⟨fun t ht=>by_contra fun hn=>hnot (o1 ⟨t,ht,hn⟩), fun t ht=>by_contra fun hn=>hnot (o2 (o1 ⟨t,ht,hn⟩)), fun t ht=>by_contra fun hn=>hnot (o2 (o2 ⟨t,ht,hn⟩))⟩
    rcases hspQ.1.2 v hvQ with ⟨xv,⟨hxvL,hxv⟩,_⟩; rcases hspQ.2.1.2 v hvQ with ⟨yv,⟨hyvL,hyv⟩,_⟩; rcases hspQ.2.2.1.2 v hvQ with ⟨zv,⟨hzvL,hzv⟩,_⟩; rcases hspQ.1.2 q hqQ with ⟨xq,⟨_,hxq⟩,_⟩; rcases hspQ.2.1.2 q hqQ with ⟨yq,⟨_,hyq⟩,_⟩; rcases hspQ.2.2.1.2 q hqQ with ⟨zq,⟨_,hzq⟩,_⟩; have hst_op := hspQ.2.2.2.2.1 v q hvQ hqQ his xv yv zv xq yq zq hxv hyv hzv hxq hyq hzq
    have hconv : ∀ x y z x',E x L->E y L->E z L->(∃ u,IJ E L R_L_op y z u/\IMe E L R_L_op x u x') →
     ∃ u,IMe E L rL y z u/\IJ E L rL x u x' := by
     rintro x y z x' hxL hyL hzL ⟨u,hj,hm⟩; refine ⟨u,⟨hj.1,((hRL_op _ _).mp hj.2.1).2.2,((hRL_op _ _).mp hj.2.2.1).2.2, fun w hw h1 h2=>((hRL_op _ _).mp (hj.2.2.2 w hw ((hRL_op _ _).mpr ⟨hyL,hw,h1⟩) ((hRL_op _ _).mpr ⟨hzL,hw,h2⟩))).2.2⟩, ⟨hm.1,((hRL_op _ _).mp hm.2.1).2.2,((hRL_op _ _).mp hm.2.2.1).2.2, fun w hw h1 h2=>((hRL_op _ _).mp (hm.2.2.2 w hw ((hRL_op _ _).mpr ⟨hw,hxL,h1⟩) ((hRL_op _ _).mpr ⟨hw,hj.1,h2⟩))).2.2⟩⟩
    rcases hcases with ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩
    · rw [rh_uq hN.1 hspQ.1 ht hxq] at hn; exact hn (hF1_step_bot xv yv zv xq 0 1 2 (by decide) hxvL hyvL hzvL (hprev.1 xv hxv) (hprev.2.1 yv hyv) (hprev.2.2 zv hzv) (hconv _ _ _ _ hxvL hyvL hzvL hst_op.1))
    · rw [rh_uq hN.1 hspQ.2.1 ht hyq] at hn; exact hn (hF1_step_bot yv zv xv yq 1 2 0 (by decide) hyvL hzvL hxvL (hprev.2.1 yv hyv) (hprev.2.2 zv hzv) (hprev.1 xv hxv) (hconv _ _ _ _ hyvL hzvL hxvL hst_op.2.1))
    · rw [rh_uq hN.1 hspQ.2.2.1 ht hzq] at hn; exact hn (hF1_step_bot zv xv yv zq 2 0 1 (by decide) hzvL hxvL hyvL (hprev.2.2 zv hzv) (hprev.1 xv hxv) (hprev.2.1 yv hyv) (hconv _ _ _ _ hzvL hxvL hyvL hst_op.2.2))
  · exact (hQ_no_lim q hqQ hlim).elim
 have hdi_ex : ∀ i : Fin 144,∃ di : M,E di L/\RH E dx (w144 i) di := fun i=>by
  rcases hsp144.1.2 (w144 i) ((hW144 _).mpr ⟨i,rfl⟩) with ⟨di,⟨hL,hrel⟩,_⟩; exact ⟨di,hL,hrel⟩
 choose d_i hd_iL hd_i_rel using hdi_ex
 have hmk144 : ∀ i : Fin 144,∃ g : M,∀ p : M,E p g ↔ ∃ q t : M,E q Q/\IP E q t p ∧
  ∃ y z m : M,RH E uy q y/\RH E uz q z ∧
   IMe E L rL y z m/\IJ E L rL (d_i i) m t := by
  intro i
  have hP : SP E ![2,1,1,3,3,3,0] (fun ρ =>
   ∃ q t : M,E q (ρ 1)/\IP E q t (ρ 0) ∧
    ∃ y z m : M,RH E (ρ 4) q y/\RH E (ρ 5) q z ∧
     IMe E (ρ 2) (ρ 3) y z m/\IJ E (ρ 2) (ρ 3) (ρ 6) m t) :=
   SP.ex 0 (SP.ex 0 (SP.and
    (SP.ma (fs 0) (f2 1) (by decide))
    (SP.and (SP.ip (fs 0) 0 (f2 0) (by decide) (by decide))
     (SP.ex 0 (SP.ex 0 (SP.ex 0 (SP.and
      (SP.rh (f5 4) (f4 0) (f2 0) (by decide) (by decide))
      (SP.and
       (SP.rh (f5 5) (f4 0) (fs 0) (by decide) (by decide))
       (SP.and
        (SP.ime (f5 2) (f5 3) (f2 0) (fs 0) 0 (by decide) (by decide) (by decide) (by decide))
        (SP.ij (f5 2) (f5 3) (f5 6) 0 (f3 0) (by decide) (by decide) (by decide) (by decide)))))))))))
  rcases hP.cp hN ![Q,L,rL,uy,uz,d_i i] with ⟨g,hg⟩; exact ⟨g,fun p=>by simpa using hg p⟩
 choose ψ hψ using hmk144
 have hψ_rel : ∀ (i : Fin 144) (q t : M),RH E (ψ i) q t ↔ E q Q/\∃ y z m,RH E uy q y/\RH E uz q z ∧
  IMe E L rL y z m/\IJ E L rL (d_i i) m t := by
  intro i q t; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hψ i p).mp hm with ⟨q',t',hq',hp',rest⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact ⟨hq',rest⟩
  · rintro ⟨hq,rest⟩; rcases nfu_pr hN q t with ⟨p,hp⟩; exact ⟨p,hp,(hψ i p).mpr ⟨q,t,hq,hp,rest⟩⟩
 have hψ_tot : ∀ (i : Fin 144) (q : M),E q Q->∃! t,RH E (ψ i) q t := by
  intro i q hq; rcases hspQ.2.1.2 q hq with ⟨y,⟨hyL,hy⟩,_⟩; rcases hspQ.2.2.1.2 q hq with ⟨z,⟨hzL,hz⟩,_⟩; rcases (cl_jm hcl (nfu_up hN y z) hyL hzL).2 with ⟨m,hm⟩; rcases (cl_jm hcl (nfu_up hN (d_i i) m) (hd_iL i) hm.1).1 with ⟨t,ht⟩; refine ⟨t,(hψ_rel i q t).mpr ⟨hq,y,z,m,hy,hz,hm,ht⟩,fun t' ht'=>?_⟩; rcases (hψ_rel i q t').mp ht' with ⟨_,y',z',m',hy',hz',hm',ht''⟩; have := rh_uq hN.1 hspQ.2.1 hy' hy; subst this; have := rh_uq hN.1 hspQ.2.2.1 hz' hz; subst this; have := isMeet_unique hcl.1 hm' hm; subst this; exact isJoin_unique hcl.1 ht'' ht
 have hψ_F1 : ∀ (i : Fin 144) (q t : M),RH E (ψ i) q t →
  RH E F1 t (e144 (.pure 0 ⟨w144 i,(hW144 _).mpr ⟨i,rfl⟩⟩)).1 := by
  intro i q t hrel; rcases (hψ_rel i q t).mp hrel with ⟨hq,y,z,m,hy,hz,hm,hj⟩; have hyL := (rh_cod hN.1 hspQ.2.1 hy).2; have hzL := (rh_cod hN.1 hspQ.2.2.1 hz).2; rcases hhom1.1.2 m hm.1 with ⟨fm,⟨hfmK,hFm⟩,_⟩; rcases hhom1.1.2 t hj.1 with ⟨ft,⟨hftK,hFt⟩,_⟩; have hF1y := (hF1_on_Q q hq).2.1 y hy; have hF1z := (hF1_on_Q q hq).2.2 z hz; have hF1m := hom_m hN.1 hhom1 (nfu_up hN y z) hyL hzL hm hF1y hF1z hFm
  have hbot_m := spiral_meet_pure_ne (leW := fun a b : {w : M // E w W144}=>RH E R144 a.1 b.1)
   1 2 (by decide) ⟨w144 0,hw0_144⟩ ⟨w144 0,hw0_144⟩
  have hfm_eq : fm = (e144 .bot).1 := by
   have h1 : RH E R_K144 fm (e144 .bot).1 := by
    have := hbot_m.2.2 (e144.symm ⟨fm,hfmK⟩)
     ((hord144 _ _).mp (by simpa using hF1m.1)) ((hord144 _ _).mp (by simpa using hF1m.2.1))
    simpa using (hord144 (e144.symm ⟨fm,hfmK⟩) .bot).mpr this
   have h2 : RH E R_K144 (e144 .bot).1 fm := by simpa using (hord144 .bot (e144.symm ⟨fm,hfmK⟩)).mpr trivial
   exact hcl144.1.2.2.1 _ _ hfmK (e144 .bot).2 h1 h2
  rw [hfm_eq] at hFm; have hF1di := ((h144_on i.val i.isLt).1 (d_i i) (hd_i_rel i)).1; have hF1j := hom_j hN.1 hhom1 (nfu_up hN (d_i i) m) (hd_iL i) hm.1 hj hF1di hFm hFt
  have hft_eq : ft = (e144 (.pure 0 ⟨w144 i,(hW144 _).mpr ⟨i,rfl⟩⟩)).1 := by
   have h1 : RH E R_K144 ft _ := hF1j.2.2 _ (e144 _).2 (hcl144.1.2.1 _ (e144 _).2) ((hord144 .bot _).mpr trivial); exact hcl144.1.2.2.1 _ _ hftK (e144 _).2 h1 hF1j.1
  rw [← hft_eq]; exact hFt
 have hψ_F2_inj : ∀ (i_1 i_2 : Fin 144) (q1 q2 t : M),
  RH E (ψ i_1) q1 t->RH E (ψ i_2) q2 t->q1 = q2 := by
  have hF2_val : ∀ (i : Fin 144) (q t : M) (hq : E q Q),RH E (ψ i) q t →
   (∀ q' (hq' : E q' Q),IM E Q R_Q q q'->RH E F_2 t (e_Q (.pure 0 ⟨q',hq'⟩)).1) ∧
   (q = q_max->RH E F_2 t (e_Q .bot).1) := by
   intro i q t hq hrel; rcases (hψ_rel i q t).mp hrel with ⟨_,y,z,m,hy,hz,hm,hj⟩; have hyL := (rh_cod hN.1 hspQ.2.1 hy).2; have hzL := (rh_cod hN.1 hspQ.2.2.1 hz).2; rcases hhom2.1.2 m hm.1 with ⟨fm,⟨hfmK,hFm⟩,_⟩; rcases hhom2.1.2 t hj.1 with ⟨ft,⟨hftK,hFt⟩,_⟩; have hF2y := (hF2_on_Q q hq).2.1 y hy; have hF2z := (hF2_on_Q q hq).2.2 z hz; have hF2m := hom_m hN.1 hhom2 (nfu_up hN y z) hyL hzL hm hF2y hF2z hFm; let s12 : Fin 3->Bool := fun c=>decide (c = 1\/c = 2)
   have hbox := spiral_join_pure_ne (leW := fun a b : {w : M // E w Q}=>RH E R_Q a.1 b.1)
    (fun w=>hwoQ.1.2.1 w.1 w.2) (fun a b h1 h2=>Subtype.ext (hwoQ.1.2.2.1 a.1 b.1 a.2 b.2 h1 h2))
    1 2 (by decide) ⟨q,hq⟩
   have hfm_eq : fm = (e_Q (.box ⟨q,hq⟩ s12)).1 := by
    have h1 : RH E R_KQ (e_Q (.box ⟨q,hq⟩ s12)).1 fm := by
     have := hbox.2.2 (e_Q.symm ⟨fm,hfmK⟩)
      ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hF2m.1).2.2))
      ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hF2m.2.1).2.2))
     simpa using (hordQ (.box ⟨q,hq⟩ s12) (e_Q.symm ⟨fm,hfmK⟩)).mpr this
    have h2 : RH E R_KQ fm (e_Q (.box ⟨q,hq⟩ s12)).1 := ((hRKQ_op _ _).mp (hF2m.2.2 _ (e_Q _).2 ((hRKQ_op _ _).mpr ⟨(e_Q _).2,(e_Q _).2,(hordQ _ _).mpr hbox.1⟩) ((hRKQ_op _ _).mpr ⟨(e_Q _).2,(e_Q _).2,(hordQ _ _).mpr hbox.2.1⟩))).2.2; exact hclQ.1.2.2.1 _ _ hfmK (e_Q _).2 h2 h1
   rw [hfm_eq] at hFm; have hF2di := ((h144_on i.val i.isLt).1 (d_i i) (hd_i_rel i)).2; have hF2j := hom_j hN.1 hhom2 (nfu_up hN (d_i i) m) (hd_iL i) hm.1 hj hF2di hFm hFt
   have hs12_0 : s12 0 = false := by decide
   constructor
   · intro q' hq' his
     have hmeet := spiral_meet_pure_min_box_succ (leW := fun a b : {w : M // E w Q}=>RH E R_Q a.1 b.1)
      (fun w=>hwoQ.1.2.1 w.1 w.2) (fun a b h1 h2=>Subtype.ext (hwoQ.1.2.2.1 a.1 b.1 a.2 b.2 h1 h2))
      (fun a b c h1 h2=>hwoQ.1.2.2.2 a.1 b.1 c.1 a.2 b.2 c.2 h1 h2)
      0 ⟨a,haQ⟩ ⟨q,hq⟩ ⟨q',hq'⟩ (fun u=>(hRQ a u.1).mpr ⟨haQ,u.2,hleast_a.2 u.1 ((hQ u.1).mp u.2).1⟩)
      his.2.2.1.1 (fun h=>his.2.2.1.2 (congrArg Subtype.val h))
      (fun u hle hne=>his.2.2.2 u.1 u.2 ⟨hle,fun h=>hne (Subtype.ext h.symm)⟩) s12 hs12_0
     have hft_eq : ft = (e_Q (.pure 0 ⟨q',hq'⟩)).1 := by
      have h1 : RH E R_KQ ft (e_Q (.pure 0 ⟨q',hq'⟩)).1 := by
       have := hmeet.2.2 (e_Q.symm ⟨ft,hftK⟩)
        ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hF2j.1).2.2))
        ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hF2j.2.1).2.2))
       simpa using (hordQ (e_Q.symm ⟨ft,hftK⟩) (.pure 0 ⟨q',hq'⟩)).mpr this
      have h2 : RH E R_KQ (e_Q (.pure 0 ⟨q',hq'⟩)).1 ft := ((hRKQ_op _ _).mp (hF2j.2.2 _ (e_Q _).2 ((hRKQ_op _ _).mpr ⟨(e_Q _).2,(e_Q _).2,(hordQ _ _).mpr hmeet.1⟩) ((hRKQ_op _ _).mpr ⟨(e_Q _).2,(e_Q _).2,(hordQ _ _).mpr hmeet.2.1⟩))).2.2; exact hclQ.1.2.2.1 _ _ hftK (e_Q _).2 h1 h2
     rw [← hft_eq]; exact hFt
   · intro hqmax
     have hmeet := spiral_meet_pure_min_box_max (leW := fun a b : {w : M // E w Q}=>RH E R_Q a.1 b.1)
      (fun a b h1 h2=>Subtype.ext (hwoQ.1.2.2.1 a.1 b.1 a.2 b.2 h1 h2))
      0 ⟨a,haQ⟩ ⟨q,hq⟩ (fun u=>hqmax ▸ hqmax_ge u.1 u.2) s12 hs12_0
     have hft_eq : ft = (e_Q .bot).1 := by
      have h1 : RH E R_KQ ft (e_Q .bot).1 := by
       have := hmeet.2.2 (e_Q.symm ⟨ft,hftK⟩)
        ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hF2j.1).2.2))
        ((hordQ _ _).mp (by simpa using ((hRKQ_op _ _).mp hF2j.2.1).2.2))
       simpa using (hordQ (e_Q.symm ⟨ft,hftK⟩) .bot).mpr this
      have h2 : RH E R_KQ (e_Q .bot).1 ft := by simpa using (hordQ .bot (e_Q.symm ⟨ft,hftK⟩)).mpr trivial
      exact hclQ.1.2.2.1 _ _ hftK (e_Q .bot).2 h1 h2
     rw [← hft_eq]; exact hFt
  intro i_1 i_2 q1 q2 t h1 h2; have hq1 := ((hψ_rel i_1 q1 t).mp h1).1; have hq2 := ((hψ_rel i_2 q2 t).mp h2).1
  by_cases h1m : q1 = q_max
  · by_cases h2m : q2 = q_max
    · exact h1m.trans h2m.symm
    · rcases hQ_succ q2 hq2 h2m with ⟨q2',_,his2⟩; have hF1 := (hF2_val i_1 q1 t hq1 h1).2 h1m; have hF2 := (hF2_val i_2 q2 t hq2 h2).1 q2' his2.2.1 his2; have hpeq := rh_uq hN.1 hhom2.1 hF1 hF2; have heq : (SE.bot : SE {w : M // E w Q}) = .pure 0 ⟨q2',his2.2.1⟩ := e_Q.injective (Subtype.ext hpeq)
      cases heq
  · by_cases h2m : q2 = q_max
    · rcases hQ_succ q1 hq1 h1m with ⟨q1',_,his1⟩; have hF1 := (hF2_val i_1 q1 t hq1 h1).1 q1' his1.2.1 his1; have hF2 := (hF2_val i_2 q2 t hq2 h2).2 h2m; have hpeq := rh_uq hN.1 hhom2.1 hF1 hF2; have heq : (SE.pure (0 : Fin 3) (⟨q1',his1.2.1⟩ : {w : M // E w Q})) = .bot := e_Q.injective (Subtype.ext hpeq)
      cases heq
    · rcases hQ_succ q1 hq1 h1m with ⟨q1',_,his1⟩; rcases hQ_succ q2 hq2 h2m with ⟨q2',_,his2⟩; have hF1 := (hF2_val i_1 q1 t hq1 h1).1 q1' his1.2.1 his1; have hF2 := (hF2_val i_2 q2 t hq2 h2).1 q2' his2.2.1 his2; have hpeq := rh_uq hN.1 hhom2.1 hF1 hF2
      have heq : (SE.pure (0 : Fin 3) (⟨q1',his1.2.1⟩ : {w : M // E w Q})) =
       SE.pure (0 : Fin 3) (⟨q2',his2.2.1⟩ : {w : M // E w Q}) :=
       e_Q.injective (Subtype.ext hpeq)
      cases heq
      exact is_inj hwoQ his1 his2
 have hψ_disj : ∀ (i_1 i_2 : Fin 144) (q1 q2 t : M),
  RH E (ψ i_1) q1 t->RH E (ψ i_2) q2 t->i_1 = i_2/\q1 = q2 := by
  intro i_1 i_2 q1 q2 t h1 h2; have hpeq := rh_uq hN.1 hhom1.1 (hψ_F1 i_1 q1 t h1) (hψ_F1 i_2 q2 t h2)
  have heq : (SE.pure (0 : Fin 3) (⟨w144 i_1,(hW144 _).mpr ⟨i_1,rfl⟩⟩ : {w : M // E w W144})) =
   SE.pure (0 : Fin 3) (⟨w144 i_2,(hW144 _).mpr ⟨i_2,rfl⟩⟩ : {w : M // E w W144}) :=
   e144.injective (Subtype.ext hpeq)
  have hi : i_1 = i_2 := hw144_inj (by injection heq with _ hsub; exact congrArg Subtype.val hsub); exact ⟨hi,hψ_F2_inj i_1 i_2 q1 q2 t h1 h2⟩
 have hRemP : SP E ![0,1,1,1,3] (fun ρ =>
  E (ρ 0) (ρ 1)/\¬ ∃ j : Fin 12,∃ q : M,E q (ρ 2)/\ISP E (ρ 3) (ρ 4) j.val q (ρ 0)) :=
  SP.and (SP.ma 0 1 (by decide))
   (SP.not (SP.fex fun j=>SP.ex 0 (SP.and
    (SP.ma 0 (fs 2) (by decide))
    (SP.isp (fs 3) (fs 4) 0 (fs 0) j.val (by decide) (by decide) (by decide)))))
 rcases hRemP.cp hN ![Ws,Q,S,rS] with ⟨Rem,hRem0⟩
 have hRem : ∀ x,E x Rem↔E x Ws/\¬ ∃ j : Fin 12,∃ q,E q Q/\ISP E S rS j.val q x :=
  fun x=>by simpa using hRem0 x
 have hfinRem : Finite {x : M // E x Rem} := by
  let f : {x : M // E x Rem}->Option (Fin 11) := fun x =>
   if h : x.1 = b then none
   else some (Classical.choose ((hS_decomp x.1 ((hWstar x.1).mp ((hRem x.1).mp x.2).1 |>.resolve_right h)).resolve_left ((hRem x.1).mp x.2).2))
  refine Finite.of_injective f fun x_1 x_2 heq=>?_; dsimp only [f] at heq
  by_cases h1 : x_1.1 = b <;> by_cases h2 : x_2.1 = b <;> simp only [h1,h2,↓reduceDIte] at heq
  · exact Subtype.ext (h1.trans h2.symm)
  · cases heq
  · cases heq
  · have hj := Option.some.inj heq; have hsp1 := Classical.choose_spec ((hS_decomp x_1.1 ((hWstar x_1.1).mp ((hRem x_1.1).mp x_1.2).1 |>.resolve_right h1)).resolve_left ((hRem x_1.1).mp x_1.2).2); have hsp2 := Classical.choose_spec ((hS_decomp x_2.1 ((hWstar x_2.1).mp ((hRem x_2.1).mp x_2.2).1 |>.resolve_right h2)).resolve_left ((hRem x_2.1).mp x_2.2).2); rw [hj] at hsp1; exact Subtype.ext (sp_inj hwoS hsp1 hsp2)
 haveI : Fintype {x : M // E x Rem} := Fintype.ofFinite _
 let eRem : {x : M // E x Rem} ≃ Fin (Fintype.card {x : M // E x Rem}) := Fintype.equivFin _; let ιQ : ℕ ↪ {q : M // E q Q} := Infinite.natEmbedding {q : M // E q Q}; have hemb_pair : ∀ x : {x : M // E x Rem},∃ p : M,IP E x.1 (ιQ (eRem x).val).1 p := fun x=>nfu_pr hN _ _
 choose prRem hprRem using hemb_pair
 rcases nfu_finset hN (Finset.univ.image prRem) with ⟨embRem,hembRem_f⟩
 have hembRem_rel : ∀ x q,RH E embRem x q ↔
  ∃ hx : E x Rem,q = (ιQ (eRem ⟨x,hx⟩).val).1 := by
  intro x q; constructor
  · rintro ⟨p,hp,hm⟩; rw [hembRem_f,Finset.mem_image] at hm; rcases hm with ⟨x',_,rfl⟩; rcases ip_inj hN.1 hp (hprRem x') with ⟨rfl,rfl⟩; exact ⟨x'.2,rfl⟩
  · rintro ⟨hx,rfl⟩; refine ⟨prRem ⟨x,hx⟩,hprRem ⟨x,hx⟩,?_⟩; rw [hembRem_f,Finset.mem_image]; exact ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩
 have hmk11 : ∀ r : Fin 11,∃ g : M,∀ p : M,E p g ↔ ∃ x y : M,IP E x y p ∧
  ((∃ j : Fin 12,∃ q : M,E q Q/\ISP E S rS j.val q x ∧
   RH E (ψ ⟨13 * r.val + j.val,by omega⟩) q y) ∨
   (E x Rem/\∃ q : M,RH E embRem x q ∧
    RH E (ψ ⟨13 * r.val + 12,by omega⟩) q y)) := by
  intro r; let ψr : Fin 12->M := fun j=>ψ ⟨13 * r.val + j.val,by omega⟩; let τ11 : Fin 19->ℤ := Fin.cons 2 (Fin.cons 1 (Fin.cons 1 (Fin.cons 3 (Fin.cons 1 (Fin.cons 3 (Fin.cons 3 (fun _ : Fin 12=>(3 : ℤ))))))))
  have hP : SP E τ11 (fun ρ =>
   ∃ x y : M,IP E x y (ρ 0) ∧
    ((∃ j : Fin 12,∃ q : M,E q (ρ (fs 0)) ∧ ISP E (ρ (f2 0)) (ρ (f3 0)) j.val q x ∧ RH E (ρ j.succ.succ.succ.succ.succ.succ.succ) q y) ∨ (E x (ρ (f4 0)) ∧ ∃ q : M,RH E (ρ (f5 0)) x q ∧ RH E (ρ (f6 0)) q y))) :=
   SP.ex 0 (SP.ex 0 (SP.and (SP.ip (fs 0) 0 (f2 0) rfl rfl) (SP.or (SP.fex fun j=>SP.ex 0 (SP.and (SP.ma 0 (f4 0) rfl) (SP.and (SP.isp (f5 0) (f6 0) 0 (f2 0) j.val rfl rfl rfl) (SP.rh j.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 0 (fs 0) rfl rfl)))) (SP.and (SP.ma (fs 0) (f6 0) rfl) (SP.ex 0 (SP.and (SP.rh (fs (fs (f6 0))) (f2 0) 0 rfl rfl) (SP.rh (fs (fs (fs (f6 0)))) 0 (fs 0) rfl rfl)))))))
  rcases hP.cp hN (Fin.cons Q (Fin.cons S (Fin.cons rS (Fin.cons Rem (Fin.cons embRem (Fin.cons (ψ ⟨13 * r.val + 12,by omega⟩) ψr)))))) with ⟨g,hg⟩; exact ⟨g,fun p=>by simpa only [cz,cs,ψr] using hg p⟩
 choose φ hφ using hmk11
 have hφ_rel : ∀ (r : Fin 11) (x y : M),RH E (φ r) x y ↔ (∃ j : Fin 12,∃ q,E q Q/\ISP E S rS j.val q x ∧
  RH E (ψ ⟨13 * r.val + j.val,by omega⟩) q y) ∨
  (E x Rem/\∃ q,RH E embRem x q/\RH E (ψ ⟨13 * r.val + 12,by omega⟩) q y) := by
  intro r x y; constructor
  · rintro ⟨p,hp,hm⟩; rcases (hφ r p).mp hm with ⟨x',y',hp',hb⟩; rcases ip_inj hN.1 hp hp' with ⟨rfl,rfl⟩; exact hb
  · intro hb; rcases nfu_pr hN x y with ⟨p,hp⟩; exact ⟨p,hp,(hφ r p).mpr ⟨x,y,hp,hb⟩⟩
 rcases hψ_tot ⟨143,by decide⟩ a haQ with ⟨z0,hz0,_⟩; refine ⟨φ,z0,?_,?_,?_,?_⟩
 · intro r p hp; rcases (hφ r p).mp hp with ⟨x,y,hpxy,⟨j,q,_,hsp,_⟩ | ⟨hxRem,_⟩⟩
   · exact ⟨x,y,(hWstar x).mpr (o1 (sp_mr hsp)),hpxy⟩
   · exact ⟨x,y,((hRem x).mp hxRem).1,hpxy⟩
 · intro r x hxW
   by_cases hcov : ∃ j : Fin 12,∃ q,E q Q/\ISP E S rS j.val q x
   · rcases hcov with ⟨j,q,hq,hsp⟩; rcases hψ_tot ⟨13 * r.val + j.val,by omega⟩ q hq with ⟨y,hy,huniq⟩; refine ⟨y,(hφ_rel r x y).mpr (o1 ⟨j,q,hq,hsp,hy⟩),fun y' hy'=>?_⟩; rcases (hφ_rel r x y').mp hy' with ⟨j',q',hq',hsp',hy'1⟩ | ⟨hxRem,_⟩
     · have hm1 := hmod12_pow j.val j.isLt q x ((hQ q).mp hq).2.1 hsp; have hm2 := hmod12_pow j'.val j'.isLt q' x ((hQ q').mp hq').2.1 hsp'; have hjeq : j' = j := Fin.ext (by have := congrArg Fin.val ((hmod12_tot x (sp_mr hsp)).unique hm2 hm1); dsimp at this; exact this); subst hjeq; have hqeq : q' = q := sp_inj hwoS hsp' hsp; subst hqeq; exact huniq y' hy'1
     · exact (((hRem x).mp hxRem).2 ⟨j,q,hq,hsp⟩).elim
   · have hxRem : E x Rem := (hRem x).mpr ⟨hxW,hcov⟩; let q := (ιQ (eRem ⟨x,hxRem⟩).val).1; have hqQ : E q Q := (ιQ (eRem ⟨x,hxRem⟩).val).2; rcases hψ_tot ⟨13 * r.val + 12,by omega⟩ q hqQ with ⟨y,hy,huniq⟩; refine ⟨y,(hφ_rel r x y).mpr (o2 ⟨hxRem,q,(hembRem_rel x q).mpr ⟨hxRem,rfl⟩,hy⟩),fun y' hy'=>?_⟩; rcases (hφ_rel r x y').mp hy' with ⟨j',q',hq',hsp',_⟩ | ⟨_,q',hq'r,hy'1⟩
     · exact (hcov ⟨j',q',hq',hsp'⟩).elim
     · rcases (hembRem_rel x q').mp hq'r with ⟨_,rfl⟩; exact huniq y' hy'1
 · intro r_1 r_2 x_1 x_2 y h1 h2
   rcases (hφ_rel r_1 x_1 y).mp h1 with ⟨j_1,q1,_,hsp1,h1'⟩ | ⟨hx1,q1,he1,h1'⟩ <;>
   rcases (hφ_rel r_2 x_2 y).mp h2 with ⟨j_2,q2,_,hsp2,h2'⟩ | ⟨hx2,q2,he2,h2'⟩
   · rcases hψ_disj _ _ q1 q2 y h1' h2' with ⟨hi,rfl⟩; have hval := congrArg Fin.val hi; dsimp at hval; have hj1 := j_1.isLt; have hj2 := j_2.isLt; have hr : r_1 = r_2 := Fin.ext (by omega); have hj : j_1 = j_2 := Fin.ext (by rw [hr] at hval; omega); subst hj; exact ⟨hr,sp_uq hwoS.1 hsp1 hsp2⟩
   · rcases hψ_disj _ _ q1 q2 y h1' h2' with ⟨hi,_⟩; have hval := congrArg Fin.val hi; dsimp at hval; have hj1 := j_1.isLt; omega
   · rcases hψ_disj _ _ q1 q2 y h1' h2' with ⟨hi,_⟩; have hval := congrArg Fin.val hi; dsimp at hval; have hj2 := j_2.isLt; omega
   · rcases hψ_disj _ _ q1 q2 y h1' h2' with ⟨hi,rfl⟩; have hval := congrArg Fin.val hi; dsimp at hval; have hr : r_1 = r_2 := Fin.ext (by omega); rcases (hembRem_rel x_1 q1).mp he1 with ⟨hx1',hq1e⟩; rcases (hembRem_rel x_2 q1).mp he2 with ⟨hx2',hq2e⟩; have hinj : (⟨x_1,hx1'⟩ : {x : M // E x Rem}) = ⟨x_2,hx2'⟩ := eRem.injective (Fin.ext (ιQ.injective (Subtype.ext (hq1e.symm.trans hq2e)))); exact ⟨hr,congrArg Subtype.val hinj⟩
 · intro r x hx; rcases (hφ_rel r x z0).mp hx with ⟨j,q,_,_,h1⟩ | ⟨_,q,_,h1⟩
   · rcases hψ_disj _ ⟨143,by decide⟩ q a z0 h1 hz0 with ⟨hi,_⟩; have hval := congrArg Fin.val hi; dsimp at hval; have hj := j.isLt; have hr := r.isLt; omega
   · rcases hψ_disj _ ⟨143,by decide⟩ q a z0 h1 hz0 with ⟨hi,_⟩; have hval := congrArg Fin.val hi; dsimp at hval; have hr := r.isLt; omega
theorem nfu_no_freeCompleteLattice3 {M : Type u} {E : M->M->Prop}
 (hN : IsNFUModel M E) : ¬ HasFreeCompleteLattice3 M E := by
 classical
 rintro ⟨L,rL,a,b,c,hcl,haL,hbL,hcL,hfree⟩
 rcases nfu_SWs hN hcl haL hbL hcL hfree with
  ⟨S,rS,Ws,rWs,_,haS,hb_not_S,hwoS,hleast_a,_,hWstar,hRW_rel,hwoWstar,hno11⟩
 have hTtailP : SP E ![0,1,3] (fun ρ =>
  E (ρ 0) (ρ 1)/\∃ m : M,E m (ρ 1) ∧
   (∀ x : M,E x (ρ 1)->RH E (ρ 2) x m)/\SameBlock E (ρ 1) (ρ 2) (ρ 0) m) :=
  SP.and (SP.ma 0 1 (by decide))
   (SP.ex 0 (SP.and (SP.ma 0 (fs 1) (by decide))
    (SP.and
     (SP.all 0 (SP.imp (SP.ma 0 (f2 1) (by decide))
      (SP.rh (f2 2) 0 (fs 0) (by decide) (by decide))))
     (SP.sameBlock (fs 1) (fs 2) (fs 0) 0 (by decide) (by decide) (by decide)))))
 rcases hTtailP.cp hN ![S,rS] with ⟨T_tail,hTtail0⟩
 have hT_tail : ∀ u,E u T_tail ↔ E u S/\∃ m,E m S/\(∀ x,E x S->RH E rS x m)/\SameBlock E S rS u m :=
  fun u=>by simpa using hTtail0 u
 rcases nfu_sdiff hN S T_tail with ⟨S_lim,hS_lim⟩
 by_cases hne_lim : ∃ u,E u S_lim
 ·
  rcases nfu_11l hN hb_not_S hwoS hWstar hRW_rel hwoWstar T_tail S_lim hT_tail hS_lim hne_lim with
   ⟨φ,z0,h11⟩
  exact hno11 φ z0 h11
 ·
  push Not at hne_lim
  by_cases hfinS : Finite {x : M // E x S}
  ·
   have hfinW : Finite {x : M // E x Ws} := by
    let f : {x : M // E x Ws}->Option {x : M // E x S} := fun x =>
     if h : E x.1 S then some ⟨x.1,h⟩ else none
    refine Finite.of_injective f fun x_1 x_2 heq=>?_; dsimp only [f] at heq
    by_cases h1 : E x_1.1 S <;> by_cases h2 : E x_2.1 S <;> simp only [h1,h2,↓reduceDIte] at heq
    · exact Subtype.ext (congrArg (Subtype.val : {x : M // E x S}->M) (Option.some.inj heq))
    · cases heq
    · cases heq
    · have hb1 := ((hWstar x_1.1).mp x_1.2).resolve_left h1; have hb2 := ((hWstar x_2.1).mp x_2.2).resolve_left h2; exact Subtype.ext (hb1.trans hb2.symm)
   rcases nfu_cpf hN 11 hfinW with ⟨φ,z0,h11⟩; exact hno11 φ z0 h11
  ·
   have haT : E a T_tail := by_contra fun h=>hne_lim a ((hS_lim a).mpr ⟨haS,h⟩); rcases (hT_tail a).mp haT with ⟨_,max_S,hmaxS_mem,hmaxS_ge,ham_sb⟩; have ⟨_,hsb_symm,hsb_trans,_,_,hsb_pred⟩ := nfu_sbp hN hwoS
   have hall_sb : ∀ u,E u S->SameBlock E S rS a u := fun u huS=>by
    have huT : E u T_tail := by_contra fun h=>hne_lim u ((hS_lim u).mpr ⟨huS,h⟩); rcases (hT_tail u).mp huT with ⟨_,m',hm'S,hmax',hum'⟩; have hmeq : m' = max_S := hwoS.1.2.2.1 m' max_S hm'S hmaxS_mem (hmaxS_ge m' hm'S) (hmax' max_S hmaxS_mem); rw [hmeq] at hum'; exact hsb_trans a max_S u ham_sb (hsb_symm u max_S hum')
   have hno_lim : ∀ u,E u S->u ≠ a->∃ p,IM E S rS p u := fun u huS hua=>by
    rcases hsb_pred a u (hall_sb u huS) ⟨hleast_a.2 u huS,fun h=>hua h.symm⟩ with ⟨p,_,his⟩; exact ⟨p,his⟩
   have hhas_succ : ∀ u,E u S->u ≠ max_S->∃ v,IM E S rS u v := fun u huS hum=>by
    have hP : SP E ![0,3,0] (fun ρ=>RS E (ρ 1) (ρ 2) (ρ 0)) :=
     SP.rs 1 2 0 (by decide) (by decide)
    rcases nfu_min hN hwoS hP ![rS,u] (by simpa using ⟨max_S,hmaxS_mem,hmaxS_ge u huS,hum⟩) with
     ⟨v,hvS,hst,hleast⟩
    have hst' : RS E rS u v := by simpa using hst
    exact ⟨v,huS,hvS,hst',fun w hwS hwst=>hleast w hwS (by simpa using hwst)⟩
   rcases nfu_11i hN hcl haL hbL hcL hfree haS hb_not_S hwoS hleast_a
    ⟨hmaxS_mem,hmaxS_ge⟩ hno_lim hhas_succ hWstar hfinS with ⟨φ,z0,h11⟩
   exact hno11 φ z0 h11
end NFUProof
section GPKProof
variable {M : Type u} {E : M->M->Prop}
lemma SP.td {n : ℕ} {τ : Fin n->ℤ} {P : (Fin n->M)->Prop}
 (h : SP E τ P) : DP E P := by
 rcases h with ⟨φ,_,hr⟩; exact ⟨φ,hr⟩
lemma DP.rename {m n : ℕ} (f : Fin m->Fin n) {P : (Fin m->M)->Prop}
 (h : DP E P) : DP E (fun ρ=>P (ρ ∘ f)) := by
 rcases h with ⟨φ,hr⟩; exact ⟨renF f φ,fun ρ=>(r_renF E f φ ρ).trans (hr (ρ ∘ f))⟩
lemma GP.fex {n k : ℕ} {P : Fin k->(Fin n->M)->Prop}
 (hP : ∀ i : Fin k,GP E (P i)) :
 GP E (fun ρ=>∃ i : Fin k,P i ρ) := by
 induction k with
 | zero=>exact GP.bot.congr (fun _=>by simp)
 | succ m ih =>
  refine ((hP 0).or (ih fun j=>hP j.succ)).congr fun ρ=>?_; constructor
  · rintro (h0 | ⟨j,hj⟩); exact ⟨0,h0⟩; exact ⟨j.succ,hj⟩
  · rintro ⟨i,hi⟩; exact Fin.cases (fun h=>o1 h) (fun j h=>o2 ⟨j,h⟩) i hi
lemma GP.fal {n k : ℕ} {P : Fin k->(Fin n->M)->Prop}
 (hP : ∀ i : Fin k,GP E (P i)) :
 GP E (fun ρ=>∀ i : Fin k,P i ρ) := by
 induction k with
 | zero=>exact GP.top.congr (fun _=>by simp)
 | succ m ih =>
  refine ((hP 0).and (ih fun j=>hP j.succ)).congr fun ρ=>?_; constructor
  · rintro ⟨h0,hs⟩ i; exact Fin.cases h0 hs i
  · intro h; exact ⟨h 0,fun j=>h j.succ⟩
lemma gpk_we (hGPK : IsGPKInftyPlusModel M E) :
 ∀ x y : M,(∃ z : M,E z x)->(∀ z : M,E z x↔E z y)->x = y :=
 fun x y _ h=>hGPK.1 x y h
lemma gpk_empty (hGPK : IsGPKInftyPlusModel M E) : ∃ e : M,∀ x : M,¬ E x e := by
 rcases (GP.bot (E := E) (n := 1)).cp hGPK Fin.elim0 with ⟨e,he⟩; exact ⟨e,fun x=>by simpa using (he x).mp⟩
lemma gpk_sg (hGPK : IsGPKInftyPlusModel M E) (a : M) :
 ∃ s : M,∀ x : M,E x s↔x = a :=
 (GP.eq (E := E) (0 : Fin 2) 1).cp hGPK ![a]
lemma gpk_up (hGPK : IsGPKInftyPlusModel M E) (a b : M) :
 ∃ s : M,∀ x : M,E x s↔x = a\/x = b :=
 ((GP.eq (E := E) (0 : Fin 3) 1).or (GP.eq 0 2)).cp hGPK ![a,b]
lemma gpk_pr (hGPK : IsGPKInftyPlusModel M E) (a b : M) : ∃ p : M,IP E a b p := by
 rcases gpk_sg hGPK a with ⟨s,hs⟩; rcases gpk_up hGPK a b with ⟨t,ht⟩; rcases gpk_up hGPK s t with ⟨p,hp⟩; exact ⟨p,s,t,hs,ht,hp⟩
lemma gpk_un (hGPK : IsGPKInftyPlusModel M E) (A B : M) :
 ∃ U : M,∀ x : M,E x U↔E x A\/E x B :=
 ((GP.ma (E := E) (0 : Fin 3) 1).or (GP.ma 0 2)).cp hGPK ![A,B]
lemma gpk_du (hGPK : IsGPKInftyPlusModel M E) (K R : M) :
 ∃ R_op : M,∀ p : M,E p R_op ↔
  ∃ x y : M,E x K/\E y K/\IP E x y p/\RH E R y x := by
 have hP : GP E (fun ρ : Fin 3->M =>
  ∃ x y : M,E x (ρ 1)/\E y (ρ 1)/\IP E x y (ρ 0)/\RH E (ρ 2) y x) :=
  GP.ex (GP.ex ((GP.ma (fs 0) (f2 1)).and ((GP.ma 0 (f2 1)).and ((GP.ip (fs 0) 0 (f2 0)).and (GP.rh (f2 2) 0 (fs 0))))))
 rcases hP.cp hGPK ![K,R] with ⟨R_op,hR⟩; exact ⟨R_op,hR⟩
lemma gpk_5d (hGPK : IsGPKInftyPlusModel M E) :
 ∃ e : Fin 5->M,Function.Injective e := by
 rcases gpk_empty hGPK with ⟨e0,he0⟩; rcases gpk_sg hGPK e0 with ⟨e1,he1⟩; rcases gpk_sg hGPK e1 with ⟨e2,he2⟩; rcases gpk_sg hGPK e2 with ⟨e3,he3⟩; rcases gpk_sg hGPK e3 with ⟨e4,he4⟩; have hsing_inj : ∀ a b sa sb,(∀ z,E z sa↔z = a)->(∀ z,E z sb↔z = b)->sa = sb->a = b := fun a b sa sb ha hb h=>(hb a).mp (h ▸ (ha a).mpr rfl); have hne0 : ∀ a sa,(∀ z,E z sa↔z = a)->e0 ≠ sa := fun a sa hsa h=>he0 a (h ▸ (hsa a).mpr rfl); have h01 : e0 ≠ e1 := hne0 e0 e1 he1; have h02 : e0 ≠ e2 := hne0 e1 e2 he2; have h03 : e0 ≠ e3 := hne0 e2 e3 he3; have h04 : e0 ≠ e4 := hne0 e3 e4 he4; have h12 : e1 ≠ e2 := fun h=>h01 (hsing_inj e0 e1 e1 e2 he1 he2 h); have h13 : e1 ≠ e3 := fun h=>h02 (hsing_inj e0 e2 e1 e3 he1 he3 h); have h14 : e1 ≠ e4 := fun h=>h03 (hsing_inj e0 e3 e1 e4 he1 he4 h)
 have h23 : e2 ≠ e3 := fun h=>h12 (hsing_inj e1 e2 e2 e3 he2 he3 h); have h24 : e2 ≠ e4 := fun h=>h13 (hsing_inj e1 e3 e2 e4 he2 he4 h); have h34 : e3 ≠ e4 := fun h=>h23 (hsing_inj e2 e3 e3 e4 he3 he4 h); refine ⟨![e0,e1,e2,e3,e4],fun i j hij=>?_⟩
 fin_cases i <;> fin_cases j <;> simp at hij ⊢
 all_goals
  first
  | exact (h01 hij).elim | exact (h01 hij.symm).elim
  | exact (h02 hij).elim | exact (h02 hij.symm).elim
  | exact (h03 hij).elim | exact (h03 hij.symm).elim
  | exact (h04 hij).elim | exact (h04 hij.symm).elim
  | exact (h12 hij).elim | exact (h12 hij.symm).elim
  | exact (h13 hij).elim | exact (h13 hij.symm).elim
  | exact (h14 hij).elim | exact (h14 hij.symm).elim
  | exact (h23 hij).elim | exact (h23 hij.symm).elim
  | exact (h24 hij).elim | exact (h24 hij.symm).elim
  | exact (h34 hij).elim | exact (h34 hij.symm).elim
lemma gpk_cl2 (hGPK : IsGPKInftyPlusModel M E) :
 ∃ K R e0 e1 : M,ICL E K R/\E e0 K/\E e1 K/\¬ RH E R e1 e0 := by
 rcases gpk_empty hGPK with ⟨e0,he0⟩; rcases gpk_sg hGPK e0 with ⟨e1,he1⟩; have hne : e0 ≠ e1 := fun h=>he0 e0 (h ▸ (he1 e0).mpr rfl); rcases gpk_up hGPK e0 e1 with ⟨K,hK⟩; rcases gpk_pr hGPK e0 e0 with ⟨p00,hp00⟩; rcases gpk_pr hGPK e0 e1 with ⟨p01,hp01⟩; rcases gpk_pr hGPK e1 e1 with ⟨p11,hp11⟩; rcases gpk_up hGPK p00 p01 with ⟨R0,hR0⟩; rcases gpk_sg hGPK p11 with ⟨sp11,hsp11⟩; rcases gpk_un hGPK R0 sp11 with ⟨R,hR⟩
 have hR' : ∀ p,E p R↔IP E e0 e0 p\/IP E e0 e1 p\/IP E e1 e1 p := by
  intro p; rw [hR,hR0,hsp11]; constructor
  · rintro ((rfl | rfl) | rfl)
    · exact o1 hp00
    · exact o2 (o1 hp01)
    · exact o2 (o2 hp11)
  · rintro (h | h | h)
    · exact o1 (o1 (ip_uq (gpk_we hGPK) h hp00))
    · exact o1 (o2 (ip_uq (gpk_we hGPK) h hp01))
    · exact o2 (ip_uq (gpk_we hGPK) h hp11)
 have ⟨hcl,_,hnot⟩ := cl2_m (gpk_we hGPK) (gpk_pr hGPK) hne hK hR'; exact ⟨K,R,e0,e1,hcl,(hK e0).mpr (o1 rfl),(hK e1).mpr (o2 rfl),hnot⟩
def GWO {M : Type u} (E : M->M->Prop) (W rW : M) : Prop := IWO E W rW ∧
 ∀ u : M,E u W->(∃ v : M,E v W/\RS E rW u v)->∃ u' : M,IM E W rW u u'
lemma DP.igwo {n : ℕ} (w r : Fin n) :
 DP E (fun ρ : Fin n->M=>GWO E (ρ w) (ρ r)) := by
 unfold GWO
 let f2 : Fin 2->Fin n := ![w,r]; have hwo : DP E (fun ρ : Fin n->M=>IWO E (ρ w) (ρ r)) := (SP.iwo (E := E) (τ := ![1,3]) 0 1 rfl).td.rename f2
 have hsucc : DP E (fun ρ : Fin n->M =>
  ∀ u : M,E u (ρ w)->(∃ v : M,E v (ρ w)/\RS E (ρ r) u v) →
   ∃ u' : M,IM E (ρ w) (ρ r) u u') :=
  DP.all (DP.imp (DP.ma 0 w.succ) (DP.imp (DP.ex (DP.and (DP.ma 0 w.succ.succ) ((SP.rs (E := E) (τ := ![3,0,0]) 0 1 2 rfl rfl).td.rename ![r.succ.succ,fs 0,0]))) (DP.ex ((SP.iim (E := E) (τ := ![1,3,0,0]) 0 1 2 3 rfl rfl rfl).td.rename ![w.succ.succ,r.succ.succ,fs 0,0]))))
 exact hwo.and hsucc
lemma gpk_min (hGPK : IsGPKInftyPlusModel M E) {W rW : M}
 (hgwo : GWO E W rW) {n : ℕ} {P : (Fin (n + 1)->M)->Prop}
 (hP : DP E P) (p : Fin n->M)
 (hne : ∃ w : M,E w W/\P (Fin.cons w p)) :
 ∃ m : M,E m W/\P (Fin.cons m p) ∧
  ∀ w : M,E w W->P (Fin.cons w p)->RH E rW m w := by
 have hPW : DP E (fun ρ : Fin (n + 2)->M =>
  E (ρ 0) (ρ 1)/\P (Fin.cons (ρ 0) (fun i=>ρ i.succ.succ))) := by
  refine (DP.ma 0 1).and ?_; let ren : Fin (n + 1)->Fin (n + 2) := Fin.cons 0 (fun i=>i.succ.succ); refine (hP.rename ren).congr fun ρ=>?_
  have : ρ ∘ ren = Fin.cons (ρ 0) (fun i=>ρ i.succ.succ) := by
   funext i; refine Fin.cases rfl (fun _=>rfl) i
  rw [this]
 rcases hPW.closure hGPK (Fin.cons W p) with ⟨c,hc⟩
 have hc' : ∀ x,E x c↔∀ y,(∀ z,E z W->P (Fin.cons z p)->E z y)->E x y := fun x=>by
  rw [hc x]; refine forall_congr' fun y=>imp_congr (forall_congr' fun z=>and_imp) Iff.rfl
 have hcW : IS E c W := fun x hx=>(hc' x).mp hx W fun z hz _=>hz; rcases hne with ⟨w0,hw0W,hw0P⟩; have hw0c : E w0 c := (hc' w0).mpr fun y hy=>hy w0 hw0W hw0P; rcases hgwo.1.2.2 c hcW ⟨w0,hw0c⟩ with ⟨m,hmc,hm_least⟩; have hmW : E m W := hcW m hmc
 have hmP : P (Fin.cons m p) := by
  by_contra hnot; have hm_lt_w0 : RS E rW m w0 := ⟨hm_least w0 hw0c,fun h=>hnot (h ▸ hw0P)⟩; rcases hgwo.2 m hmW ⟨w0,hw0W,hm_lt_w0⟩ with ⟨m',his⟩; have hUP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 3) (ρ 0)) := (GP.ma 0 1).and (GP.rh 2 3 0); rcases hUP.cp hGPK ![W,rW,m'] with ⟨U,hU⟩
  have hsub : ∀ z,E z W->P (Fin.cons z p)->E z U := fun z hzW hzP=>by
   have hzc : E z c := (hc' z).mpr fun y hy=>hy z hzW hzP; have hmz : RS E rW m z := ⟨hm_least z hzc,fun h=>hnot (h ▸ hzP)⟩; exact (hU z).mpr ⟨hzW,his.2.2.2 z hzW hmz⟩
  have hmU : E m U := (hc' m).mp hmc U hsub; exact his.2.2.1.2 (hgwo.1.1.2.2.1 m m' hmW his.2.1 his.2.2.1.1 ((hU m).mp hmU).2)
 exact ⟨m,hmW,hmP,fun w hwW hwP=>hm_least w ((hc' w).mpr fun y hy=>hy w hwW hwP)⟩
private def f8b (i : Fin 8) : Fin 3->Bool := fun c =>
 match c with
 | 0=>decide (i.val % 2 = 1)
 | 1=>decide ((i.val / 2) % 2 = 1)
 | 2=>decide ((i.val / 4) % 2 = 1)
private def bf8 (s : Fin 3->Bool) : Fin 8 :=
 ⟨(if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0),by
  cases s 0 <;> cases s 1 <;> cases s 2 <;> decide⟩
private lemma f8b_b (s : Fin 3->Bool) : f8b (bf8 s) = s := by
 have hs : s = fun c=>match c with | 0=>s 0 | 1=>s 1 | 2=>s 2 := by
  funext c; fin_cases c <;> rfl
 rw [hs]; generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2
 cases b0 <;> cases b1 <;> cases b2 <;> decide
lemma gpk_PW (hGPK : IsGPKInftyPlusModel M E) {W rW : M}
 (hgwo : GWO E W rW) :
 ∃ (K rK : M) (e : SE {w : M // E w W} ≃ {x : M // E x K})
  (np : ℕ) (par : Fin np->M) (Ppure : Fin 3->(Fin (np + 2)->M)->Prop),
  ICL E K rK ∧
  (∀ x y : SE {w : M // E w W}, RH E rK (e x).1 (e y).1 ↔ sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1) x y) ∧
  (∀ c : Fin 3,DP E (Ppure c)) ∧
  (∀ (c : Fin 3) (w : M) (hw : E w W) (x : M),
   Ppure c (Fin.cons w (Fin.cons x par))↔x = (e (.pure c ⟨w,hw⟩)).1) := by
 classical
 have hwe := gpk_we hGPK; rcases gpk_5d hGPK with ⟨tag,htag_inj⟩; let e0 := tag 0; let e1 := tag 1; let e2 := tag 2; let e3 := tag 3; let e4 := tag 4
 have htag4 : ∀ i j : Fin 4,tag i.castSucc = tag j.castSucc->i = j := fun i j h=>by
  have := congrArg Fin.val (htag_inj h); exact Fin.ext this
 rcases gpk_pr hGPK e1 e0 with ⟨topP,htopP⟩
 have hWpP : GP E (fun ρ : Fin 4->M =>
  (∃ w : M,E w (ρ 1)/\IP E (ρ 2) w (ρ 0))\/ρ 0 = ρ 3) :=
  (GP.ex ((GP.ma 0 2).and (GP.ip 3 0 1))).or (GP.eq 0 3)
 rcases hWpP.cp hGPK ![W,e0,topP] with ⟨Wp,hWp0⟩; have hWp : ∀ u,E u Wp↔(∃ w,E w W/\IP E e0 w u)\/u = topP := hWp0
 have hRpP : GP E (fun ρ : Fin 7->M =>
  ∃ u v : M,IP E u v (ρ 0) ∧
   ((∃ w_1 w_2 : M,E w_1 (ρ 1)/\E w_2 (ρ 1)/\RH E (ρ 2) w_1 w_2 ∧ IP E (ρ 3) w_1 u/\IP E (ρ 3) w_2 v) ∨ (E u (ρ 4)/\v = ρ 5))) :=
  GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.ex (GP.ex ((GP.ma 1 5).and ((GP.ma 0 5).and ((GP.rh 6 1 0).and ((GP.ip 7 1 3).and (GP.ip 7 0 2))))))).or ((GP.ma 1 6).and (GP.eq 0 7)))))
 rcases hRpP.cp hGPK ![W,rW,e0,Wp,topP,e0] with ⟨Rp,hRp0⟩
 have hRp_p : ∀ q,E q Rp↔∃ u v,IP E u v q ∧
  ((∃ w_1 w_2,E w_1 W/\E w_2 W/\RH E rW w_1 w_2/\IP E e0 w_1 u/\IP E e0 w_2 v) ∨ (E u Wp/\v = topP)) := hRp0
 have hRp : ∀ u v,RH E Rp u v ↔ (∃ w_1 w_2,E w_1 W/\E w_2 W/\RH E rW w_1 w_2/\IP E e0 w_1 u/\IP E e0 w_2 v) ∨
  (E u Wp/\v = topP) := by
  intro u v; constructor
  · rintro ⟨q,hq,hm⟩; rcases (hRp_p q).mp hm with ⟨u',v',hq',hb⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hb
  · intro hb; rcases gpk_pr hGPK u v with ⟨q,hq⟩; exact ⟨q,hq,(hRp_p q).mpr ⟨u,v,hq,hb⟩⟩
 have hne_top : ∀ w u,IP E e0 w u->u ≠ topP := fun w u hu heq=>by
  have := (ip_inj hwe hu (heq ▸ htopP)).1; exact (by decide : (0 : Fin 5) ≠ 1) (htag_inj this)
 have hpoWp : IPO E Wp Rp := by
  refine ⟨fun q hq=>by
   rcases (hRp_p q).mp hq with ⟨u,v,hq',⟨w_1,w_2,hw1,hw2,_,hu,hv⟩ | ⟨hu,rfl⟩⟩
   · exact ⟨u,v,(hWp u).mpr (o1 ⟨w_1,hw1,hu⟩),(hWp v).mpr (o1 ⟨w_2,hw2,hv⟩),hq'⟩
   · exact ⟨u,v,hu,(hWp v).mpr (o2 rfl),hq'⟩,
   fun u hu=>by
    rcases (hWp u).mp hu with ⟨w,hw,hp⟩ | rfl
    · exact (hRp u u).mpr (o1 ⟨w,w,hw,hw,hgwo.1.1.2.1 w hw,hp,hp⟩)
    · exact (hRp u u).mpr (o2 ⟨hu,rfl⟩),
   fun u v hu hv h1 h2=>by
    rcases (hRp u v).mp h1 with ⟨w_1,w_2,hw1,hw2,hle1,hu1,hv2⟩ | ⟨_,rfl⟩
    · rcases (hRp v u).mp h2 with ⟨w_2',w_1',_,_,hle2,hv2',hu1'⟩ | ⟨_,rfl⟩
      · rcases ip_inj hwe hu1 hu1' with ⟨_,rfl⟩; rcases ip_inj hwe hv2 hv2' with ⟨_,rfl⟩; have := hgwo.1.1.2.2.1 w_1 w_2 hw1 hw2 hle1 hle2; subst this; exact ip_uq hwe hu1 hv2
      · exact (hne_top w_1 u hu1 rfl).elim
    · rcases (hRp v u).mp h2 with ⟨w_1,_,_,_,_,hv1,_⟩ | ⟨_,rfl⟩
      · exact (hne_top w_1 v hv1 rfl).elim
      · rfl,
   fun u v z hu hv hz h1 h2=>by
    rcases (hRp v z).mp h2 with ⟨w_2,w_3,hw2,hw3,h23,hv2,hz3⟩ | ⟨_,rfl⟩
    · rcases (hRp u v).mp h1 with ⟨w_1,w_2',hw1,_,h12,hu1,hv2'⟩ | ⟨_,rfl⟩
      · rcases ip_inj hwe hv2 hv2' with ⟨_,rfl⟩; exact (hRp u z).mpr (o1 ⟨w_1,w_3,hw1,hw3,hgwo.1.1.2.2.2 w_1 w_2 w_3 hw1 hw2 hw3 h12 h23,hu1,hz3⟩)
      · exact (hne_top w_2 v hv2 rfl).elim
    · exact (hRp u z).mpr (o2 ⟨hu,rfl⟩)⟩
 have hpw_ex : ∀ w,∃ pw,IP E e0 w pw := fun w=>gpk_pr hGPK e0 w
 choose pw hpw using hpw_ex
 have hsw_ex : ∀ w,E w W->∃ sw,E sw Wp/\RS E Rp (pw w) sw ∧
  ∀ u,E u Wp->RS E Rp (pw w) u->RH E Rp sw u := by
  intro w hw
  by_cases hgt : ∃ v,E v W/\RS E rW w v
  · rcases hgwo.2 w hw hgt with ⟨w',his⟩; refine ⟨pw w',(hWp _).mpr (o1 ⟨w',his.2.1,hpw w'⟩), ⟨(hRp _ _).mpr (o1 ⟨w,w',hw,his.2.1,his.2.2.1.1,hpw w,hpw w'⟩), fun h=>his.2.2.1.2 (ip_inj hwe (hpw w) (h ▸ hpw w')).2⟩,fun u hu hst=>?_⟩; rcases (hWp u).mp hu with ⟨v,hv,huv⟩ | rfl
    · rcases (hRp _ _).mp hst.1 with ⟨w1,v1,_,_,hle,hp1,hp2⟩ | ⟨_,htop⟩
      · rcases ip_inj hwe (hpw w) hp1 with ⟨_,rfl⟩; rcases ip_inj hwe huv hp2 with ⟨_,rfl⟩; have hwv : w ≠ v := fun h=>hst.2 (ip_uq hwe (hpw w) (h ▸ huv)); exact (hRp _ _).mpr (o1 ⟨w',v,his.2.1,hv,his.2.2.2 v hv ⟨hle,hwv⟩,hpw w',huv⟩)
      · exact (hne_top v u huv htop).elim
    · exact (hRp _ _).mpr (o2 ⟨(hWp _).mpr (o1 ⟨w',his.2.1,hpw w'⟩),rfl⟩)
  · push Not at hgt; refine ⟨topP,(hWp _).mpr (o2 rfl), ⟨(hRp _ _).mpr (o2 ⟨(hWp _).mpr (o1 ⟨w,hw,hpw w⟩),rfl⟩),hne_top w (pw w) (hpw w)⟩, fun u hu hst=>?_⟩; rcases (hWp u).mp hu with ⟨v,hv,huv⟩ | hu_top
    · rcases (hRp _ _).mp hst.1 with ⟨w1,v1,_,_,hle,hp1,hp2⟩ | ⟨_,htop⟩
      · rcases ip_inj hwe (hpw w) hp1 with ⟨_,rfl⟩; rcases ip_inj hwe huv hp2 with ⟨_,rfl⟩; have hwv : w ≠ v := fun h=>hst.2 (ip_uq hwe (hpw w) (h ▸ huv)); exact (hgt v hv ⟨hle,hwv⟩).elim
      · exact (hne_top v u huv htop).elim
    · rw [hu_top]; exact hpoWp.2.1 topP ((hWp _).mpr (o2 rfl))
 let Adj (w v : M) : Prop := E w W/\E v Wp/\∃ p : M,IP E e0 w p/\RH E Rp p v ∧
  ∀ u : M,E u Wp->RH E Rp u p\/RH E Rp v u
 have hAdj_iff : ∀ w v,Adj w v↔E w W/\(v = pw w\/∃ sw,(E sw Wp/\RS E Rp (pw w) sw ∧
  ∀ u,E u Wp->RS E Rp (pw w) u->RH E Rp sw u)/\v = sw) := by
  intro w v; constructor
  · rintro ⟨hw,hv,p,hp,hle,hgap⟩; have hpeq := ip_uq hwe hp (hpw w); subst hpeq
    by_cases hveq : v = pw w
    · exact ⟨hw,o1 hveq⟩
    · refine ⟨hw,o2 ⟨v,⟨hv,⟨hle,fun h=>hveq h.symm⟩,fun u hu hst=>?_⟩,rfl⟩⟩; rcases hgap u hu with h1 | h2
      · exact (hst.2 (hpoWp.2.2.1 (pw w) u ((hWp _).mpr (o1 ⟨w,hw,hpw w⟩)) hu hst.1 h1)).elim
      · exact h2
  · rintro ⟨hw,rfl | ⟨sw,⟨hsw,hst,himm⟩,rfl⟩⟩
    · refine ⟨hw,(hWp _).mpr (o1 ⟨w,hw,hpw w⟩),pw w,hpw w,hpoWp.2.1 _ ((hWp _).mpr (o1 ⟨w,hw,hpw w⟩)),fun u hu=>?_⟩; rcases (hWp u).mp hu with ⟨v,hv,huv⟩ | rfl
      · rcases hgwo.1.2.1 v w hv hw with h | h
        · exact o1 ((hRp _ _).mpr (o1 ⟨v,w,hv,hw,h,huv,hpw w⟩))
        · exact o2 ((hRp _ _).mpr (o1 ⟨w,v,hw,hv,h,hpw w,huv⟩))
      · exact o2 ((hRp _ _).mpr (o2 ⟨(hWp _).mpr (o1 ⟨w,hw,hpw w⟩),rfl⟩))
    · refine ⟨hw,hsw,pw w,hpw w,hst.1,fun u hu=>?_⟩; rcases (hWp u).mp hu with ⟨v,hv,huv⟩ | hu_top
      · rcases hgwo.1.2.1 v w hv hw with h | h
        · exact o1 ((hRp _ _).mpr (o1 ⟨v,w,hv,hw,h,huv,hpw w⟩))
        · by_cases hvw : w = v
          · have hueq : u = pw w := ip_uq hwe huv (hvw ▸ hpw w); rw [hueq]; exact o1 (hpoWp.2.1 _ ((hWp _).mpr (o1 ⟨w,hw,hpw w⟩)))
          · exact o2 (himm u hu ⟨(hRp _ _).mpr (o1 ⟨w,v,hw,hv,h,hpw w,huv⟩), fun heq=>hvw (ip_inj hwe (hpw w) (heq ▸ huv)).2⟩)
      · rw [hu_top]; exact o2 (himm topP ((hWp _).mpr (o2 rfl)) ⟨(hRp _ _).mpr (o2 ⟨(hWp _).mpr (o1 ⟨w,hw,hpw w⟩),rfl⟩),hne_top w _ (hpw w)⟩)
 let IsDownSeg (w D : M) : Prop := E w W/\∃ p : M,IP E e0 w p/\E p D ∧
  (∀ u : M,E u D->RH E Rp u p) ∧
  (∀ u : M,E u Wp->E u D\/RH E Rp p u)
 have hDownSeg_iff : ∀ w D,IsDownSeg w D↔E w W/\∀ u,E u D↔E u Wp/\RH E Rp u (pw w) := by
  intro w D; constructor
  · rintro ⟨hw,p,hp,hpD,hle,hcov⟩; have hpeq := ip_uq hwe hp (hpw w); subst hpeq; refine ⟨hw,fun u=>⟨fun huD=>⟨?_,hle u huD⟩,fun ⟨huWp,hup⟩=>?_⟩⟩
    · rcases hle u huD with ⟨q,hq,hqm⟩; rcases hpoWp.1 q hqm with ⟨u',_,hu'W,_,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,_⟩; exact hu'W
    · rcases hcov u huWp with huD | hpu
      · exact huD
      · have heq := hpoWp.2.2.1 u (pw w) huWp ((hWp _).mpr (o1 ⟨w,hw,hpw w⟩)) hup hpu; exact heq ▸ hpD
  · rintro ⟨hw,hD⟩; refine ⟨hw,pw w,hpw w,(hD _).mpr ⟨(hWp _).mpr (o1 ⟨w,hw,hpw w⟩),hpoWp.2.1 _ ((hWp _).mpr (o1 ⟨w,hw,hpw w⟩))⟩, fun u hu=>((hD u).mp hu).2,fun u hu=>?_⟩; rcases (hWp u).mp hu with ⟨v,hv,huv⟩ | rfl
    · rcases hgwo.1.2.1 v w hv hw with h | h
      · exact o1 ((hD u).mpr ⟨hu,(hRp _ _).mpr (o1 ⟨v,w,hv,hw,h,huv,hpw w⟩)⟩)
      · exact o2 ((hRp _ _).mpr (o1 ⟨w,v,hw,hv,h,hpw w,huv⟩))
    · exact o2 ((hRp _ _).mpr (o2 ⟨(hWp _).mpr (o1 ⟨w,hw,hpw w⟩),rfl⟩))
 have hDw_ex : ∀ w,E w W->∃! D,IsDownSeg w D := by
  intro w hw; have hDP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 0) (ρ 3)) := (GP.ma 0 1).and (GP.rh 2 0 3); rcases hDP.cp hGPK ![Wp,Rp,pw w] with ⟨D,hD0⟩; have hD : ∀ u,E u D↔E u Wp/\RH E Rp u (pw w) := hD0
  exact ⟨D,(hDownSeg_iff w D).mpr ⟨hw,hD⟩,fun D' hD' =>
   hGPK.1 D' D fun u=>((hDownSeg_iff w D').mp hD').2 u |>.trans (hD u).symm⟩
 choose Dw hDw_spec using fun w : {w : M // E w W}=>hDw_ex w.1 w.2
 have hDw_mem : ∀ (w : {w : M // E w W}) (u : M),E u (Dw w)↔E u Wp/\RH E Rp u (pw w.1) := fun w=>((hDownSeg_iff w.1 (Dw w)).mp (hDw_spec w).1).2
 have hDw_sub : ∀ w_1 w_2 : {w : M // E w W},IS E (Dw w_1) (Dw w_2)↔RH E rW w_1.1 w_2.1 := by
  intro w_1 w_2; constructor
  · intro hsub; have h1 : E (pw w_1.1) (Dw w_2) := hsub _ ((hDw_mem w_1 _).mpr ⟨(hWp _).mpr (o1 ⟨w_1.1,w_1.2,hpw w_1.1⟩),hpoWp.2.1 _ ((hWp _).mpr (o1 ⟨w_1.1,w_1.2,hpw w_1.1⟩))⟩); rcases (hRp _ _).mp ((hDw_mem w_2 _).mp h1).2 with ⟨a1,a2,_,_,hle,ha1,ha2⟩ | ⟨_,htop⟩
    · rcases ip_inj hwe (hpw w_1.1) ha1 with ⟨_,rfl⟩; rcases ip_inj hwe (hpw w_2.1) ha2 with ⟨_,rfl⟩; exact hle
    · exact (hne_top w_2.1 _ (hpw w_2.1) htop).elim
  · intro hle u hu; rcases (hDw_mem w_1 u).mp hu with ⟨huW,hup⟩; exact (hDw_mem w_2 u).mpr ⟨huW,hpoWp.2.2.2 u (pw w_1.1) (pw w_2.1) huW ((hWp _).mpr (o1 ⟨w_1.1,w_1.2,hpw w_1.1⟩)) ((hWp _).mpr (o1 ⟨w_2.1,w_2.2,hpw w_2.1⟩)) hup ((hRp _ _).mpr (o1 ⟨w_1.1,w_2.1,w_1.2,w_2.2,hle,hpw w_1.1,hpw w_2.1⟩))⟩
 let IsZSet (w v : M) (s : Fin 3->Bool) (X : M) : Prop := ∃ D : M,IsDownSeg w D ∧
  (∀ p : M,E p X->∃ r u : M,IP E r u p ∧ ((∃ k : Fin 4,r = tag k.castSucc/\E u D) ∨ (∃ c : Fin 3,(if s c then False else r = tag c.succ.castSucc/\u = v)))) ∧
  (∀ k : Fin 4,∀ u : M,E u D->RH E X (tag k.castSucc) u) ∧
  (∀ c : Fin 3,if s c then True else RH E X (tag c.succ.castSucc) v)
 have hZ_iff : ∀ (w : {w : M // E w W}) (v : M) (s : Fin 3->Bool) (X : M),
  IsZSet w.1 v s X ↔ ∀ p : M,E p X↔∃ r u : M,IP E r u p ∧
   ((∃ k : Fin 4,r = tag k.castSucc/\E u (Dw w)) ∨
    (∃ c : Fin 3,if s c then False else r = tag c.succ.castSucc/\u = v)) := by
  intro w v s X; constructor
  · rintro ⟨D,hD,hsub,hsup1,hsup2⟩ p; have hDeq : D = Dw w := (hDw_spec w).2 D hD; subst hDeq; refine ⟨hsub p,?_⟩; rintro ⟨r,u,hpr,⟨k,rfl,huD⟩ | ⟨c,hc⟩⟩
    · rcases hsup1 k u huD with ⟨p',hp',hmp'⟩; exact ip_uq hwe hp' hpr ▸ hmp'
    · cases hsc : s c with
      | true=>rw [hsc] at hc; exact hc.elim
      | false =>
       rw [hsc] at hc; rcases hc with ⟨rfl,rfl⟩; have h2 := hsup2 c; rw [hsc] at h2; rcases h2 with ⟨p',hp',hmp'⟩; exact ip_uq hwe hp' hpr ▸ hmp'
  · intro hX; refine ⟨Dw w,(hDw_spec w).1,fun p hp=>(hX p).mp hp,fun k u huD=>?_,fun c=>?_⟩
    · rcases gpk_pr hGPK (tag k.castSucc) u with ⟨p,hp⟩; exact ⟨p,hp,(hX p).mpr ⟨tag k.castSucc,u,hp,o1 ⟨k,rfl,huD⟩⟩⟩
    · cases hsc : s c with
      | true=>trivial
      | false =>
       rcases gpk_pr hGPK (tag c.succ.castSucc) v with ⟨p,hp⟩; exact ⟨p,hp,(hX p).mpr ⟨tag c.succ.castSucc,v,hp,o2 ⟨c,by simp [hsc]⟩⟩⟩
 have hZ_ex : ∀ (w : {w : M // E w W}) (v : M) (s : Fin 3->Bool),∃! X : M,IsZSet w.1 v s X := by
  intro w v s
  have hsc_gpf : ∀ c : Fin 3,GP E (fun ρ : Fin 9->M =>
   if s c then False else ρ 1 = ρ (⟨c.val + 6,by omega⟩ : Fin 9)/\ρ 0 = ρ 4) := fun c=>by
   cases s c
   · simp only [Bool.false_eq_true,↓reduceIte]; exact (GP.eq 1 ⟨c.val + 6,by omega⟩).and (GP.eq 0 4)
   · simp only [↓reduceIte]; exact GP.bot
  have hZP : GP E (fun ρ : Fin 7->M =>
   ∃ r u : M,IP E r u (ρ 0) ∧
    ((∃ k : Fin 4,r = ρ (⟨k.val + 3,by omega⟩ : Fin 7)/\E u (ρ 1)) ∨
     (∃ c : Fin 3,if s c then False else r = ρ (⟨c.val + 4,by omega⟩ : Fin 7)/\u = ρ 2))) :=
   GP.ex (GP.ex ((GP.ip 1 0 2).and
    ((GP.fex fun k=>(GP.eq 1 ⟨k.val + 5,by omega⟩).and (GP.ma 0 3)).or
     (GP.fex hsc_gpf))))
  rcases hZP.cp hGPK ![Dw w,v,e0,e1,e2,e3] with ⟨X,hX0⟩
  have hX : ∀ p,E p X↔∃ r u,IP E r u p ∧
   ((∃ k : Fin 4,r = tag k.castSucc/\E u (Dw w)) ∨
    (∃ c : Fin 3,if s c then False else r = tag c.succ.castSucc/\u = v)) := by
   intro p; have h0 := hX0 p; refine h0.trans (exists_congr fun r=>exists_congr fun u=>and_congr Iff.rfl (or_congr ?_ ?_))
   · exact exists_congr fun k=>by fin_cases k <;> simp [e0,e1,e2,e3]
   · exact exists_congr fun c=>by fin_cases c <;> cases s _ <;> simp [e1,e2,e3]
  exact ⟨X,(hZ_iff w v s X).mpr hX,fun X' hX' =>
   hGPK.1 X' X fun p=>((hZ_iff w v s X').mp hX' p).trans (hX p).symm⟩
 choose sw hsw_spec using fun w : {w : M // E w W}=>hsw_ex w.1 w.2
 have hsw_uniq : ∀ (w : {w : M // E w W}) (v : M),
  (E v Wp/\RS E Rp (pw w.1) v/\∀ u,E u Wp->RS E Rp (pw w.1) u->RH E Rp v u) →
  v = sw w := fun w v ⟨hv,hst,himm⟩ =>
  hpoWp.2.2.1 v (sw w) hv (hsw_spec w).1 (himm (sw w) (hsw_spec w).1 (hsw_spec w).2.1) ((hsw_spec w).2.2 v hv hst)
 choose Zbox hZbox_spec using fun (w : {w : M // E w W}) (s : Fin 3->Bool)=>hZ_ex w (sw w) s
 have hZ_self : ∀ (w : {w : M // E w W}) (s : Fin 3->Bool) (X : M),
  IsZSet w.1 (pw w.1) s X->X = Zbox w (fun _=>true) := by
  intro w s X hX; apply hGPK.1; intro p
  rw [(hZ_iff w (pw w.1) s X).mp hX,(hZ_iff w (sw w) (fun _=>true) (Zbox w (fun _=>true))).mp (hZbox_spec w _).1]; refine exists_congr fun r=>exists_congr fun u=>and_congr Iff.rfl ?_; constructor
  · rintro (h | ⟨c,hc⟩)
    · exact o1 h
    · cases hsc : s c with
      | true=>rw [hsc] at hc; exact hc.elim
      | false =>
       rw [hsc] at hc; rcases hc with ⟨rfl,rfl⟩; exact o1 ⟨c.succ,rfl,(hDw_mem w _).mpr ⟨(hWp _).mpr (o1 ⟨w.1,w.2,hpw w.1⟩),hpoWp.2.1 _ ((hWp _).mpr (o1 ⟨w.1,w.2,hpw w.1⟩))⟩⟩
  · rintro (h | ⟨c,hc⟩)
    · exact o1 h
    · exact hc.elim
 have hZbox_sub : ∀ (w_1 w_2 : {w : M // E w W}) (s_1 s_2 : Fin 3->Bool),
  IS E (Zbox w_2 s_2) (Zbox w_1 s_1) ↔
   (RH E rW w_2.1 w_1.1/\w_2 ≠ w_1)\/(w_2 = w_1/\∀ c : Fin 3,s_1 c = true->s_2 c = true) := by
  intro w_1 w_2 s_1 s_2; have hZ1 := (hZ_iff w_1 (sw w_1) s_1 (Zbox w_1 s_1)).mp (hZbox_spec w_1 s_1).1; have hZ2 := (hZ_iff w_2 (sw w_2) s_2 (Zbox w_2 s_2)).mp (hZbox_spec w_2 s_2).1; constructor
  · intro hsub; rcases gpk_pr hGPK e0 (pw w_2.1) with ⟨q,hq⟩; have hq2 : E q (Zbox w_2 s_2) := (hZ2 q).mpr ⟨e0,pw w_2.1,hq,o1 ⟨0,rfl, (hDw_mem w_2 _).mpr ⟨(hWp _).mpr (o1 ⟨w_2.1,w_2.2,hpw w_2.1⟩),hpoWp.2.1 _ ((hWp _).mpr (o1 ⟨w_2.1,w_2.2,hpw w_2.1⟩))⟩⟩⟩; rcases (hZ1 q).mp (hsub q hq2) with ⟨r,u,hq',⟨_,_,huD1⟩ | ⟨c,hc⟩⟩
    · rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩
      have hle21 : RH E rW w_2.1 w_1.1 := by
       rcases (hRp _ _).mp ((hDw_mem w_1 _).mp huD1).2 with ⟨a1,a2,_,_,hle,ha1,ha2⟩ | ⟨_,htop⟩
       · rcases ip_inj hwe (hpw w_2.1) ha1 with ⟨_,rfl⟩; rcases ip_inj hwe (hpw w_1.1) ha2 with ⟨_,rfl⟩; exact hle
       · exact (hne_top w_1.1 _ (hpw w_1.1) htop).elim
      by_cases heq : w_2 = w_1
      · subst heq; right; refine ⟨rfl,fun c hc1=>?_⟩; by_contra hc2; have hsc2 : s_2 c = false := Bool.eq_false_iff.mpr hc2; rcases gpk_pr hGPK (tag c.succ.castSucc) (sw w_2) with ⟨qc,hqc⟩; have hqc2 : E qc (Zbox w_2 s_2) := (hZ2 qc).mpr ⟨tag c.succ.castSucc,sw w_2,hqc,o2 ⟨c,by simp [hsc2]⟩⟩; rcases (hZ1 qc).mp (hsub qc hqc2) with ⟨r',u',hqc',⟨_,_,huD⟩ | ⟨c',hc'⟩⟩
        · rcases ip_inj hwe hqc hqc' with ⟨_,rfl⟩; exact (hsw_spec w_2).2.1.2 (hpoWp.2.2.1 (pw w_2.1) (sw w_2) ((hWp _).mpr (o1 ⟨w_2.1,w_2.2,hpw w_2.1⟩)) (hsw_spec w_2).1 (hsw_spec w_2).2.1.1 ((hDw_mem w_2 _).mp huD).2)
        · rcases ip_inj hwe hqc hqc' with ⟨hr',_⟩
          cases hsc' : s_1 c' with
          | true=>rw [hsc'] at hc'; exact hc'.elim
          | false =>
           rw [hsc'] at hc'; have hceq : c = c' := Fin.ext (by have := congrArg Fin.val (htag_inj (hr'.trans hc'.1)); dsimp at this; omega); rw [hceq,hsc'] at hc1; exact Bool.false_ne_true hc1
      · exact o1 ⟨hle21,heq⟩
    · rcases ip_inj hwe hq hq' with ⟨hr,_⟩
      cases hsc : s_1 c with
      | true=>rw [hsc] at hc; exact hc.elim
      | false =>
       rw [hsc] at hc; have := congrArg Fin.val (htag_inj (hr.trans hc.1)); dsimp at this; omega
  · rintro (⟨hle21,hne21⟩ | ⟨rfl,hsub_s⟩) p hp2
    · rcases (hZ2 p).mp hp2 with ⟨r,u,hpr,⟨k,rfl,huD2⟩ | ⟨c,hc⟩⟩
      · exact (hZ1 p).mpr ⟨tag k.castSucc,u,hpr,o1 ⟨k,rfl,(hDw_sub w_2 w_1).mpr hle21 u huD2⟩⟩
      · cases hsc : s_2 c with
        | true=>rw [hsc] at hc; exact hc.elim
        | false =>
         rw [hsc] at hc; rcases hc with ⟨rfl,rfl⟩; have hpw_lt : RS E Rp (pw w_2.1) (pw w_1.1) := ⟨(hRp _ _).mpr (o1 ⟨w_2.1,w_1.1,w_2.2,w_1.2,hle21,hpw w_2.1,hpw w_1.1⟩), fun h=>hne21 (Subtype.ext (ip_inj hwe (hpw w_2.1) (h ▸ hpw w_1.1)).2)⟩; have hsw_le := (hsw_spec w_2).2.2 (pw w_1.1) ((hWp _).mpr (o1 ⟨w_1.1,w_1.2,hpw w_1.1⟩)) hpw_lt; exact (hZ1 p).mpr ⟨tag c.succ.castSucc,sw w_2,hpr,o1 ⟨c.succ,rfl,(hDw_mem w_1 _).mpr ⟨(hsw_spec w_2).1,hsw_le⟩⟩⟩
    · rcases (hZ2 p).mp hp2 with ⟨r,u,hpr,⟨k,rfl,huD⟩ | ⟨c,hc⟩⟩
      · exact (hZ1 p).mpr ⟨tag k.castSucc,u,hpr,o1 ⟨k,rfl,huD⟩⟩
      · cases hsc2 : s_2 c with
        | true=>rw [hsc2] at hc; exact hc.elim
        | false =>
         rw [hsc2] at hc; rcases hc with ⟨rfl,rfl⟩
         have hsc1 : s_1 c = false := by
          cases h1 : s_1 c
          · rfl
          · rw [hsub_s c h1] at hsc2; cases hsc2
         exact (hZ1 p).mpr ⟨tag c.succ.castSucc,sw w_2,hpr,o2 ⟨c,by simp [hsc1]⟩⟩
 have hAdj_gpf : ∀ {n : ℕ} (iW iWp iRp ie0 iw iv : Fin n),
  GP E (fun ρ : Fin n->M =>
   E (ρ iw) (ρ iW)/\E (ρ iv) (ρ iWp) ∧
   ∃ p : M,IP E (ρ ie0) (ρ iw) p/\RH E (ρ iRp) p (ρ iv) ∧
    ∀ u : M,E u (ρ iWp)->RH E (ρ iRp) u p\/RH E (ρ iRp) (ρ iv) u) :=
  fun iW iWp iRp ie0 iw iv =>
   (GP.ma iw iW).and ((GP.ma iv iWp).and (GP.ex ((GP.ip ie0.succ iw.succ 0).and ((GP.rh iRp.succ 0 iv.succ).and (GP.ball iWp.succ ((GP.rh iRp.succ.succ 0 1).or (GP.rh iRp.succ.succ iv.succ.succ 0)))))))
 have hDown_gpf : ∀ {n : ℕ} (iW iWp iRp ie0 iw iD : Fin n),
  GP E (fun ρ : Fin n->M =>
   E (ρ iw) (ρ iW)/\∃ p : M,IP E (ρ ie0) (ρ iw) p/\E p (ρ iD) ∧
    (∀ u : M,E u (ρ iD)->RH E (ρ iRp) u p) ∧
    (∀ u : M,E u (ρ iWp)->E u (ρ iD)\/RH E (ρ iRp) p u)) :=
  fun iW iWp iRp ie0 iw iD =>
   (GP.ma iw iW).and
    (GP.ex ((GP.ip ie0.succ iw.succ 0).and ((GP.ma 0 iD.succ).and ((GP.ball iD.succ (GP.rh iRp.succ.succ 0 1)).and (GP.ball iWp.succ ((GP.ma 0 iD.succ.succ).or (GP.rh iRp.succ.succ 1 0)))))))
 have hZSet_gpf : ∀ {n : ℕ} (iW iWp iRp : Fin n) (it : Fin 4->Fin n) (iw iv iX : Fin n) (s : Fin 3->Bool),
  GP E (fun ρ : Fin n->M =>
   ∃ D : M,(E (ρ iw) (ρ iW)/\∃ p : M,IP E (ρ (it 0)) (ρ iw) p/\E p D ∧ (∀ u : M,E u D->RH E (ρ iRp) u p) ∧ (∀ u : M,E u (ρ iWp)->E u D\/RH E (ρ iRp) p u)) ∧
    (∀ p : M,E p (ρ iX)->∃ r u : M,IP E r u p ∧ ((∃ k : Fin 4,r = ρ (it k)/\E u D) ∨ (∃ c : Fin 3,if s c then False else r = ρ (it c.succ)/\u = ρ iv))) ∧
    (∀ k : Fin 4,∀ u : M,E u D->RH E (ρ iX) (ρ (it k)) u) ∧
    (∀ c : Fin 3,if s c then True else RH E (ρ iX) (ρ (it c.succ)) (ρ iv))) :=
  fun {n} iW iWp iRp it iw iv iX s=>by
   have hsc1 : ∀ c : Fin 3,GP E (fun ρ : Fin (n + 4)->M =>
    if s c then False else ρ 1 = ρ (it c.succ).succ.succ.succ.succ/\ρ 0 = ρ iv.succ.succ.succ.succ) := fun c=>by
    cases s c
    · simp only [Bool.false_eq_true,↓reduceIte]; exact (GP.eq 1 (it c.succ).succ.succ.succ.succ).and (GP.eq 0 iv.succ.succ.succ.succ)
    · simp only [↓reduceIte]; exact GP.bot
   have hsc2 : ∀ c : Fin 3,GP E (fun ρ : Fin (n + 1)->M =>
    if s c then True else RH E (ρ iX.succ) (ρ (it c.succ).succ) (ρ iv.succ)) := fun c=>by
    cases s c
    · simp only [Bool.false_eq_true,↓reduceIte]; exact GP.rh iX.succ (it c.succ).succ iv.succ
    · simp only [↓reduceIte]; exact GP.top
   exact GP.ex ((hDown_gpf iW.succ iWp.succ iRp.succ (it 0).succ iw.succ 0).and ((GP.ball iX.succ (GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.fex fun k=>(GP.eq 1 (it k).succ.succ.succ.succ).and (GP.ma 0 3)).or (GP.fex hsc1)))))).and ((GP.fal fun k=>GP.ball 0 (GP.rh iX.succ.succ (it k).succ.succ 0)).and (GP.fal hsc2))))
 rcases gpk_pr hGPK e0 e0 with ⟨botP,hbotP⟩; let itK : Fin 4->Fin 10 := ![4,5,6,7]
 have hKP : GP E (fun ρ : Fin 10->M =>
  ρ 0 = ρ 9 ∨
  (∃ c : Fin 3,∃ w D : M, (E w (ρ 1)/\∃ p : M,IP E (ρ (itK 0)) w p/\E p D ∧ (∀ u : M,E u D->RH E (ρ 3) u p) ∧ (∀ u : M,E u (ρ 2)->E u D\/RH E (ρ 3) p u)) ∧ IP E (ρ (itK c.succ)) D (ρ 0)) ∨
  (∃ w v X : M, (E w (ρ 1)/\E v (ρ 2)/\∃ p : M,IP E (ρ (itK 0)) w p/\RH E (ρ 3) p v ∧ ∀ u : M,E u (ρ 2)->RH E (ρ 3) u p\/RH E (ρ 3) v u) ∧ (∃ i : Fin 8,∃ D : M, (E w (ρ 1)/\∃ p : M,IP E (ρ (itK 0)) w p/\E p D ∧ (∀ u : M,E u D->RH E (ρ 3) u p) ∧ (∀ u : M,E u (ρ 2)->E u D\/RH E (ρ 3) p u)) ∧ (∀ p : M,E p X->∃ r u : M,IP E r u p ∧ ((∃ k : Fin 4,r = ρ (itK k)/\E u D) ∨ (∃ c : Fin 3,if f8b i c then False else r = ρ (itK c.succ)/\u = v))) ∧ (∀ k : Fin 4,∀ u : M,E u D->RH E X (ρ (itK k)) u) ∧ (∀ c : Fin 3,if f8b i c then True else RH E X (ρ (itK c.succ)) v)) ∧ IP E (ρ 8) X (ρ 0))) :=
  (GP.eq 0 9).or
   ((GP.fex fun c=>GP.ex (GP.ex ((hDown_gpf 3 4 5 (itK 0).succ.succ 1 0).and (GP.ip (itK c.succ).succ.succ 0 2)))).or (GP.ex (GP.ex (GP.ex ((hAdj_gpf 4 5 6 (itK 0).succ.succ.succ 2 1).and ((GP.fex fun i=>hZSet_gpf 4 5 6 (fun k=>(itK k).succ.succ.succ) 2 1 0 (f8b i)).and (GP.ip 11 0 3)))))))
 rcases hKP.cp hGPK ![W,Wp,Rp,e0,e1,e2,e3,e4,botP] with ⟨K,hK0⟩
 have hK : ∀ x,E x K ↔ x = botP ∨
  (∃ c : Fin 3,∃ w D,IsDownSeg w D/\IP E (tag c.succ.castSucc) D x) ∨
  (∃ w v X,Adj w v/\(∃ i : Fin 8,IsZSet w v (f8b i) X)/\IP E e4 X x) := by
  intro x; have h0 := hK0 x; refine h0.trans (or_congr Iff.rfl (or_congr ?_ ?_))
  · exact exists_congr fun c=>exists_congr fun w=>exists_congr fun D=>by
     fin_cases c <;> simp [IsDownSeg,itK,e0,e1,e2,e3]
  · exact exists_congr fun w=>exists_congr fun v=>exists_congr fun X=>by
     refine and_congr (by simp [Adj,itK,e0]) (and_congr (exists_congr fun i=>?_) (by simp [e4])); refine exists_congr fun D=>and_congr (by simp [IsDownSeg,itK,e0]) (and_congr ?_ (and_congr ?_ ?_))
     · refine forall_congr' fun p=>imp_congr Iff.rfl (exists_congr fun r=>exists_congr fun u=>and_congr Iff.rfl (or_congr ?_ ?_))
       · exact exists_congr fun k=>by fin_cases k <;> simp [itK,e0,e1,e2,e3]
       · exact exists_congr fun c=>by fin_cases c <;> cases f8b i _ <;> simp [itK,e1,e2,e3]
     · exact forall_congr' fun k=>by fin_cases k <;> simp [itK,e0,e1,e2,e3]
     · exact forall_congr' fun c=>by fin_cases c <;> cases f8b i _ <;> simp [itK,e1,e2,e3]
 let itR : Fin 4->Fin 11 := ![4,5,6,7]
 have hRKP : GP E (fun ρ : Fin 11->M =>
  ∃ x y : M,IP E x y (ρ 0)/\E x (ρ 10)/\E y (ρ 10) ∧
   (x = ρ 9 ∨ (∃ c : Fin 3,∃ D_1 D_2 : M,IP E (ρ (itR c.succ)) D_1 x/\IP E (ρ (itR c.succ)) D_2 y/\IS E D_2 D_1) ∨ (∃ c : Fin 3,∃ w D v Z X : M, IP E (ρ (itR c.succ)) D x/\IP E (ρ 8) X y ∧ (E w (ρ 1)/\∃ p : M,IP E (ρ (itR 0)) w p/\E p D ∧ (∀ u : M,E u D->RH E (ρ 3) u p) ∧ (∀ u : M,E u (ρ 2)->E u D\/RH E (ρ 3) p u)) ∧ (E w (ρ 1)/\E v (ρ 2)/\∃ p : M,IP E (ρ (itR 0)) w p/\RH E (ρ 3) p v ∧ ∀ u : M,E u (ρ 2)->RH E (ρ 3) u p\/RH E (ρ 3) v u) ∧ (∃ D' : M,(E w (ρ 1)/\∃ p : M,IP E (ρ (itR 0)) w p/\E p D' ∧ (∀ u : M,E u D'->RH E (ρ 3) u p) ∧ (∀ u : M,E u (ρ 2)->E u D'\/RH E (ρ 3) p u)) ∧
    (∀ p : M,E p Z->∃ r u : M,IP E r u p ∧ ((∃ k : Fin 4,r = ρ (itR k)/\E u D') ∨ (∃ c' : Fin 3,if decide (c' = c) then False else r = ρ (itR c'.succ)/\u = v))) ∧
    (∀ k : Fin 4,∀ u : M,E u D'->RH E Z (ρ (itR k)) u) ∧
    (∀ c' : Fin 3,if decide (c' = c) then True else RH E Z (ρ (itR c'.succ)) v)) ∧
    IS E X Z) ∨
    (∃ X Y : M,IP E (ρ 8) Y x/\IP E (ρ 8) X y/\IS E X Y))) :=
  GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.ma 1 12).and ((GP.ma 0 12).and ((GP.eq 1 11).or ((GP.fex fun c=>GP.ex (GP.ex ((GP.ip (itR c.succ).succ.succ.succ.succ 1 3).and ((GP.ip (itR c.succ).succ.succ.succ.succ 0 2).and (GP.isSubset 0 1))))).or ((GP.fex fun c=>GP.ex (GP.ex (GP.ex (GP.ex (GP.ex ((GP.ip (itR c.succ).succ.succ.succ.succ.succ.succ.succ 3 6).and ((GP.ip 15 0 5).and ((hDown_gpf 8 9 10 (itR 0).succ.succ.succ.succ.succ.succ.succ 4 3).and ((hAdj_gpf 8 9 10 (itR 0).succ.succ.succ.succ.succ.succ.succ 4 2).and
   ((hZSet_gpf 8 9 10 (fun k=>(itR k).succ.succ.succ.succ.succ.succ.succ) 4 2 1 (fun c'=>decide (c' = c))).and (GP.isSubset 0 1))))))))))).or
   (GP.ex (GP.ex ((GP.ip 12 0 3).and ((GP.ip 12 1 2).and (GP.isSubset 1 0))))))))))))
 rcases hRKP.cp hGPK ![W,Wp,Rp,e0,e1,e2,e3,e4,botP,K] with ⟨rK,hRK0⟩
 have hRK_p : ∀ q,E q rK↔∃ x y,IP E x y q/\E x K/\E y K ∧
  (x = botP ∨ (∃ c : Fin 3,∃ D_1 D_2,IP E (tag c.succ.castSucc) D_1 x/\IP E (tag c.succ.castSucc) D_2 y/\IS E D_2 D_1) ∨ (∃ c : Fin 3,∃ w D v Z X,IP E (tag c.succ.castSucc) D x/\IP E e4 X y ∧ IsDownSeg w D/\Adj w v/\IsZSet w v (fun c'=>decide (c' = c)) Z/\IS E X Z) ∨
   (∃ X Y,IP E e4 Y x/\IP E e4 X y/\IS E X Y)) := by
  intro q
  refine (hRK0 q).trans (exists_congr fun x=>exists_congr fun y =>
   and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_))))))
  · exact exists_congr fun c=>by fin_cases c <;> simp [itR,e1,e2,e3]
  · exact exists_congr fun c=>exists_congr fun w=>exists_congr fun D=>exists_congr fun v =>
     exists_congr fun Z=>exists_congr fun X=>by
     refine and_congr (by fin_cases c <;> simp [itR,e1,e2,e3]) (and_congr (by simp [e4])
      (and_congr (by simp [IsDownSeg,itR,e0]) (and_congr (by simp [Adj,itR,e0]) (and_congr ?_ Iff.rfl))))
     refine exists_congr fun D'=>and_congr (by simp [IsDownSeg,itR,e0]) (and_congr ?_ (and_congr ?_ ?_))
     · refine forall_congr' fun p=>imp_congr Iff.rfl (exists_congr fun r=>exists_congr fun u=>and_congr Iff.rfl (or_congr ?_ ?_))
       · exact exists_congr fun k=>by fin_cases k <;> simp [itR,e0,e1,e2,e3]
       · exact exists_congr fun c'=>by fin_cases c <;> fin_cases c' <;> simp [itR,e1,e2,e3]
     · exact forall_congr' fun k=>by fin_cases k <;> simp [itR,e0,e1,e2,e3]
     · exact forall_congr' fun c'=>by fin_cases c <;> fin_cases c' <;> simp [itR,e1,e2,e3]
  · simp [e4]
 have hRK : ∀ x y,RH E rK x y↔E x K/\E y K ∧
  (x = botP ∨ (∃ c : Fin 3,∃ D_1 D_2,IP E (tag c.succ.castSucc) D_1 x/\IP E (tag c.succ.castSucc) D_2 y/\IS E D_2 D_1) ∨ (∃ c : Fin 3,∃ w D v Z X,IP E (tag c.succ.castSucc) D x/\IP E e4 X y ∧ IsDownSeg w D/\Adj w v/\IsZSet w v (fun c'=>decide (c' = c)) Z/\IS E X Z) ∨
   (∃ X Y,IP E e4 Y x/\IP E e4 X y/\IS E X Y)) := by
  intro x y; constructor
  · rintro ⟨q,hq,hm⟩; rcases (hRK_p q).mp hm with ⟨x',y',hq',hb⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hb
  · intro hb; rcases gpk_pr hGPK x y with ⟨q,hq⟩; exact ⟨q,hq,(hRK_p q).mpr ⟨x,y,hq,hb⟩⟩
 choose pureP hpureP using fun (c : Fin 3) (w : {w : M // E w W})=>gpk_pr hGPK (tag c.succ.castSucc) (Dw w)
 choose boxP hboxP using fun (w : {w : M // E w W}) (s : Fin 3->Bool)=>gpk_pr hGPK e4 (Zbox w s)
 let toFun : SE {w : M // E w W}->{x : M // E x K}
  | .bot=>⟨botP,(hK botP).mpr (o1 rfl)⟩
  | .pure c w=>⟨pureP c w,(hK _).mpr (o2 (o1 ⟨c,w.1,Dw w,(hDw_spec w).1,hpureP c w⟩))⟩
  | .box w s=>⟨boxP w s,(hK _).mpr (o2 (o2 ⟨w.1,sw w,Zbox w s, (hAdj_iff w.1 (sw w)).mpr ⟨w.2,o2 ⟨sw w,hsw_spec w,rfl⟩⟩,
   ⟨bf8 s,by rw [f8b_b]; exact (hZbox_spec w s).1⟩,hboxP w s⟩))⟩
 have htoFun_inj : Function.Injective toFun := by
  intro a b hab; have hval := congrArg Subtype.val hab
  cases a with
  | bot =>
   cases b with
   | bot=>rfl
   | pure c w =>
    dsimp only [toFun] at hval; have := congrArg Fin.val (htag_inj (ip_inj hwe hbotP (hval ▸ hpureP c w)).1); dsimp at this; omega
   | box w s =>
    dsimp only [toFun] at hval; have := congrArg Fin.val (htag_inj (ip_inj hwe hbotP (hval ▸ hboxP w s)).1); dsimp at this; omega
  | pure c_1 w_1 =>
   cases b with
   | bot =>
    dsimp only [toFun] at hval; have := congrArg Fin.val (htag_inj (ip_inj hwe (hpureP c_1 w_1) (hval ▸ hbotP)).1); dsimp at this; omega
   | pure c_2 w_2 =>
    dsimp only [toFun] at hval; rcases ip_inj hwe (hpureP c_1 w_1) (hval ▸ hpureP c_2 w_2) with ⟨hc,hD⟩; have hceq : c_1 = c_2 := Fin.ext (by have := congrArg Fin.val (htag_inj hc); dsimp at this; omega); have hweq : w_1 = w_2 := Subtype.ext (hgwo.1.1.2.2.1 w_1.1 w_2.1 w_1.2 w_2.2 ((hDw_sub w_1 w_2).mp (fun u hu=>hD ▸ hu)) ((hDw_sub w_2 w_1).mp (fun u hu=>hD.symm ▸ hu))); rw [hceq,hweq]
   | box w_2 s_2 =>
    dsimp only [toFun] at hval; have := congrArg Fin.val (htag_inj (ip_inj hwe (hpureP c_1 w_1) (hval ▸ hboxP w_2 s_2)).1); dsimp at this; omega
  | box w_1 s_1 =>
   cases b with
   | bot =>
    dsimp only [toFun] at hval; have := congrArg Fin.val (htag_inj (ip_inj hwe (hboxP w_1 s_1) (hval ▸ hbotP)).1); dsimp at this; omega
   | pure c_2 w_2 =>
    dsimp only [toFun] at hval; have := congrArg Fin.val (htag_inj (ip_inj hwe (hboxP w_1 s_1) (hval ▸ hpureP c_2 w_2)).1); dsimp at this; omega
   | box w_2 s_2 =>
    dsimp only [toFun] at hval; have hZeq : Zbox w_1 s_1 = Zbox w_2 s_2 := (ip_inj hwe (hboxP w_1 s_1) (hval ▸ hboxP w_2 s_2)).2; have h12 := (hZbox_sub w_2 w_1 s_2 s_1).mp (fun p hp=>hZeq ▸ hp); have h21 := (hZbox_sub w_1 w_2 s_1 s_2).mp (fun p hp=>hZeq.symm ▸ hp); rcases h12 with ⟨hle1,hne1⟩ | ⟨rfl,hs1⟩
    · rcases h21 with ⟨hle2,_⟩ | ⟨rfl,_⟩
      · exact (hne1 (Subtype.ext (hgwo.1.1.2.2.1 w_1.1 w_2.1 w_1.2 w_2.2 hle1 hle2))).elim
      · exact (hne1 rfl).elim
    · rcases h21 with ⟨_,hne2⟩ | ⟨_,hs2⟩
      · exact (hne2 rfl).elim
      · congr 1; funext c
        cases h1 : s_1 c <;> cases h2 : s_2 c
        · rfl
        · rw [hs1 c h2] at h1; cases h1
        · rw [hs2 c h1] at h2; cases h2
        · rfl
 have htoFun_surj : Function.Surjective toFun := by
  rintro ⟨x,hxK⟩; rcases (hK x).mp hxK with rfl | ⟨c,w,D,hD,hpx⟩ | ⟨w,v,X,hadj,⟨i,hX⟩,hpx⟩
  · exact ⟨.bot,Subtype.ext rfl⟩
  · have hw := hD.1; have hDeq : D = Dw ⟨w,hw⟩ := (hDw_spec ⟨w,hw⟩).2 D hD; exact ⟨.pure c ⟨w,hw⟩,Subtype.ext (ip_uq hwe (hDeq ▸ hpureP c ⟨w,hw⟩) hpx)⟩
  · rcases (hAdj_iff w v).mp hadj with ⟨hw,rfl | ⟨sw',hsw',hv_eq⟩⟩
    · have hXeq := hZ_self ⟨w,hw⟩ (f8b i) X hX; exact ⟨.box ⟨w,hw⟩ (fun _=>true),Subtype.ext (ip_uq hwe (hXeq ▸ hboxP ⟨w,hw⟩ _) hpx)⟩
    · have hveq := hsw_uniq ⟨w,hw⟩ v (hv_eq ▸ hsw'); rw [hveq] at hX; have hXeq := (hZbox_spec ⟨w,hw⟩ (f8b i)).2 X hX; exact ⟨.box ⟨w,hw⟩ (f8b i),Subtype.ext (ip_uq hwe (hXeq ▸ hboxP ⟨w,hw⟩ _) hpx)⟩
 let e : SE {w : M // E w W} ≃ {x : M // E x K} := Equiv.ofBijective toFun ⟨htoFun_inj,htoFun_surj⟩
 have hord : ∀ x y : SE {w : M // E w W},
  RH E rK (e x).1 (e y).1 ↔
   sLe (fun a b : {w : M // E w W}=>RH E rW a.1 b.1) x y := by
  intro x y; rw [hRK]; have hxK := (e x).2; have hyK := (e y).2; simp only [hxK,hyK,true_and]
  cases x with
  | bot=>exact ⟨fun _=>trivial,fun _=>o1 rfl⟩
  | pure c_1 w_1 =>
   cases y with
   | bot =>
    simp only [e,toFun,sLe,iff_false]; dsimp; rintro (h | ⟨c,D1,D2,_,hp2,_⟩ | ⟨c,w,D,v,Z,X,_,hp2,_⟩ | ⟨X,Y,hp1,_,_⟩)
    · have := congrArg Fin.val (htag_inj (ip_inj hwe (hpureP c_1 w_1) (h ▸ hbotP)).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 hbotP).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 hbotP).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hpureP c_1 w_1)).1); dsimp at this; omega
   | pure c_2 w_2 =>
    simp only [e,toFun,sLe]; dsimp; constructor
    · rintro (h | ⟨c,D1,D2,hp1,hp2,hsub⟩ | ⟨c,w,D,v,Z,X,_,hp2,_⟩ | ⟨X,Y,hp1,_,_⟩)
      · have := congrArg Fin.val (htag_inj (ip_inj hwe (hpureP c_1 w_1) (h ▸ hbotP)).1); dsimp at this; omega
      · rcases ip_inj hwe hp1 (hpureP c_1 w_1) with ⟨hc1,rfl⟩; rcases ip_inj hwe hp2 (hpureP c_2 w_2) with ⟨hc2,rfl⟩
        exact ⟨Fin.ext (by have := congrArg Fin.val (htag_inj (hc1.symm.trans hc2)); dsimp at this; omega),
         (hDw_sub w_2 w_1).mp hsub⟩
      · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 (hpureP c_2 w_2)).1); dsimp at this; omega
      · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hpureP c_1 w_1)).1); dsimp at this; omega
    · rintro ⟨rfl,hle⟩; exact o2 (o1 ⟨c_1,Dw w_1,Dw w_2,hpureP c_1 w_1,hpureP c_1 w_2,(hDw_sub w_2 w_1).mpr hle⟩)
   | box w_2 s_2 =>
    simp only [e,toFun,sLe]; dsimp; constructor
    · rintro (h | ⟨c,D1,D2,_,hp2,_⟩ | ⟨c,w,D,v,Z,X,hp1,hp2,hD,hadj,hZ,hsub⟩ | ⟨X,Y,hp1,_,_⟩)
      · have := congrArg Fin.val (htag_inj (ip_inj hwe (hpureP c_1 w_1) (h ▸ hbotP)).1); dsimp at this; omega
      · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 (hboxP w_2 s_2)).1); dsimp at this; omega
      · rcases ip_inj hwe hp1 (hpureP c_1 w_1) with ⟨hc1,rfl⟩; rcases ip_inj hwe hp2 (hboxP w_2 s_2) with ⟨_,rfl⟩; have hceq : c = c_1 := Fin.ext (by have := congrArg Fin.val (htag_inj hc1); dsimp at this; omega); subst hceq
        have hweq : w = w_1.1 := by
         have hw : E w W := hD.1; have hDw_eq : Dw w_1 = Dw ⟨w,hw⟩ := (hDw_spec ⟨w,hw⟩).2 (Dw w_1) hD
         exact hgwo.1.1.2.2.1 w w_1.1 hw w_1.2
          ((hDw_sub ⟨w,hw⟩ w_1).mp (fun u hu=>by rw [hDw_eq]; exact hu))
          ((hDw_sub w_1 ⟨w,hw⟩).mp (fun u hu=>by rw [← hDw_eq]; exact hu))
        subst hweq; rcases (hAdj_iff w_1.1 v).mp hadj with ⟨_,rfl | ⟨sw',hsw',hv_eq⟩⟩
        · have hZeq := hZ_self w_1 (fun c'=>decide (c' = c)) Z hZ; rw [hZeq] at hsub; rcases (hZbox_sub w_1 w_2 (fun _=>true) s_2).mp hsub with hlt | ⟨rfl,hs⟩
          · exact o1 hlt
          · exact o2 ⟨rfl,hs c rfl⟩
        · have hveq := hsw_uniq w_1 v (hv_eq ▸ hsw'); rw [hveq] at hZ; have hZeq := (hZbox_spec w_1 (fun c'=>decide (c' = c))).2 Z hZ; rw [hZeq] at hsub; rcases (hZbox_sub w_1 w_2 (fun c'=>decide (c' = c)) s_2).mp hsub with hlt | ⟨rfl,hs⟩
          · exact o1 hlt
          · exact o2 ⟨rfl,hs c (by simp)⟩
      · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hpureP c_1 w_1)).1); dsimp at this; omega
    · intro hle; right; right; left; refine ⟨c_1,w_1.1,Dw w_1,sw w_1,Zbox w_1 (fun c'=>decide (c' = c_1)),Zbox w_2 s_2, hpureP c_1 w_1,hboxP w_2 s_2,(hDw_spec w_1).1, (hAdj_iff w_1.1 (sw w_1)).mpr ⟨w_1.2,o2 ⟨sw w_1,hsw_spec w_1,rfl⟩⟩, (hZbox_spec w_1 _).1,(hZbox_sub w_1 w_2 _ s_2).mpr ?_⟩; rcases hle with hlt | ⟨rfl,hs⟩
      · exact o1 hlt
      · exact o2 ⟨rfl,fun c' hc'=>by simp only [decide_eq_true_eq] at hc'; rw [hc']; exact hs⟩
  | box w_1 s_1 =>
   cases y with
   | bot =>
    simp only [e,toFun,sLe,iff_false]; dsimp; rintro (h | ⟨c,D1,D2,_,hp2,_⟩ | ⟨c,w,D,v,Z,X,_,hp2,_⟩ | ⟨X,Y,_,hp2,_⟩)
    · have := congrArg Fin.val (htag_inj (ip_inj hwe (hboxP w_1 s_1) (h ▸ hbotP)).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 hbotP).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 hbotP).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 hbotP).1); dsimp at this; omega
   | pure c_2 w_2 =>
    simp only [e,toFun,sLe,iff_false]; dsimp; rintro (h | ⟨c,D1,D2,hp1,_,_⟩ | ⟨c,w,D,v,Z,X,hp1,_,_⟩ | ⟨X,Y,_,hp2,_⟩)
    · have := congrArg Fin.val (htag_inj (ip_inj hwe (hboxP w_1 s_1) (h ▸ hbotP)).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hboxP w_1 s_1)).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hboxP w_1 s_1)).1); dsimp at this; omega
    · have := congrArg Fin.val (htag_inj (ip_inj hwe hp2 (hpureP c_2 w_2)).1); dsimp at this; omega
   | box w_2 s_2 =>
    simp only [e,toFun,sLe]; dsimp; constructor
    · rintro (h | ⟨c,D1,D2,hp1,_,_⟩ | ⟨c,w,D,v,Z,X,hp1,_,_⟩ | ⟨X,Y,hp1,hp2,hsub⟩)
      · have := congrArg Fin.val (htag_inj (ip_inj hwe (hboxP w_1 s_1) (h ▸ hbotP)).1); dsimp at this; omega
      · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hboxP w_1 s_1)).1); dsimp at this; omega
      · have := congrArg Fin.val (htag_inj (ip_inj hwe hp1 (hboxP w_1 s_1)).1); dsimp at this; omega
      · rcases ip_inj hwe hp1 (hboxP w_1 s_1) with ⟨_,rfl⟩; rcases ip_inj hwe hp2 (hboxP w_2 s_2) with ⟨_,rfl⟩; exact (hZbox_sub w_1 w_2 s_1 s_2).mp hsub
    · intro hle; right; right; right; exact ⟨Zbox w_2 s_2,Zbox w_1 s_1,hboxP w_1 s_1,hboxP w_2 s_2,(hZbox_sub w_1 w_2 s_1 s_2).mpr hle⟩
 have hRK_dom : ∀ q,E q rK->∃ x y,E x K/\E y K/\IP E x y q := fun q hq=>by
  rcases (hRK_p q).mp hq with ⟨x,y,hq',hx,hy,_⟩; exact ⟨x,y,hx,hy,hq'⟩
 have hmin : ∀ A : M,IS E A K →
  (∀ x : M,E x A->∃ hx : E x K,e.symm ⟨x,hx⟩ = .bot) ∨
  ∃ w_0 : {w : M // E w W},
   (∃ x : M,∃ hx : E x K,E x A/\sLv (e.symm ⟨x,hx⟩) = some w_0) ∧
   ∀ x : M,∀ hx : E x K,E x A->∀ w : {w : M // E w W},
    sLv (e.symm ⟨x,hx⟩) = some w->RH E rW w_0.1 w.1 := by
  intro A hA
  by_cases hall : ∀ x,E x A->x = botP
  · left; intro x hxA; refine ⟨hA x hxA,e.injective ?_⟩; rw [Equiv.apply_symm_apply]; exact Subtype.ext (hall x hxA)
  · right; push Not at hall; rcases hall with ⟨x_0,hx_0A,hx0ne⟩; let itB : Fin 4->Fin 10 := ![4,5,6,7]
    have hBP : GP E (fun ρ : Fin 10->M =>
     ∃ x : M,E x (ρ 9) ∧
      ((∃ c : Fin 3,∃ D : M, (E (ρ 0) (ρ 1)/\∃ p : M,IP E (ρ (itB 0)) (ρ 0) p/\E p D ∧ (∀ u : M,E u D->RH E (ρ 3) u p) ∧ (∀ u : M,E u (ρ 2)->E u D\/RH E (ρ 3) p u)) ∧ IP E (ρ (itB c.succ)) D x) ∨ (∃ v X : M, (E (ρ 0) (ρ 1)/\E v (ρ 2)/\∃ p : M,IP E (ρ (itB 0)) (ρ 0) p/\RH E (ρ 3) p v ∧ ∀ u : M,E u (ρ 2)->RH E (ρ 3) u p\/RH E (ρ 3) v u) ∧ (∃ i : Fin 8,∃ D : M, (E (ρ 0) (ρ 1)/\∃ p : M,IP E (ρ (itB 0)) (ρ 0) p/\E p D ∧ (∀ u : M,E u D->RH E (ρ 3) u p) ∧ (∀ u : M,E u (ρ 2)->E u D\/RH E (ρ 3) p u)) ∧ (∀ p : M,E p X->∃ r u : M,IP E r u p ∧ ((∃ k : Fin 4,r = ρ (itB k)/\E u D) ∨
       (∃ c : Fin 3,if f8b i c then False else r = ρ (itB c.succ)/\u = v))) ∧
       (∀ k : Fin 4,∀ u : M,E u D->RH E X (ρ (itB k)) u) ∧
       (∀ c : Fin 3,if f8b i c then True else RH E X (ρ (itB c.succ)) v)) ∧
       IP E (ρ 8) X x))) :=
     GP.ex ((GP.ma 0 10).and ((GP.fex fun c=>GP.ex ((hDown_gpf 3 4 5 (itB 0).succ.succ 2 0).and (GP.ip (itB c.succ).succ.succ 0 1))).or (GP.ex (GP.ex ((hAdj_gpf 4 5 6 (itB 0).succ.succ.succ 3 1).and ((GP.fex fun i=>hZSet_gpf 4 5 6 (fun k=>(itB k).succ.succ.succ) 3 1 0 (f8b i)).and (GP.ip 11 0 2)))))))
    rcases hBP.cp hGPK ![W,Wp,Rp,e0,e1,e2,e3,e4,A] with ⟨B,hB0⟩
    have hB : ∀ w : M,E w B↔∃ x : M,E x A ∧
     ((∃ c : Fin 3,∃ D : M,IsDownSeg w D/\IP E (tag c.succ.castSucc) D x) ∨
      (∃ v X : M,Adj w v/\(∃ i : Fin 8,IsZSet w v (f8b i) X)/\IP E e4 X x)) := by
     intro w; refine (hB0 w).trans (exists_congr fun x=>and_congr Iff.rfl (or_congr ?_ ?_))
     · exact exists_congr fun c=>exists_congr fun D=>by fin_cases c <;> simp [IsDownSeg,itB,e0,e1,e2,e3]
     · exact exists_congr fun v=>exists_congr fun X=>by
        refine and_congr (by simp [Adj,itB,e0]) (and_congr (exists_congr fun i=>?_) (by simp [e4])); refine exists_congr fun D=>and_congr (by simp [IsDownSeg,itB,e0]) (and_congr ?_ (and_congr ?_ ?_))
        · refine forall_congr' fun p=>imp_congr Iff.rfl (exists_congr fun r=>exists_congr fun u=>and_congr Iff.rfl (or_congr ?_ ?_))
          · exact exists_congr fun k=>by fin_cases k <;> simp [itB,e0,e1,e2,e3]
          · exact exists_congr fun c=>by fin_cases c <;> cases f8b i _ <;> simp [itB,e1,e2,e3]
        · exact forall_congr' fun k=>by fin_cases k <;> simp [itB,e0,e1,e2,e3]
        · exact forall_congr' fun c=>by fin_cases c <;> cases f8b i _ <;> simp [itB,e1,e2,e3]
    have hBW : IS E B W := fun w hw=>by
     rcases (hB w).mp hw with ⟨_,_,⟨_,_,hD,_⟩ | ⟨_,_,hadj,_,_⟩⟩
     · exact hD.1
     · exact hadj.1
    have hlev_mem : ∀ (x : M) (hx : E x K) (w : {w : M // E w W}),
     E x A->sLv (e.symm ⟨x,hx⟩) = some w->E w.1 B := by
     intro x hx w hxA hlev; refine (hB w.1).mpr ⟨x,hxA,?_⟩
     cases hs : e.symm ⟨x,hx⟩ with
     | bot=>rw [hs] at hlev; simp [sLv] at hlev
     | pure c w' =>
      rw [hs] at hlev; simp only [sLv,Option.some.injEq] at hlev; subst hlev
      have hxeq : x = pureP c w' := by
       have h1 := congrArg (fun z=>(e z).1) hs; rw [Equiv.apply_symm_apply] at h1; exact h1
      exact o1 ⟨c,Dw w',(hDw_spec w').1,hxeq ▸ hpureP c w'⟩
     | box w' s =>
      rw [hs] at hlev; simp only [sLv,Option.some.injEq] at hlev; subst hlev
      have hxeq : x = boxP w' s := by
       have h1 := congrArg (fun z=>(e z).1) hs; rw [Equiv.apply_symm_apply] at h1; exact h1
      exact o2 ⟨sw w',Zbox w' s,(hAdj_iff w'.1 (sw w')).mpr ⟨w'.2,o2 ⟨sw w',hsw_spec w',rfl⟩⟩,
       ⟨bf8 s,by rw [f8b_b]; exact (hZbox_spec w' s).1⟩,hxeq ▸ hboxP w' s⟩
    have hneB : ∃ w,E w B := by
     have hx0K := hA x_0 hx_0A
     cases hs : e.symm ⟨x_0,hx0K⟩ with
     | bot =>
      have : x_0 = botP := by have h1 := congrArg (fun z=>(e z).1) hs; rw [Equiv.apply_symm_apply] at h1; exact h1
      exact (hx0ne this).elim
     | pure c w=>exact ⟨w.1,hlev_mem x_0 hx0K w hx_0A (by rw [hs]; rfl)⟩
     | box w s=>exact ⟨w.1,hlev_mem x_0 hx0K w hx_0A (by rw [hs]; rfl)⟩
    rcases hgwo.1.2.2 B hBW hneB with ⟨w_0,hw0B,hw0_least⟩; have hw_0W : E w_0 W := hBW w_0 hw0B; rcases (hB w_0).mp hw0B with ⟨x_1,hx_1A,⟨c,D,hD,hpx1⟩ | ⟨v,X,hadj,⟨i,hX⟩,hpx1⟩⟩
    · have hDeq : D = Dw ⟨w_0,hw_0W⟩ := (hDw_spec ⟨w_0,hw_0W⟩).2 D hD
      have hs1 : e.symm ⟨x_1,hA x_1 hx_1A⟩ = .pure c ⟨w_0,hw_0W⟩ :=
       e.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext (ip_uq hwe hpx1 (hDeq ▸ hpureP c ⟨w_0,hw_0W⟩)))
      exact ⟨⟨w_0,hw_0W⟩,⟨x_1,hA x_1 hx_1A,hx_1A,by rw [hs1]; rfl⟩,
       fun x hx hxA w hlev=>hw0_least w.1 (hlev_mem x hx w hxA hlev)⟩
    · rcases (hAdj_iff w_0 v).mp hadj with ⟨_,rfl | ⟨sw',hsw',hv_eq⟩⟩
      · have hXeq := hZ_self ⟨w_0,hw_0W⟩ (f8b i) X hX
        have hs1 : e.symm ⟨x_1,hA x_1 hx_1A⟩ = .box ⟨w_0,hw_0W⟩ (fun _=>true) :=
         e.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext (ip_uq hwe hpx1 (hXeq ▸ hboxP ⟨w_0,hw_0W⟩ _)))
        exact ⟨⟨w_0,hw_0W⟩,⟨x_1,hA x_1 hx_1A,hx_1A,by rw [hs1]; rfl⟩,
         fun x hx hxA w hlev=>hw0_least w.1 (hlev_mem x hx w hxA hlev)⟩
      · have hveq := hsw_uniq ⟨w_0,hw_0W⟩ v (hv_eq ▸ hsw'); rw [hveq] at hX; have hXeq := (hZbox_spec ⟨w_0,hw_0W⟩ (f8b i)).2 X hX
        have hs1 : e.symm ⟨x_1,hA x_1 hx_1A⟩ = .box ⟨w_0,hw_0W⟩ (f8b i) :=
         e.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext (ip_uq hwe hpx1 (hXeq ▸ hboxP ⟨w_0,hw_0W⟩ _)))
        exact ⟨⟨w_0,hw_0W⟩,⟨x_1,hA x_1 hx_1A,hx_1A,by rw [hs1]; rfl⟩,
         fun x hx hxA w hlev=>hw0_least w.1 (hlev_mem x hx w hxA hlev)⟩
 have hlb_set : ∀ A : M,IS E A K →
  ∃ L_A : M,∀ x : M,E x L_A↔E x K/\∀ y : M,E y A->RH E rK x y := by
  intro A _; have hP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\∀ y : M,E y (ρ 2)->RH E (ρ 3) (ρ 0) y) := (GP.ma 0 1).and (GP.ball 2 (GP.rh 4 1 0)); rcases hP.cp hGPK ![K,A,rK] with ⟨L_A,hLA⟩; exact ⟨L_A,hLA⟩
 have hclK := sp_cl hgwo.1.1 hgwo.1.2.1 hRK_dom e hord hmin hlb_set; let par : Fin 7->M := ![W,Wp,Rp,e0,e1,e2,e3]
 let Ppure : Fin 3->(Fin 9->M)->Prop := fun c ρ =>
  ∃ D : M,(E (ρ 0) (ρ 2)/\∃ p : M,IP E (ρ 5) (ρ 0) p/\E p D ∧ (∀ u : M,E u D->RH E (ρ 4) u p) ∧ (∀ u : M,E u (ρ 3)->E u D\/RH E (ρ 4) p u)) ∧
   IP E (ρ ⟨c.val + 6,by omega⟩) D (ρ 1)
 refine ⟨K,rK,e,7,par,Ppure,hclK,hord,?_,?_⟩
 · intro c; exact (GP.ex ((hDown_gpf 3 4 5 6 1 0).and (GP.ip ⟨c.val + 7,by omega⟩ 0 2))).td
 · intro c w hw x
   have hP_eq : Ppure c (Fin.cons w (Fin.cons x par))↔∃ D,IsDownSeg w D/\IP E (tag c.succ.castSucc) D x := by
    dsimp only [Ppure,IsDownSeg]
    have h0 : Fin.cons (α := fun _=>M) w (Fin.cons (α := fun _=>M) x par) (⟨c.val + 6,by omega⟩ : Fin 9) = tag c.succ.castSucc := by fin_cases c <;> rfl
    rw [h0]; rfl
   rw [hP_eq]; constructor
   · rintro ⟨D,hD,hpx⟩; have hDeq := (hDw_spec ⟨w,hw⟩).2 D hD; exact ip_uq hwe hpx (hDeq ▸ hpureP c ⟨w,hw⟩)
   · rintro rfl; exact ⟨Dw ⟨w,hw⟩,(hDw_spec ⟨w,hw⟩).1,hpureP c ⟨w,hw⟩⟩
lemma gpk_isa (hGPK : IsGPKInftyPlusModel M E)
 {W_1 R_1 W_2 R_2 w_1 w_2 w_1' w_2' f_1 f_2 : M}
 (hgwo_1 : GWO E W_1 R_1) (hgwo_2 : GWO E W_2 R_2)
 (hf_1 : ISI E W_1 R_1 W_2 R_2 w_1 w_2 f_1)
 (hf_2 : ISI E W_1 R_1 W_2 R_2 w_1' w_2' f_2)
 (hle : RH E R_1 w_1 w_1') :
 ∀ u v_1 v_2 : M,RH E f_1 u v_1->RH E f_2 u v_2->v_1 = v_2 := by
 have hwe := gpk_we hGPK; by_contra hbad; push Not at hbad
 have hP : DP E (fun ρ : Fin 3->M =>
  ∃ v_1 v_2 : M,RH E (ρ 1) (ρ 0) v_1/\RH E (ρ 2) (ρ 0) v_2/\v_1 ≠ v_2) :=
  DP.ex (DP.ex (((GP.rh 3 2 1).td).and (((GP.rh 4 2 0).td).and (DP.not (DP.eq 1 0)))))
 have hne : ∃ u,E u W_1/\∃ v_1 v_2,RH E f_1 u v_1/\RH E f_2 u v_2/\v_1 ≠ v_2 := by
  rcases hbad with ⟨u,v_1,v_2,h1,h2,hne⟩; rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.2.1 p hm with ⟨_,_,hu',_,_,_,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨u,hu',v_1,v_2,⟨p,hp,hm⟩,h2,hne⟩
 rcases gpk_min hGPK hgwo_1 hP ![f_1,f_2] (by simpa using hne) with ⟨u,huW,hm,hleast⟩
 rcases (by simpa using hm : ∃ v_1 v_2,RH E f_1 u v_1/\RH E f_2 u v_2/\v_1 ≠ v_2) with
  ⟨v_1,v_2,h1,h2,hne⟩
 have hv1_info : E v_1 W_2/\RH E R_2 v_1 w_2 := by
  rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.2.1 p hm with ⟨_,_,_,_,hv',hle',hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨hv',hle'⟩
 have hv2_info : E v_2 W_2/\RH E R_2 v_2 w_2' := by
  rcases h2 with ⟨p,hp,hm⟩; rcases hf_2.2.2.1 p hm with ⟨_,_,_,_,hv',hle',hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨hv',hle'⟩
 have hprev : ∀ u' v_1' v_2',E u' W_1->RS E R_1 u' u →
  RH E f_1 u' v_1'->RH E f_2 u' v_2'->v_1' = v_2' := fun u' v_1' v_2' hu'W hu'lt h1' h2'=>by
  by_contra hne'; exact hu'lt.2 (hgwo_1.1.1.2.2.1 u' u hu'W huW hu'lt.1 (hleast u' hu'W (by dsimp; exact ⟨v_1',v_2',h1',h2',hne'⟩)))
 rcases hgwo_2.1.2.1 v_1 v_2 hv1_info.1 hv2_info.1 with h12 | h21
 · have hv1le' := hgwo_2.1.1.2.2.2 v_1 v_2 w_2' hv1_info.1 hv2_info.1 hf_2.2.1 h12 hv2_info.2; rcases hf_2.2.2.2.2.1 v_1 hv1_info.1 hv1le' with ⟨u',⟨hu'W,_,hu'f2⟩,_⟩; have hu'_lt_u : RS E R_1 u' u := ⟨(hf_2.2.2.2.2.2 u' u v_1 v_2 hu'f2 h2).mpr h12,fun heq=>hne (hgwo_2.1.1.2.2.1 v_1 v_2 hv1_info.1 hv2_info.1 h12 ((hf_2.2.2.2.2.2 u u' v_2 v_1 h2 hu'f2).mp (heq ▸ hgwo_1.1.1.2.1 u huW)))⟩
   have hu'le1 : RH E R_1 u' w_1 := by
    rcases h1 with ⟨p,hp,hm⟩; rcases hf_1.2.2.1 p hm with ⟨_,_,_,hule1,_,_,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hgwo_1.1.1.2.2.2 u' u w_1 hu'W huW hf_1.1 hu'_lt_u.1 hule1
   rcases hf_1.2.2.2.1 u' hu'W hu'le1 with ⟨v_1',⟨_,_,hu'f1⟩,_⟩; rw [hprev u' v_1' v_1 hu'W hu'_lt_u hu'f1 hu'f2] at hu'f1; exact hu'_lt_u.2 (hgwo_1.1.1.2.2.1 u' u hu'W huW hu'_lt_u.1 ((hf_1.2.2.2.2.2 u u' v_1 v_1 h1 hu'f1).mpr (hgwo_2.1.1.2.1 v_1 hv1_info.1)))
 · have hv2le1 := hgwo_2.1.1.2.2.2 v_2 v_1 w_2 hv2_info.1 hv1_info.1 hf_1.2.1 h21 hv1_info.2; rcases hf_1.2.2.2.2.1 v_2 hv2_info.1 hv2le1 with ⟨u',⟨hu'W,hu'le1,hu'f1⟩,_⟩; have hu'_lt_u : RS E R_1 u' u := ⟨(hf_1.2.2.2.2.2 u' u v_2 v_1 hu'f1 h1).mpr h21,fun heq=>hne (hgwo_2.1.1.2.2.1 v_1 v_2 hv1_info.1 hv2_info.1 ((hf_1.2.2.2.2.2 u u' v_1 v_2 h1 hu'f1).mp (heq ▸ hgwo_1.1.1.2.1 u huW)) h21)⟩; have hu'le2 := hgwo_1.1.1.2.2.2 u' w_1 w_1' hu'W hf_1.1 hf_2.1 hu'le1 hle; rcases hf_2.2.2.2.1 u' hu'W hu'le2 with ⟨v_2',⟨_,_,hu'f2⟩,_⟩; rw [← hprev u' v_2 v_2' hu'W hu'_lt_u hu'f1 hu'f2] at hu'f2; exact hu'_lt_u.2 (hgwo_1.1.1.2.2.1 u' u hu'W huW hu'_lt_u.1 ((hf_2.2.2.2.2.2 u u' v_2 v_2 h2 hu'f2).mpr (hgwo_2.1.1.2.1 v_2 hv2_info.1)))
lemma gpk_gwc (hGPK : IsGPKInftyPlusModel M E)
 {W_1 R_1 W_2 R_2 : M} (hgwo_1 : GWO E W_1 R_1) (hgwo_2 : GWO E W_2 R_2) :
 let Pi0 : M->M->Prop := fun u v=>∃ f : M,ISI E W_1 R_1 W_2 R_2 u v f
 (∀ u v,Pi0 u v->E u W_1/\E v W_2) ∧
 (∀ u v_1 v_2,Pi0 u v_1->Pi0 u v_2->v_1 = v_2) ∧
 (∀ u_1 u_2 v,Pi0 u_1 v->Pi0 u_2 v->u_1 = u_2) ∧
 (∀ u_1 u_2 v_1 v_2,Pi0 u_1 v_1->Pi0 u_2 v_2->(RH E R_1 u_1 u_2↔RH E R_2 v_1 v_2)) ∧
 (∀ u_1 u_2 v_2,E u_1 W_1->RH E R_1 u_1 u_2->Pi0 u_2 v_2->∃ v_1,E v_1 W_2/\Pi0 u_1 v_1) ∧
 (∀ u_2 v_1 v_2,E v_1 W_2->RH E R_2 v_1 v_2->Pi0 u_2 v_2->∃ u_1,E u_1 W_1/\Pi0 u_1 v_1) ∧
 ((∀ u,E u W_1->∃ v,E v W_2/\Pi0 u v)\/(∀ v,E v W_2->∃ u,E u W_1/\Pi0 u v)) := by
 intro Pi0; have hwe := gpk_we hGPK
 have hiso_top : ∀ u v f,ISI E W_1 R_1 W_2 R_2 u v f->RH E f u v := by
  intro u v f hf; rcases hf.2.2.2.1 u hf.1 (hgwo_1.1.1.2.1 u hf.1) with ⟨v',⟨hv'W,hv'le,hfv'⟩,_⟩; rcases hf.2.2.2.2.1 v hf.2.1 (hgwo_2.1.1.2.1 v hf.2.1) with ⟨u',⟨hu'W,hu'le,hfu'⟩,_⟩; have hvle : RH E R_2 v v' := (hf.2.2.2.2.2 u' u v v' hfu' hfv').mp hu'le; exact hgwo_2.1.1.2.2.1 v' v hv'W hf.2.1 hv'le hvle ▸ hfv'
 have hiso_restrict : ∀ u_2 v_2 f u_1 v_1,ISI E W_1 R_1 W_2 R_2 u_2 v_2 f →
  E u_1 W_1->RH E R_1 u_1 u_2->RH E f u_1 v_1->∃ g,ISI E W_1 R_1 W_2 R_2 u_1 v_1 g := by
  intro u_2 v_2 f u_1 v_1 hf hu_1W hu_1le hf1
  have hv1_in : E v_1 W_2/\RH E R_2 v_1 v_2 := by
   rcases hf1 with ⟨p,hp,hm⟩; rcases hf.2.2.1 p hm with ⟨_,_,_,_,hv,hle,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨hv,hle⟩
  have hgP : GP E (fun ρ : Fin 5->M =>
   ∃ x y : M,E x (ρ 1)/\RH E (ρ 2) x (ρ 3)/\IP E x y (ρ 0)/\RH E (ρ 4) x y) :=
   GP.ex (GP.ex ((GP.ma 1 3).and ((GP.rh 4 1 5).and ((GP.ip 1 0 2).and (GP.rh 6 1 0)))))
  rcases hgP.cp hGPK ![W_1,R_1,u_1,f] with ⟨g,hg0⟩; have hg : ∀ p,E p g↔∃ x y,E x W_1/\RH E R_1 x u_1/\IP E x y p/\RH E f x y := hg0
  have hg_rel : ∀ x y,RH E g x y↔E x W_1/\RH E R_1 x u_1/\RH E f x y := by
   intro x y; constructor
   · rintro ⟨p,hp,hm⟩; rcases (hg p).mp hm with ⟨x',y',hx',hle',hp',hfx'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨hx',hle',hfx'⟩
   · rintro ⟨hx,hle,hfx⟩; rcases gpk_pr hGPK x y with ⟨p,hp⟩; exact ⟨p,hp,(hg p).mpr ⟨x,y,hx,hle,hp,hfx⟩⟩
  refine ⟨g,hu_1W,hv1_in.1,?_,?_,?_,?_⟩
  · intro p hp; rcases (hg p).mp hp with ⟨x,y,hxW,hxle,hpxy,hfx⟩
    have hyW : E y W_2 := by
     rcases hfx with ⟨p',hp',hm'⟩; rcases hf.2.2.1 p' hm' with ⟨_,_,_,_,hy,_,hp''⟩; rcases ip_inj hwe hp' hp'' with ⟨rfl,rfl⟩; exact hy
    exact ⟨x,y,hxW,hxle,hyW,(hf.2.2.2.2.2 x u_1 y v_1 hfx hf1).mp hxle,hpxy⟩
  · intro x hxW hxle; rcases hf.2.2.2.1 x hxW (hgwo_1.1.1.2.2.2 x u_1 u_2 hxW hu_1W hf.1 hxle hu_1le) with ⟨y,⟨hyW,_,hfx⟩,huniq⟩; exact ⟨y,⟨hyW,(hf.2.2.2.2.2 x u_1 y v_1 hfx hf1).mp hxle,(hg_rel x y).mpr ⟨hxW,hxle,hfx⟩⟩, fun y' ⟨hy'W,hy'le,hgx⟩=>huniq y' ⟨hy'W,hgwo_2.1.1.2.2.2 y' v_1 v_2 hy'W hv1_in.1 hf.2.1 hy'le hv1_in.2,((hg_rel x y').mp hgx).2.2⟩⟩
  · intro y hyW hyle; rcases hf.2.2.2.2.1 y hyW (hgwo_2.1.1.2.2.2 y v_1 v_2 hyW hv1_in.1 hf.2.1 hyle hv1_in.2) with ⟨x,⟨hxW,_,hfx⟩,huniq⟩; have hxle1 := (hf.2.2.2.2.2 x u_1 y v_1 hfx hf1).mpr hyle; exact ⟨x,⟨hxW,hxle1,(hg_rel x y).mpr ⟨hxW,hxle1,hfx⟩⟩, fun x' ⟨hx'W,hx'le,hgx⟩=>huniq x' ⟨hx'W,hgwo_1.1.1.2.2.2 x' u_1 u_2 hx'W hu_1W hf.1 hx'le hu_1le,((hg_rel x' y).mp hgx).2.2⟩⟩
  · intro x_1 x_2 y_1 y_2 h1 h2; exact hf.2.2.2.2.2 x_1 x_2 y_1 y_2 ((hg_rel x_1 y_1).mp h1).2.2 ((hg_rel x_2 y_2).mp h2).2.2
 have hdom : ∀ u v,Pi0 u v->E u W_1/\E v W_2 := fun u v ⟨_,hf⟩=>⟨hf.1,hf.2.1⟩
 have hfunc : ∀ u v_1 v_2,Pi0 u v_1->Pi0 u v_2->v_1 = v_2 := fun u v_1 v_2 ⟨f_1,hf_1⟩ ⟨f_2,hf_2⟩ =>
  gpk_isa hGPK hgwo_1 hgwo_2 hf_1 hf_2 (hgwo_1.1.1.2.1 u hf_1.1) u v_1 v_2 (hiso_top u v_1 f_1 hf_1) (hiso_top u v_2 f_2 hf_2)
 have hord : ∀ u_1 u_2 v_1 v_2,Pi0 u_1 v_1->Pi0 u_2 v_2->(RH E R_1 u_1 u_2↔RH E R_2 v_1 v_2) := by
  intro u_1 u_2 v_1 v_2 ⟨f_1,hf_1⟩ ⟨f_2,hf_2⟩; rcases hgwo_1.1.2.1 u_1 u_2 hf_1.1 hf_2.1 with h12 | h21
  · rcases hf_2.2.2.2.1 u_1 hf_1.1 h12 with ⟨v_1',⟨_,_,hf2_1⟩,_⟩; rw [gpk_isa hGPK hgwo_1 hgwo_2 hf_1 hf_2 h12 u_1 v_1 v_1' (hiso_top u_1 v_1 f_1 hf_1) hf2_1]; exact hf_2.2.2.2.2.2 u_1 u_2 v_1' v_2 hf2_1 (hiso_top u_2 v_2 f_2 hf_2)
  · rcases hf_1.2.2.2.1 u_2 hf_2.1 h21 with ⟨v_2',⟨_,_,hf1_2⟩,_⟩; rw [gpk_isa hGPK hgwo_1 hgwo_2 hf_2 hf_1 h21 u_2 v_2 v_2' (hiso_top u_2 v_2 f_2 hf_2) hf1_2]; exact hf_1.2.2.2.2.2 u_1 u_2 v_1 v_2' (hiso_top u_1 v_1 f_1 hf_1) hf1_2
 have hinj : ∀ u_1 u_2 v,Pi0 u_1 v->Pi0 u_2 v->u_1 = u_2 := fun u_1 u_2 v h1 h2 =>
  hgwo_1.1.1.2.2.1 u_1 u_2 (hdom u_1 v h1).1 (hdom u_2 v h2).1
   ((hord u_1 u_2 v v h1 h2).mpr (hgwo_2.1.1.2.1 v (hdom u_1 v h1).2))
   ((hord u_2 u_1 v v h2 h1).mpr (hgwo_2.1.1.2.1 v (hdom u_1 v h1).2))
 have hdown1 : ∀ u_1 u_2 v_2,E u_1 W_1->RH E R_1 u_1 u_2->Pi0 u_2 v_2->∃ v_1,E v_1 W_2/\Pi0 u_1 v_1 := by
  intro u_1 u_2 v_2 hu_1W hle ⟨f,hf⟩; rcases hf.2.2.2.1 u_1 hu_1W hle with ⟨v_1,⟨hv1W,_,hfx⟩,_⟩; exact ⟨v_1,hv1W,hiso_restrict u_2 v_2 f u_1 v_1 hf hu_1W hle hfx⟩
 have hdown2 : ∀ u_2 v_1 v_2,E v_1 W_2->RH E R_2 v_1 v_2->Pi0 u_2 v_2->∃ u_1,E u_1 W_1/\Pi0 u_1 v_1 := by
  intro u_2 v_1 v_2 hv1W hle ⟨f,hf⟩; rcases hf.2.2.2.2.1 v_1 hv1W hle with ⟨u_1,⟨hu_1W,hu_1le,hfx⟩,_⟩; exact ⟨u_1,hu_1W,hiso_restrict u_2 v_2 f u_1 v_1 hf hu_1W hu_1le hfx⟩
 refine ⟨hdom,hfunc,hinj,hord,hdown1,hdown2,?_⟩; by_contra hneither; push Not at hneither; rcases hneither with ⟨⟨u_bad,hu_badW,hu_bad_no⟩,⟨v_bad,hv_badW,hv_bad_no⟩⟩; have hIsoDef : DP E (fun ρ : Fin 7->M=>ISI E (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6)) := (SP.iisi (E := E) (τ := ![1,3,1,3,0,0,3]) 0 1 2 3 4 5 6 rfl ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩).td; have hP1 : DP E (fun ρ : Fin 5->M=>¬ ∃ v : M,E v (ρ 3)/\∃ f : M,ISI E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0) v f) := DP.not (DP.ex ((DP.ma 0 4).and (DP.ex (hIsoDef.rename ![3,4,5,6,2,1,0])))); have hP2 : DP E (fun ρ : Fin 5->M=>¬ ∃ u : M,E u (ρ 1)/\∃ f : M,ISI E (ρ 1) (ρ 2) (ρ 3) (ρ 4) u (ρ 0) f) := DP.not (DP.ex ((DP.ma 0 2).and (DP.ex (hIsoDef.rename ![3,4,5,6,1,2,0]))))
 rcases gpk_min hGPK hgwo_1 hP1 ![W_1,R_1,W_2,R_2] ⟨u_bad,hu_badW,by simpa [Pi0] using hu_bad_no⟩ with
  ⟨u0,hu0W,hu0_no,hu0_least⟩
 rcases gpk_min hGPK hgwo_2 hP2 ![W_1,R_1,W_2,R_2] ⟨v_bad,hv_badW,by simpa [Pi0] using hv_bad_no⟩ with
  ⟨v0,hv0W,hv0_no,hv0_least⟩
 have hu0_no' : ¬ ∃ v,E v W_2/\Pi0 u0 v := by simpa [Pi0] using hu0_no
 have hv0_no' : ¬ ∃ u,E u W_1/\Pi0 u v0 := by simpa [Pi0] using hv0_no
 have hpi_lt_v0 : ∀ x y,E x W_1->RS E R_1 x u0->Pi0 x y->E y W_2/\RS E R_2 y v0 := by
  intro x y hxW _ hpi; have hyW := (hdom x y hpi).2; refine ⟨hyW,?_,fun h=>hv0_no' ⟨x,hxW,h ▸ hpi⟩⟩; rcases hgwo_2.1.2.1 y v0 hyW hv0W with h | h
  · exact h
  · exact (hv0_no' (hdown2 x v0 y hv0W h hpi)).elim
 have hpi_lt_u0 : ∀ x y,E y W_2->RS E R_2 y v0->Pi0 x y->E x W_1/\RS E R_1 x u0 := by
  intro x y hyW _ hpi; have hxW := (hdom x y hpi).1; refine ⟨hxW,?_,fun h=>hu0_no' ⟨y,hyW,h ▸ hpi⟩⟩; rcases hgwo_1.1.2.1 x u0 hxW hu0W with h | h
  · exact h
  · exact (hu0_no' (hdown1 u0 x y hu0W h hpi)).elim
 have hfDef : DP E (fun ρ : Fin 7->M =>
  ∃ x y : M,IP E x y (ρ 0) ∧
   ((E x (ρ 1)/\RS E (ρ 2) x (ρ 5)/\∃ f : M,ISI E (ρ 1) (ρ 2) (ρ 3) (ρ 4) x y f) ∨ (x = ρ 5/\y = ρ 6))) :=
  DP.ex (DP.ex (((GP.ip 1 0 2).td).and (((DP.ma 1 3).and (((SP.rs (E := E) (τ := ![3,0,0]) 0 1 2 rfl rfl).td.rename ![4,1,7]).and (DP.ex (hIsoDef.rename ![4,5,6,7,2,1,0])))).or ((DP.eq 1 7).and (DP.eq 0 8)))))
 rcases hfDef.closure hGPK ![W_1,R_1,W_2,R_2,u0,v0] with ⟨f_star,hf_cl⟩
 have hf_cl' : ∀ q,E q f_star↔∀ Y : M,
  (∀ z,(∃ x y,IP E x y z/\((E x W_1/\RS E R_1 x u0/\Pi0 x y)\/(x = u0/\y = v0)))->E z Y) →
  E q Y := fun q=>by
  rw [hf_cl q]; refine forall_congr' fun Y=>imp_congr (forall_congr' fun z=>imp_congr ?_ Iff.rfl) Iff.rfl; dsimp [Pi0]; rfl
 have hf_rel : ∀ a b,RH E f_star a b↔(E a W_1/\RS E R_1 a u0/\Pi0 a b)\/(a = u0/\b = v0) := by
  intro a b; constructor
  · rintro ⟨q,hq,hmq⟩
    have hB0P : GP E (fun ρ : Fin 7->M =>
     ∃ x y : M,IP E x y (ρ 0)/\E x (ρ 1)/\RH E (ρ 2) x (ρ 5) ∧
      E y (ρ 3)/\RH E (ρ 4) y (ρ 6)) :=
     GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.ma 1 3).and ((GP.rh 4 1 7).and ((GP.ma 0 5).and (GP.rh 6 0 8))))))
    rcases hB0P.cp hGPK ![W_1,R_1,W_2,R_2,u0,v0] with ⟨B0,hB0⟩
    have hqB0 : E q B0 := (hf_cl' q).mp hmq B0 fun z ⟨x,y,hz,hxy⟩=>(hB0 z).mpr (by
     rcases hxy with ⟨hxW,hst,hpi⟩ | ⟨hx,hy⟩
     · exact ⟨x,y,hz,hxW,hst.1,(hpi_lt_v0 x y hxW hst hpi).1,(hpi_lt_v0 x y hxW hst hpi).2.1⟩
     · rw [hx,hy] at hz; exact ⟨u0,v0,hz,hu0W,hgwo_1.1.1.2.1 u0 hu0W,hv0W,hgwo_2.1.1.2.1 v0 hv0W⟩)
    rcases (hB0 q).mp hqB0 with ⟨a',b',hq',haW,hale,hbW,hble⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩
    have hsep : ∀ x y,E x W_1->RS E R_1 x u0->Pi0 x y →
     (RH E R_1 a x/\RH E R_2 b y)\/(RS E R_1 x a/\RS E R_2 y b) := by
     intro x y hxW hxst hpi; have ⟨hyW,hyst⟩ := hpi_lt_v0 x y hxW hxst hpi; rcases hgwo_1.2 x hxW ⟨u0,hu0W,hxst⟩ with ⟨sx,hisx⟩; rcases hgwo_2.2 y hyW ⟨v0,hv0W,hyst⟩ with ⟨sy,hisy⟩
     have hCP : GP E (fun ρ : Fin 7->M =>
      ∃ u v : M,IP E u v (ρ 0) ∧
       ((RH E (ρ 1) u (ρ 3)/\RH E (ρ 2) v (ρ 4)) ∨ (RH E (ρ 1) (ρ 5) u/\RH E (ρ 2) (ρ 6) v))) :=
      GP.ex (GP.ex ((GP.ip 1 0 2).and (((GP.rh 3 1 5).and (GP.rh 4 0 6)).or ((GP.rh 3 7 1).and (GP.rh 4 8 0)))))
     rcases hCP.cp hGPK ![R_1,R_2,x,y,sx,sy] with ⟨C,hC⟩
     have hqC : E q C := (hf_cl' q).mp hmq C fun z ⟨u,v,hz,huv⟩=>(hC z).mpr (by
      rcases huv with ⟨huW,hust,hpiu⟩ | ⟨hu,hv⟩
      · rcases hgwo_1.1.2.1 u x huW hxW with hux | hxu
        · exact ⟨u,v,hz,o1 ⟨hux,(hord u x v y hpiu hpi).mp hux⟩⟩
        · by_cases heq : x = u
          · exact ⟨u,v,hz,o1 ⟨heq ▸ hgwo_1.1.1.2.1 x hxW,(hfunc x v y (heq ▸ hpiu) hpi) ▸ hgwo_2.1.1.2.1 y hyW⟩⟩
          · have hstx : RS E R_1 x u := ⟨hxu,heq⟩; have hsty : RS E R_2 y v := ⟨(hord x u y v hpi hpiu).mp hxu,fun h=>heq (hinj x u y hpi (h ▸ hpiu))⟩; exact ⟨u,v,hz,o2 ⟨hisx.2.2.2 u huW hstx,hisy.2.2.2 v (hdom u v hpiu).2 hsty⟩⟩
      · rw [hu,hv] at hz; exact ⟨u0,v0,hz,o2 ⟨hisx.2.2.2 u0 hu0W hxst,hisy.2.2.2 v0 hv0W hyst⟩⟩)
     rcases (hC q).mp hqC with ⟨a',b',hq'',h1 | h2⟩
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact o1 h1
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact o2 ⟨⟨hgwo_1.1.1.2.2.2 x sx a hxW hisx.2.1 haW hisx.2.2.1.1 h2.1, fun h=>hisx.2.2.1.2 (hgwo_1.1.1.2.2.1 x sx hxW hisx.2.1 hisx.2.2.1.1 (h ▸ h2.1))⟩, ⟨hgwo_2.1.1.2.2.2 y sy b hyW hisy.2.1 hbW hisy.2.2.1.1 h2.2, fun h=>hisy.2.2.1.2 (hgwo_2.1.1.2.2.1 y sy hyW hisy.2.1 hisy.2.2.1.1 (h ▸ h2.2))⟩⟩
    by_cases hau : a = u0
    · subst hau; right; refine ⟨rfl,?_⟩; by_contra hbv; have hbst : RS E R_2 b v0 := ⟨hble,hbv⟩
      have hex : ∃ x,E x W_1/\Pi0 x b := by
       by_contra hno; exact hbst.2 (hgwo_2.1.1.2.2.1 b v0 hbW hv0W hble (hv0_least b hbW (by simpa [Pi0] using hno)))
      rcases hex with ⟨x,hxW,hpi⟩; have hxst := (hpi_lt_u0 x b hbW hbst hpi).2; rcases hsep x b hxW hxst hpi with ⟨hux,_⟩ | ⟨_,hbb⟩
      · exact hxst.2 (hgwo_1.1.1.2.2.1 x a hxW hu0W hxst.1 hux)
      · exact hbb.2 rfl
    · left; have hast : RS E R_1 a u0 := ⟨hale,hau⟩
      have hex : ∃ y,E y W_2/\Pi0 a y := by
       by_contra hno; exact hast.2 (hgwo_1.1.1.2.2.1 a u0 haW hu0W hale (hu0_least a haW (by simpa [Pi0] using hno)))
      rcases hex with ⟨y,hyW,hpi⟩
      have hby : b = y := by
       rcases hsep a y haW hast hpi with ⟨_,hby_le⟩ | ⟨haa,_⟩
       · by_contra hne; have hbst : RS E R_2 b v0 := ⟨hgwo_2.1.1.2.2.2 b y v0 hbW hyW hv0W hby_le (hpi_lt_v0 a y haW hast hpi).2.1, fun h=>(hpi_lt_v0 a y haW hast hpi).2.2 (hgwo_2.1.1.2.2.1 y v0 hyW hv0W (hpi_lt_v0 a y haW hast hpi).2.1 (h ▸ hby_le))⟩
         have hex' : ∃ x,E x W_1/\Pi0 x b := by
          by_contra hno; exact hbst.2 (hgwo_2.1.1.2.2.1 b v0 hbW hv0W hbst.1 (hv0_least b hbW (by simpa [Pi0] using hno)))
         rcases hex' with ⟨x,hxW,hpi'⟩; have hxst := (hpi_lt_u0 x b hbW hbst hpi').2; rcases hsep x b hxW hxst hpi' with ⟨hax,_⟩ | ⟨_,hbb⟩
         · have hyb := (hord a x y b hpi hpi').mp hax; exact hne (hgwo_2.1.1.2.2.1 b y hbW hyW hby_le hyb)
         · exact hbb.2 rfl
       · exact (haa.2 rfl).elim
      exact ⟨haW,hast,hby ▸ hpi⟩
  · intro hb; rcases gpk_pr hGPK a b with ⟨q,hq⟩; exact ⟨q,hq,(hf_cl' q).mpr fun Y hY=>hY q ⟨a,b,hq,hb⟩⟩
 have hf_dom : ∀ q,E q f_star->∃ x y,E x W_1/\RH E R_1 x u0/\E y W_2/\RH E R_2 y v0/\IP E x y q := by
  intro q hq
  have hB0P : GP E (fun ρ : Fin 7->M =>
   ∃ x y : M,IP E x y (ρ 0)/\E x (ρ 1)/\RH E (ρ 2) x (ρ 5) ∧
    E y (ρ 3)/\RH E (ρ 4) y (ρ 6)) :=
   GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.ma 1 3).and ((GP.rh 4 1 7).and ((GP.ma 0 5).and (GP.rh 6 0 8))))))
  rcases hB0P.cp hGPK ![W_1,R_1,W_2,R_2,u0,v0] with ⟨B0,hB0⟩
  have hqB0 : E q B0 := (hf_cl' q).mp hq B0 fun z ⟨x,y,hz,hxy⟩=>(hB0 z).mpr (by
   rcases hxy with ⟨hxW,hst,hpi⟩ | ⟨hx,hy⟩
   · exact ⟨x,y,hz,hxW,hst.1,(hpi_lt_v0 x y hxW hst hpi).1,(hpi_lt_v0 x y hxW hst hpi).2.1⟩
   · rw [hx,hy] at hz; exact ⟨u0,v0,hz,hu0W,hgwo_1.1.1.2.1 u0 hu0W,hv0W,hgwo_2.1.1.2.1 v0 hv0W⟩)
  rcases (hB0 q).mp hqB0 with ⟨x,y,hq',hxW,hxle,hyW,hyle⟩; exact ⟨x,y,hxW,hxle,hyW,hyle,hq'⟩
 have hiso_star : ISI E W_1 R_1 W_2 R_2 u0 v0 f_star := by
  refine ⟨hu0W,hv0W,hf_dom,?_,?_,?_⟩
  · intro x hxW hxle
    by_cases hxu : x = u0
    · subst hxu
      exact ⟨v0,⟨hv0W,hgwo_2.1.1.2.1 v0 hv0W,(hf_rel x v0).mpr (o2 ⟨rfl,rfl⟩)⟩,
       fun y ⟨_,_,hy⟩=>by rcases (hf_rel x y).mp hy with ⟨_,hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl⟩
    · have hst : RS E R_1 x u0 := ⟨hxle,hxu⟩
      have hex : ∃ y,E y W_2/\Pi0 x y := by
       by_contra hno; exact hst.2 (hgwo_1.1.1.2.2.1 x u0 hxW hu0W hxle (hu0_least x hxW (by simpa [Pi0] using hno)))
      rcases hex with ⟨y,hyW,hpi⟩
      exact ⟨y,⟨hyW,(hpi_lt_v0 x y hxW hst hpi).2.1,(hf_rel x y).mpr (o1 ⟨hxW,hst,hpi⟩)⟩,
       fun y' ⟨_,_,hy'⟩=>by
        rcases (hf_rel x y').mp hy' with ⟨_,_,hpi'⟩ | ⟨heq,_⟩
        · exact hfunc x y' y hpi' hpi
        · exact (hxu heq).elim⟩
  · intro y hyW hyle
    by_cases hyv : y = v0
    · subst hyv
      exact ⟨u0,⟨hu0W,hgwo_1.1.1.2.1 u0 hu0W,(hf_rel u0 y).mpr (o2 ⟨rfl,rfl⟩)⟩,
       fun x ⟨_,_,hx⟩=>by rcases (hf_rel x y).mp hx with ⟨hxW,hst,hpi⟩ | ⟨rfl,_⟩; exact ((hpi_lt_v0 x y hxW hst hpi).2.2 rfl).elim; rfl⟩
    · have hst : RS E R_2 y v0 := ⟨hyle,hyv⟩
      have hex : ∃ x,E x W_1/\Pi0 x y := by
       by_contra hno; exact hst.2 (hgwo_2.1.1.2.2.1 y v0 hyW hv0W hyle (hv0_least y hyW (by simpa [Pi0] using hno)))
      rcases hex with ⟨x,hxW,hpi⟩
      exact ⟨x,⟨hxW,(hpi_lt_u0 x y hyW hst hpi).2.1,(hf_rel x y).mpr (o1 ⟨hxW,(hpi_lt_u0 x y hyW hst hpi).2,hpi⟩)⟩,
       fun x' ⟨_,_,hx'⟩=>by
        rcases (hf_rel x' y).mp hx' with ⟨_,_,hpi'⟩ | ⟨_,heq⟩
        · exact hinj x' x y hpi' hpi
        · exact (hyv heq).elim⟩
  · intro x_1 x_2 y_1 y_2 h1 h2
    rcases (hf_rel x_1 y_1).mp h1 with ⟨hx1,hst1,hpi1⟩ | ⟨rfl,rfl⟩ <;>
    rcases (hf_rel x_2 y_2).mp h2 with ⟨hx2,hst2,hpi2⟩ | ⟨rfl,rfl⟩
    · exact hord x_1 x_2 y_1 y_2 hpi1 hpi2
    · exact ⟨fun _=>(hpi_lt_v0 x_1 y_1 hx1 hst1 hpi1).2.1,fun _=>hst1.1⟩
    · have ⟨hy2,hyst2⟩ := hpi_lt_v0 x_2 y_2 hx2 hst2 hpi2; exact ⟨fun h=>(hst2.2 (hgwo_1.1.1.2.2.1 x_2 x_1 hx2 hu0W hst2.1 h)).elim, fun h=>(hyst2.2 (hgwo_2.1.1.2.2.1 y_2 y_1 hy2 hv0W hyst2.1 h)).elim⟩
    · exact ⟨fun _=>hgwo_2.1.1.2.1 _ hv0W,fun _=>hgwo_1.1.1.2.1 _ hu0W⟩
 exact hu0_no' ⟨v0,hv0W,f_star,hiso_star⟩
lemma gpk_dua (hGPK : IsGPKInftyPlusModel M E)
 {L rL a b c W rW w_1 w_2 gx_1 gy_1 gz_1 gx_2 gy_2 gz_2 : M}
 (hcl : ICL E L rL) (hgwo : GWO E W rW)
 (hw12 : RH E rW w_1 w_2)
 (hs1 : DSU E L rL a b c W rW w_1 gx_1 gy_1 gz_1)
 (hs2 : DSU E L rL a b c W rW w_2 gx_2 gy_2 gz_2) :
 ∀ u : M,E u W->RH E rW u w_1 →
  (∀ t_1 t_2 : M,RH E gx_1 u t_1->RH E gx_2 u t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gy_1 u t_1->RH E gy_2 u t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gz_1 u t_1->RH E gz_2 u t_2->t_1 = t_2) := by
 refine dsu_ag (gpk_we hGPK) hcl hgwo.1.1 hgwo.1.2.1 hs1 hs2 hw12 ?_; intro hex
 have hP : DP E (fun ρ : Fin 9->M =>
  RH E (ρ 1) (ρ 0) (ρ 2) ∧
  ∃ t_1 t_2 : M,((RH E (ρ 3) (ρ 0) t_1/\RH E (ρ 4) (ρ 0) t_2) ∨ (RH E (ρ 5) (ρ 0) t_1/\RH E (ρ 6) (ρ 0) t_2) ∨ (RH E (ρ 7) (ρ 0) t_1/\RH E (ρ 8) (ρ 0) t_2))/\t_1 ≠ t_2) :=
  ((GP.rh 1 0 2).td).and (DP.ex (DP.ex (((((GP.rh 5 2 1).td).and ((GP.rh 6 2 0).td)).or ((((GP.rh 7 2 1).td).and ((GP.rh 8 2 0).td)).or (((GP.rh 9 2 1).td).and ((GP.rh 10 2 0).td)))).and (DP.not (DP.eq 1 0)))))
 rcases gpk_min hGPK hgwo hP ![rW,w_1,gx_1,gx_2,gy_1,gy_2,gz_1,gz_2] (by simpa using hex) with
  ⟨m,hmW,hm,hleast⟩
 rcases (by simpa using hm : RH E rW m w_1/\∃ t_1 t_2,((RH E gx_1 m t_1/\RH E gx_2 m t_2) ∨
  (RH E gy_1 m t_1/\RH E gy_2 m t_2)\/(RH E gz_1 m t_1/\RH E gz_2 m t_2))/\t_1 ≠ t_2) with
  ⟨hmle,hmd⟩
 exact ⟨m,⟨hmW,hmle,hmd⟩,fun v hvW hvle hvd=>hleast v hvW (by dsimp; exact ⟨hvle,hvd⟩)⟩
lemma gpk_dsa (hGPK : IsGPKInftyPlusModel M E)
 {L rL a b c W rW gx gy gz : M}
 (hcl : ICL E L rL) (hgwo : GWO E W rW)
 (hsp : DS E L rL a b c W rW gx gy gz) :
 ∀ v u : M,E v W->E u W->RH E rW v u →
  (∀ tv tu : M,RH E gx v tv->RH E gx u tu->RH E rL tu tv) ∧
  (∀ tv tu : M,RH E gy v tv->RH E gy u tu->RH E rL tu tv) ∧
  (∀ tv tu : M,RH E gz v tv->RH E gz u tu->RH E rL tu tv) := by
 refine ds_an (gpk_we hGPK) hcl hgwo.1.1 hgwo.1.2.1 hsp ?_; intro v _ hex
 have hP : DP E (fun ρ : Fin 7->M =>
  RH E (ρ 1) (ρ 2) (ρ 0) ∧
  ∃ tv tu : M,((RH E (ρ 3) (ρ 2) tv/\RH E (ρ 3) (ρ 0) tu) ∨ (RH E (ρ 4) (ρ 2) tv/\RH E (ρ 4) (ρ 0) tu) ∨ (RH E (ρ 5) (ρ 2) tv/\RH E (ρ 5) (ρ 0) tu))/\¬ RH E (ρ 6) tu tv) :=
  ((GP.rh 1 2 0).td).and (DP.ex (DP.ex (((((GP.rh 5 4 1).td).and ((GP.rh 5 2 0).td)).or ((((GP.rh 6 4 1).td).and ((GP.rh 6 2 0).td)).or (((GP.rh 7 4 1).td).and ((GP.rh 7 2 0).td)))).and (DP.not ((GP.rh 8 0 1).td)))))
 rcases gpk_min hGPK hgwo hP ![rW,v,gx,gy,gz,rL] (by simpa using hex) with
  ⟨m,hmW,hm,hleast⟩
 rcases (by simpa using hm : RH E rW v m/\∃ tv tu,((RH E gx v tv/\RH E gx m tu) ∨
  (RH E gy v tv/\RH E gy m tu)\/(RH E gz v tv/\RH E gz m tu))/\¬ RH E rL tu tv) with
  ⟨hmle,hmd⟩
 exact ⟨m,⟨hmW,hmle,hmd⟩,fun w hwW hwle hwd=>hleast w hwW (by dsimp; exact ⟨hwle,hwd⟩)⟩
lemma gpk_dsi (hGPK : IsGPKInftyPlusModel M E)
 {L rL a b c W_1 R_1 W_2 R_2 gx_1 gy_1 gz_1 gx_2 gy_2 gz_2 : M}
 (hcl : ICL E L rL)
 (hgwo_1 : GWO E W_1 R_1) (hgwo_2 : GWO E W_2 R_2)
 (hsp_1 : DS E L rL a b c W_1 R_1 gx_1 gy_1 gz_1)
 (hsp_2 : DS E L rL a b c W_2 R_2 gx_2 gy_2 gz_2) :
 ∀ u v : M,(∃ f : M,ISI E W_1 R_1 W_2 R_2 u v f) →
  (∀ t_1 t_2 : M,RH E gx_1 u t_1->RH E gx_2 v t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gy_1 u t_1->RH E gy_2 v t_2->t_1 = t_2) ∧
  (∀ t_1 t_2 : M,RH E gz_1 u t_1->RH E gz_2 v t_2->t_1 = t_2) := by
 have hwe := gpk_we hGPK; have ⟨hdom,hfunc,hinj,hord,hdown1,hdown2,_⟩ := gpk_gwc hGPK hgwo_1 hgwo_2; by_contra hbad
 have hex : ∃ u,E u W_1/\∃ v t_1 t_2,(∃ f,ISI E W_1 R_1 W_2 R_2 u v f) ∧
  ((RH E gx_1 u t_1/\RH E gx_2 v t_2) ∨ (RH E gy_1 u t_1/\RH E gy_2 v t_2) ∨
   (RH E gz_1 u t_1/\RH E gz_2 v t_2))/\t_1 ≠ t_2 := by
  by_contra hno; apply hbad; intro u v hpi; have huW := (hdom u v hpi).1; exact ⟨fun t_1 t_2 h1 h2=>by_contra fun hn=>hno ⟨u,huW,v,t_1,t_2,hpi,o1 ⟨h1,h2⟩,hn⟩, fun t_1 t_2 h1 h2=>by_contra fun hn=>hno ⟨u,huW,v,t_1,t_2,hpi,o2 (o1 ⟨h1,h2⟩),hn⟩, fun t_1 t_2 h1 h2=>by_contra fun hn=>hno ⟨u,huW,v,t_1,t_2,hpi,o2 (o2 ⟨h1,h2⟩),hn⟩⟩
 have hIsoDef : DP E (fun ρ : Fin 7->M=>ISI E (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6)) := (SP.iisi (E := E) (τ := ![1,3,1,3,0,0,3]) 0 1 2 3 4 5 6 rfl ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩).td
 have hP : DP E (fun ρ : Fin 11->M =>
  ∃ v t_1 t_2 : M,(∃ f : M,ISI E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0) v f) ∧
   ((RH E (ρ 5) (ρ 0) t_1/\RH E (ρ 6) v t_2) ∨ (RH E (ρ 7) (ρ 0) t_1/\RH E (ρ 8) v t_2) ∨ (RH E (ρ 9) (ρ 0) t_1/\RH E (ρ 10) v t_2))/\t_1 ≠ t_2) :=
  DP.ex (DP.ex (DP.ex ((DP.ex (hIsoDef.rename ![5,6,7,8,4,3,0])).and (((((GP.rh 8 3 1).td).and ((GP.rh 9 2 0).td)).or ((((GP.rh 10 3 1).td).and ((GP.rh 11 2 0).td)).or (((GP.rh 12 3 1).td).and ((GP.rh 13 2 0).td)))).and (DP.not (DP.eq 1 0))))))
 rcases gpk_min hGPK hgwo_1 hP ![W_1,R_1,W_2,R_2,gx_1,gx_2,gy_1,gy_2,gz_1,gz_2] (by simpa using hex) with
  ⟨u,huW,hm,hleast⟩
 rcases (by simpa using hm : ∃ v t_1 t_2,(∃ f,ISI E W_1 R_1 W_2 R_2 u v f) ∧
  ((RH E gx_1 u t_1/\RH E gx_2 v t_2) ∨ (RH E gy_1 u t_1/\RH E gy_2 v t_2) ∨
   (RH E gz_1 u t_1/\RH E gz_2 v t_2))/\t_1 ≠ t_2) with
  ⟨v,t_1,t_2,hpi,hcases,hne⟩
 have hvW := (hdom u v hpi).2
 have hprev : ∀ u' v',E u' W_1->RS E R_1 u' u->(∃ f,ISI E W_1 R_1 W_2 R_2 u' v' f) →
  (∀ s_1 s_2,RH E gx_1 u' s_1->RH E gx_2 v' s_2->s_1 = s_2) ∧
  (∀ s_1 s_2,RH E gy_1 u' s_1->RH E gy_2 v' s_2->s_1 = s_2) ∧
  (∀ s_1 s_2,RH E gz_1 u' s_1->RH E gz_2 v' s_2->s_1 = s_2) := fun u' v' hu'W hst hpi'=>by
  have hnot : ¬ ∃ w s_1 s_2,(∃ f,ISI E W_1 R_1 W_2 R_2 u' w f) ∧
   ((RH E gx_1 u' s_1/\RH E gx_2 w s_2) ∨ (RH E gy_1 u' s_1/\RH E gy_2 w s_2) ∨
    (RH E gz_1 u' s_1/\RH E gz_2 w s_2))/\s_1 ≠ s_2 := fun hb =>
   hst.2 (hgwo_1.1.1.2.2.1 u' u hu'W huW hst.1 (hleast u' hu'W (by simpa using hb)))
  exact ⟨fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨v',s_1,s_2,hpi',o1 ⟨h1,h2⟩,hn⟩, fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨v',s_1,s_2,hpi',o2 (o1 ⟨h1,h2⟩),hn⟩, fun s_1 s_2 h1 h2=>by_contra fun hn=>hnot ⟨v',s_1,s_2,hpi',o2 (o2 ⟨h1,h2⟩),hn⟩⟩
 rcases o_tri hgwo_1.1.1 hgwo_1.1.2.1 huW with h0 | ⟨u',hu'W,his⟩ | hlim
 · have hv0 : ILe E W_2 R_2 v := ⟨hvW,fun v' hv'W=>by
    rcases hgwo_2.1.2.1 v v' hvW hv'W with h | h
    · exact h
    · rcases hdown2 u v' v hv'W h hpi with ⟨u',hu'W,hpi'⟩
      exact (hord u u' v v' hpi hpi').mp (h0.2 u' hu'W)⟩
   rcases hsp_1.2.2.2.1 u h0 with ⟨ha1,hb1,hc1⟩; rcases hsp_2.2.2.2.1 v hv0 with ⟨ha2,hb2,hc2⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hne ((rh_uq hwe hsp_1.1 h1 ha1).trans (rh_uq hwe hsp_2.1 h2 ha2).symm)
   · exact hne ((rh_uq hwe hsp_1.2.1 h1 hb1).trans (rh_uq hwe hsp_2.2.1 h2 hb2).symm)
   · exact hne ((rh_uq hwe hsp_1.2.2.1 h1 hc1).trans (rh_uq hwe hsp_2.2.2.1 h2 hc2).symm)
 · rcases hdown1 u' u v hu'W his.2.2.1.1 hpi with ⟨v',hv'W,hpi'⟩
   have his2 : IM E W_2 R_2 v' v := ⟨hv'W,hvW,⟨(hord u' u v' v hpi' hpi).mp his.2.2.1.1,fun heq=>his.2.2.1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩,
    fun w hwW hst=>by
     rcases hgwo_2.1.2.1 v w hvW hwW with h | h
     · exact h
     · rcases hdown2 u w v hwW h hpi with ⟨u'',hu''W,hpi''⟩
       exact (hord u u'' v w hpi hpi'').mp (his.2.2.2 u'' hu''W ⟨(hord u' u'' v' w hpi' hpi'').mpr hst.1,fun heq=>hst.2 (hfunc u' v' w hpi' (heq ▸ hpi''))⟩)⟩
   rcases hsp_1.1.2 u' hu'W with ⟨x1,⟨_,hx1⟩,_⟩; rcases hsp_1.2.1.2 u' hu'W with ⟨y1,⟨_,hy1⟩,_⟩; rcases hsp_1.2.2.1.2 u' hu'W with ⟨z1,⟨_,hz1⟩,_⟩; rcases hsp_2.1.2 v' hv'W with ⟨x2,⟨_,hx2⟩,_⟩; rcases hsp_2.2.1.2 v' hv'W with ⟨y2,⟨_,hy2⟩,_⟩; rcases hsp_2.2.2.1.2 v' hv'W with ⟨z2,⟨_,hz2⟩,_⟩; rcases hprev u' v' hu'W his.2.2.1 hpi' with ⟨px,py,pz⟩; rw [← px x1 x2 hx1 hx2] at hx2; rw [← py y1 y2 hy1 hy2] at hy2; rw [← pz z1 z2 hz1 hz2] at hz2; rcases hsp_1.1.2 u huW with ⟨x1',⟨_,hx1'⟩,_⟩; rcases hsp_1.2.1.2 u huW with ⟨y1',⟨_,hy1'⟩,_⟩; rcases hsp_1.2.2.1.2 u huW with ⟨z1',⟨_,hz1'⟩,_⟩; rcases hsp_2.1.2 v hvW with ⟨x2',⟨_,hx2'⟩,_⟩; rcases hsp_2.2.1.2 v hvW with ⟨y2',⟨_,hy2'⟩,_⟩; rcases hsp_2.2.2.1.2 v hvW with ⟨z2',⟨_,hz2'⟩,_⟩
   have hst1 := hsp_1.2.2.2.2.1 u' u hu'W huW his x1 y1 z1 x1' y1' z1' hx1 hy1 hz1 hx1' hy1' hz1'; have hst2 := hsp_2.2.2.2.2.1 v' v hv'W hvW his2 x1 y1 z1 x2' y2' z2' hx2 hy2 hz2 hx2' hy2' hz2'; rcases ss_uq hcl.1 hst1 hst2 with ⟨rfl,rfl,rfl⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hne ((rh_uq hwe hsp_1.1 h1 hx1').trans (rh_uq hwe hsp_2.1 h2 hx2').symm)
   · exact hne ((rh_uq hwe hsp_1.2.1 h1 hy1').trans (rh_uq hwe hsp_2.2.1 h2 hy2').symm)
   · exact hne ((rh_uq hwe hsp_1.2.2.1 h1 hz1').trans (rh_uq hwe hsp_2.2.2.1 h2 hz2').symm)
 · have hlim2 : IL E W_2 R_2 v := ⟨hvW,
    by rcases hlim.2.1 with ⟨u',hu'W,hst⟩; rcases hdown1 u' u v hu'W hst.1 hpi with ⟨v',hv'W,hpi'⟩
       exact ⟨v',hv'W,(hord u' u v' v hpi' hpi).mp hst.1,fun heq=>hst.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩,
    fun v' hv'W hst his2=>by
     rcases hdown2 u v' v hv'W hst.1 hpi with ⟨u',hu'W,hpi'⟩; have hu'st : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst.1,fun heq=>hst.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; refine hlim.2.2 u' hu'W hu'st ⟨hu'W,huW,hu'st,fun u'' hu''W hu''st=>?_⟩; rcases hgwo_1.1.2.1 u u'' huW hu''W with h | h
     · exact h
     · rcases hdown1 u'' u v hu''W h hpi with ⟨v'',hv''W,hpi''⟩
       exact (hord u u'' v v'' hpi hpi'').mpr (his2.2.2.2 v'' hv''W ⟨(hord u' u'' v' v'' hpi' hpi'').mp hu''st.1,fun heq=>hu''st.2 (hinj u' u'' v' hpi' (heq ▸ hpi''))⟩)⟩
   rcases hsp_1.2.2.2.2.2 u huW hlim with ⟨hlx1,hly1,hlz1⟩; rcases hsp_2.2.2.2.2.2 v hvW hlim2 with ⟨hlx2,hly2,hlz2⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
   · have ht1L := (rh_cod hwe hsp_1.1 h1).2; have ht2L := (rh_cod hwe hsp_2.1 h2).2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L
      ((hlx2 t_2 h2).2 t_1 ht1L fun v' hv'W hst2 tv2 htv2=>by
       rcases hdown2 u v' v hv'W hst2.1 hpi with ⟨u',hu'W,hpi'⟩; have hst1 : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst2.1,fun heq=>hst2.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; rcases hsp_1.1.2 u' hu'W with ⟨tv1,⟨_,htv1⟩,_⟩
       rw [← (hprev u' v' hu'W hst1 hpi').1 tv1 tv2 htv1 htv2]; exact (hlx1 t_1 h1).1 u' hu'W hst1 tv1 htv1)
      ((hlx1 t_1 h1).2 t_2 ht2L fun u' hu'W hst1 tv1 htv1=>by
       rcases hdown1 u' u v hu'W hst1.1 hpi with ⟨v',hv'W,hpi'⟩; have hst2 : RS E R_2 v' v := ⟨(hord u' u v' v hpi' hpi).mp hst1.1,fun heq=>hst1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩; rcases hsp_2.1.2 v' hv'W with ⟨tv2,⟨_,htv2⟩,_⟩
       rw [(hprev u' v' hu'W hst1 hpi').1 tv1 tv2 htv1 htv2]; exact (hlx2 t_2 h2).1 v' hv'W hst2 tv2 htv2))
   · have ht1L := (rh_cod hwe hsp_1.2.1 h1).2; have ht2L := (rh_cod hwe hsp_2.2.1 h2).2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L
      ((hly2 t_2 h2).2 t_1 ht1L fun v' hv'W hst2 tv2 htv2=>by
       rcases hdown2 u v' v hv'W hst2.1 hpi with ⟨u',hu'W,hpi'⟩; have hst1 : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst2.1,fun heq=>hst2.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; rcases hsp_1.2.1.2 u' hu'W with ⟨tv1,⟨_,htv1⟩,_⟩
       rw [← (hprev u' v' hu'W hst1 hpi').2.1 tv1 tv2 htv1 htv2]; exact (hly1 t_1 h1).1 u' hu'W hst1 tv1 htv1)
      ((hly1 t_1 h1).2 t_2 ht2L fun u' hu'W hst1 tv1 htv1=>by
       rcases hdown1 u' u v hu'W hst1.1 hpi with ⟨v',hv'W,hpi'⟩; have hst2 : RS E R_2 v' v := ⟨(hord u' u v' v hpi' hpi).mp hst1.1,fun heq=>hst1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩; rcases hsp_2.2.1.2 v' hv'W with ⟨tv2,⟨_,htv2⟩,_⟩
       rw [(hprev u' v' hu'W hst1 hpi').2.1 tv1 tv2 htv1 htv2]; exact (hly2 t_2 h2).1 v' hv'W hst2 tv2 htv2))
   · have ht1L := (rh_cod hwe hsp_1.2.2.1 h1).2; have ht2L := (rh_cod hwe hsp_2.2.2.1 h2).2
     exact hne (hcl.1.2.2.1 t_1 t_2 ht1L ht2L
      ((hlz2 t_2 h2).2 t_1 ht1L fun v' hv'W hst2 tv2 htv2=>by
       rcases hdown2 u v' v hv'W hst2.1 hpi with ⟨u',hu'W,hpi'⟩; have hst1 : RS E R_1 u' u := ⟨(hord u' u v' v hpi' hpi).mpr hst2.1,fun heq=>hst2.2 (hfunc u' v' v hpi' (heq ▸ hpi))⟩; rcases hsp_1.2.2.1.2 u' hu'W with ⟨tv1,⟨_,htv1⟩,_⟩
       rw [← (hprev u' v' hu'W hst1 hpi').2.2 tv1 tv2 htv1 htv2]; exact (hlz1 t_1 h1).1 u' hu'W hst1 tv1 htv1)
      ((hlz1 t_1 h1).2 t_2 ht2L fun u' hu'W hst1 tv1 htv1=>by
       rcases hdown1 u' u v hu'W hst1.1 hpi with ⟨v',hv'W,hpi'⟩; have hst2 : RS E R_2 v' v := ⟨(hord u' u v' v hpi' hpi).mp hst1.1,fun heq=>hst1.2 (hinj u' u v' hpi' (heq ▸ hpi))⟩; rcases hsp_2.2.2.1.2 v' hv'W with ⟨tv2,⟨_,htv2⟩,_⟩
       rw [(hprev u' v' hu'W hst1 hpi').2.2 tv1 tv2 htv1 htv2]; exact (hlz2 t_2 h2).1 v' hv'W hst2 tv2 htv2))
lemma gpk_gcl (hGPK : IsGPKInftyPlusModel M E)
 {L rL W rW W_0 : M} (hcl : ICL E L rL) (hgwo : GWO E W rW)
 (hW0W : IS E W_0 W)
 (hW0down : ∀ u v,E u W->E v W_0->RH E rW u v->E u W_0)
 {n : ℕ} {Φ : (Fin (n + 2)->M)->Prop} (hΦdef : DP E Φ) (par : Fin n->M)
 (htot : ∀ u,E u W_0->∃! t,E t L/\Φ (Fin.cons u (Fin.cons t par)))
 (hanti : ∀ u v tu tv,E u W_0->E v W_0->RH E rW u v → Φ (Fin.cons u (Fin.cons tu par))->Φ (Fin.cons v (Fin.cons tv par))->RH E rL tv tu)
 (hlim_glb : ∀ u tu,E u W_0->IL E W rW u->Φ (Fin.cons u (Fin.cons tu par)) → ∀ s,E s L->(∀ v tv,E v W->RS E rW v u->Φ (Fin.cons v (Fin.cons tv par))->RH E rL s tv) → RH E rL s tu) :
 ∃ G : M,
  (∀ p,E p G->∃ u t,E u W_0/\E t L/\IP E u t p/\Φ (Fin.cons u (Fin.cons t par))) ∧
  (∀ u t,RH E G u t↔E u W_0/\E t L/\Φ (Fin.cons u (Fin.cons t par))) := by
 have hwe := gpk_we hGPK
 have hGP : DP E (fun ρ : Fin (n + 3)->M =>
  ∃ u t : M,E u (ρ 1)/\E t (ρ 2)/\IP E u t (ρ 0) ∧
   Φ (Fin.cons u (Fin.cons t (fun i=>ρ i.succ.succ.succ)))) := by
  let ren : Fin (n + 2)->Fin (n + 5) := Fin.cons 1 (Fin.cons 0 (fun i=>i.succ.succ.succ.succ.succ))
  have hΦ' : DP E (fun ρ : Fin (n + 5)->M =>
   Φ (Fin.cons (ρ 1) (Fin.cons (ρ 0) (fun i=>ρ i.succ.succ.succ.succ.succ)))) :=
   (hΦdef.rename ren).congr fun ρ=>by
    have : ρ ∘ ren = Fin.cons (ρ 1) (Fin.cons (ρ 0) (fun i=>ρ i.succ.succ.succ.succ.succ)) := by
     funext i; refine Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
    rw [this]
  exact (DP.ex (DP.ex ((DP.ma 1 3).and ((DP.ma 0 4).and (((GP.ip 1 0 2).td).and hΦ'))))).congr fun _=>Iff.rfl
 rcases hGP.closure hGPK (Fin.cons W_0 (Fin.cons L par)) with ⟨G,hGcl⟩
 have hGcl' : ∀ q,E q G↔∀ Y : M,
  (∀ z,(∃ u t,E u W_0/\E t L/\IP E u t z/\Φ (Fin.cons u (Fin.cons t par)))->E z Y) →
  E q Y := hGcl
 have hProdP : GP E (fun ρ : Fin 3->M=>∃ u t : M,E u (ρ 1)/\E t (ρ 2)/\IP E u t (ρ 0)) := GP.ex (GP.ex ((GP.ma 1 3).and ((GP.ma 0 4).and (GP.ip 1 0 2)))); rcases hProdP.cp hGPK ![W_0,L] with ⟨WL,hWL⟩
 have hG_sub_WL : ∀ q,E q G->∃ u t,E u W_0/\E t L/\IP E u t q := fun q hq=>by
  have hqWL := (hGcl' q).mp hq WL fun z ⟨u,t,hu,ht,hz,_⟩=>(hWL z).mpr ⟨u,t,hu,ht,hz⟩; exact (hWL q).mp hqWL
 have hG_exact : ∀ u t',RH E G u t'->E u W_0/\E t' L/\Φ (Fin.cons u (Fin.cons t' par)) := by
  rintro u t' ⟨q,hq,hmq⟩; rcases hG_sub_WL q hmq with ⟨u',t'',huW0,ht'L,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; rcases htot u huW0 with ⟨tu,⟨htuL,hΦu⟩,_⟩; have huW := hW0W u huW0
  have hge : RH E rL tu t' := by
   by_cases hgt : ∃ v,E v W_0/\RS E rW u v
   · rcases hgt with ⟨v,hvW0,huv⟩; rcases hgwo.2 u huW ⟨v,hW0W v hvW0,huv⟩ with ⟨su,hisu⟩
     have hBP : GP E (fun ρ : Fin 6->M =>
      ∃ x y : M,IP E x y (ρ 0) ∧
       ((RH E (ρ 1) x (ρ 3)/\RH E (ρ 2) (ρ 4) y) ∨ RH E (ρ 1) (ρ 5) x)) :=
      GP.ex (GP.ex ((GP.ip 1 0 2).and (((GP.rh 3 1 5).and (GP.rh 4 6 0)).or (GP.rh 3 7 1))))
     rcases hBP.cp hGPK ![rW,rL,u,tu,su] with ⟨B,hB⟩
     have hqB : E q B := (hGcl' q).mp hmq B fun z ⟨x,y,hxW0,_,hz,hΦx⟩=>(hB z).mpr (by
      rcases hgwo.1.2.1 x u (hW0W x hxW0) huW with hxu | hux
      · exact ⟨x,y,hz,o1 ⟨hxu,hanti x u y tu hxW0 huW0 hxu hΦx hΦu⟩⟩
      · by_cases heq : u = x
        · exact ⟨x,y,hz,o1 ⟨heq ▸ hgwo.1.1.2.1 u huW,hanti x u y tu hxW0 huW0 (heq ▸ hgwo.1.1.2.1 u huW) hΦx hΦu⟩⟩
        · exact ⟨x,y,hz,o2 (hisu.2.2.2 x (hW0W x hxW0) ⟨hux,heq⟩)⟩)
     rcases (hB q).mp hqB with ⟨x,y,hq'',⟨_,hle⟩ | hsule⟩
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact hle
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact (hisu.2.2.1.2 (hgwo.1.1.2.2.1 u su huW hisu.2.1 hisu.2.2.1.1 hsule)).elim
   · push Not at hgt; have hBP : GP E (fun ρ : Fin 3->M=>∃ x y : M,IP E x y (ρ 0)/\RH E (ρ 1) (ρ 2) y) := GP.ex (GP.ex ((GP.ip 1 0 2).and (GP.rh 3 4 0))); rcases hBP.cp hGPK ![rL,tu] with ⟨B,hB⟩
     have hqB : E q B := (hGcl' q).mp hmq B fun z ⟨x,y,hxW0,_,hz,hΦx⟩=>(hB z).mpr (by
      have hxu : RH E rW x u := by
       rcases hgwo.1.2.1 x u (hW0W x hxW0) huW with h | h
       · exact h
       · by_cases heq : u = x
         · rw [heq]; exact hgwo.1.1.2.1 x (hW0W x hxW0)
         · exact (hgt x hxW0 ⟨h,heq⟩).elim
      exact ⟨x,y,hz,hanti x u y tu hxW0 huW0 hxu hΦx hΦu⟩)
     rcases (hB q).mp hqB with ⟨x,y,hq'',hle⟩; rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact hle
  have hle : RH E rL t' tu := by
   rcases o_tri hgwo.1.1 hgwo.1.2.1 huW with h0 | ⟨p,hpW,hisp⟩ | hlim
   · have hBP : GP E (fun ρ : Fin 3->M=>∃ x y : M,IP E x y (ρ 0)/\RH E (ρ 1) y (ρ 2)) := GP.ex (GP.ex ((GP.ip 1 0 2).and (GP.rh 3 0 4))); rcases hBP.cp hGPK ![rL,tu] with ⟨B,hB⟩
     have hqB : E q B := (hGcl' q).mp hmq B fun z ⟨x,y,hxW0,_,hz,hΦx⟩=>(hB z).mpr
      ⟨x,y,hz,hanti u x tu y huW0 hxW0 (h0.2 x (hW0W x hxW0)) hΦu hΦx⟩
     rcases (hB q).mp hqB with ⟨x,y,hq'',hle'⟩; rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact hle'
   · have hBP : GP E (fun ρ : Fin 6->M =>
      ∃ x y : M,IP E x y (ρ 0) ∧
       (RH E (ρ 1) x (ρ 3)\/(RH E (ρ 1) (ρ 4) x/\RH E (ρ 2) y (ρ 5)))) :=
      GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.rh 3 1 5).or ((GP.rh 3 6 1).and (GP.rh 4 0 7)))))
     rcases hBP.cp hGPK ![rW,rL,p,u,tu] with ⟨B,hB⟩
     have hqB : E q B := (hGcl' q).mp hmq B fun z ⟨x,y,hxW0,_,hz,hΦx⟩=>(hB z).mpr (by
      rcases hgwo.1.2.1 x p (hW0W x hxW0) hpW with hxp | hpx
      · exact ⟨x,y,hz,o1 hxp⟩
      · by_cases heq : p = x
        · exact ⟨x,y,hz,o1 (heq ▸ hgwo.1.1.2.1 p hpW)⟩
        · have hux := hisp.2.2.2 x (hW0W x hxW0) ⟨hpx,heq⟩
          exact ⟨x,y,hz,o2 ⟨hux,hanti u x tu y huW0 hxW0 hux hΦu hΦx⟩⟩)
     rcases (hB q).mp hqB with ⟨x,y,hq'',hup | ⟨_,hle'⟩⟩
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact (hisp.2.2.1.2 (hgwo.1.1.2.2.1 p u hpW huW hisp.2.2.1.1 hup)).elim
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact hle'
   · refine hlim_glb u tu huW0 hlim hΦu t' ht'L fun v tv hvW hvu hΦv=>?_; have hvW0 := hW0down v u hvW huW0 hvu.1; rcases hgwo.2 v hvW ⟨u,huW,hvu⟩ with ⟨sv,hisv⟩
     have hBP : GP E (fun ρ : Fin 6->M =>
      ∃ x y : M,IP E x y (ρ 0) ∧
       (RH E (ρ 1) x (ρ 3)\/(RH E (ρ 1) (ρ 4) x/\RH E (ρ 2) y (ρ 5)))) :=
      GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.rh 3 1 5).or ((GP.rh 3 6 1).and (GP.rh 4 0 7)))))
     rcases hBP.cp hGPK ![rW,rL,v,sv,tv] with ⟨B,hB⟩
     have hqB : E q B := (hGcl' q).mp hmq B fun z ⟨x,y,hxW0,_,hz,hΦx⟩=>(hB z).mpr (by
      rcases hgwo.1.2.1 x v (hW0W x hxW0) hvW with hxv | hvx
      · exact ⟨x,y,hz,o1 hxv⟩
      · by_cases heq : v = x
        · exact ⟨x,y,hz,o1 (heq ▸ hgwo.1.1.2.1 v hvW)⟩
        · exact ⟨x,y,hz,o2 ⟨hisv.2.2.2 x (hW0W x hxW0) ⟨hvx,heq⟩,hanti v x tv y hvW0 hxW0 hvx hΦv hΦx⟩⟩)
     rcases (hB q).mp hqB with ⟨x,y,hq'',huv | ⟨_,hle'⟩⟩
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact (hvu.2 (hgwo.1.1.2.2.1 v u hvW huW hvu.1 huv)).elim
     · rcases ip_inj hwe hq hq'' with ⟨rfl,rfl⟩; exact hle'
  have hteq : t' = tu := hcl.1.2.2.1 t' tu ht'L htuL hle hge; exact ⟨huW0,ht'L,hteq ▸ hΦu⟩
 refine ⟨G,fun p hp=>?_,fun u t=>⟨hG_exact u t,fun ⟨hu,ht,hΦ⟩=>by
  rcases gpk_pr hGPK u t with ⟨q,hq⟩
  exact ⟨q,hq,(hGcl' q).mpr fun Y hY=>hY q ⟨u,t,hu,ht,hq,hΦ⟩⟩⟩⟩
 rcases hG_sub_WL p hp with ⟨u,t,hu,ht,hpu⟩; have ⟨_,_,hΦ⟩ := hG_exact u t ⟨p,hpu,hp⟩; exact ⟨u,t,hu,ht,hpu,hΦ⟩
private def pick3 {α : Type u} (c : Fin 3) (x y z : α) : α :=
 match c with | 0=>x | 1=>y | 2=>z
lemma gpk_dse (hGPK : IsGPKInftyPlusModel M E)
 {L rL a b c W rW : M}
 (hcl : ICL E L rL) (haL : E a L) (hbL : E b L) (hcL : E c L)
 (hgwo : GWO E W rW) :
 ∃ gx gy gz : M,DS E L rL a b c W rW gx gy gz := by
 have hwe := gpk_we hGPK
 have hUpDef : DP E (fun ρ : Fin 11->M =>
  DSU E (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10)) :=
  (SP.idsu (E := E) (τ := ![1,3,0,0,0,1,3,0,3,3,3]) 0 1 2 3 4 5 6 7 8 9 10 ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩).td
 have hpick_mem : ∀ (cIdx : Fin 3) (x y z : M),pick3 cIdx x y z = x\/pick3 cIdx x y z = y\/pick3 cIdx x y z = z :=
  fun cIdx x y z=>by fin_cases cIdx <;> simp [pick3]
 have hspv_anti : ∀ v gx gy gz,E v W->DSU E L rL a b c W rW v gx gy gz →
  ∀ u_1 u_2,E u_1 W->E u_2 W->RH E rW u_1 u_2->RH E rW u_2 v →
   (∀ t1 t2,RH E gx u_1 t1->RH E gx u_2 t2->RH E rL t2 t1) ∧
   (∀ t1 t2,RH E gy u_1 t1->RH E gy u_2 t2->RH E rL t2 t1) ∧
   (∀ t1 t2,RH E gz u_1 t1->RH E gz u_2 t2->RH E rL t2 t1) := by
  intro v gx gy gz hvW hspv u_1 u_2 hu_1W hu_2W h12 h2v; by_contra hbad
  have hP : DP E (fun ρ : Fin 8->M =>
   RH E (ρ 1) (ρ 2) (ρ 0)/\RH E (ρ 1) (ρ 0) (ρ 3) ∧
   ∃ t1 t2 : M,((RH E (ρ 4) (ρ 2) t1/\RH E (ρ 4) (ρ 0) t2) ∨ (RH E (ρ 5) (ρ 2) t1/\RH E (ρ 5) (ρ 0) t2) ∨ (RH E (ρ 6) (ρ 2) t1/\RH E (ρ 6) (ρ 0) t2))/\¬ RH E (ρ 7) t2 t1) :=
   ((GP.rh 1 2 0).td).and (((GP.rh 1 0 3).td).and (DP.ex (DP.ex (((((GP.rh 6 4 1).td).and ((GP.rh 6 2 0).td)).or ((((GP.rh 7 4 1).td).and ((GP.rh 7 2 0).td)).or (((GP.rh 8 4 1).td).and ((GP.rh 8 2 0).td)))).and (DP.not ((GP.rh 9 0 1).td))))))
  have hex : ∃ u,E u W/\RH E rW u_1 u/\RH E rW u v ∧
   ∃ t1 t2,((RH E gx u_1 t1/\RH E gx u t2) ∨ (RH E gy u_1 t1/\RH E gy u t2) ∨
    (RH E gz u_1 t1/\RH E gz u t2))/\¬ RH E rL t2 t1 := by
   by_contra hno; apply hbad; exact ⟨fun t1 t2 h1 h2=>by_contra fun hn=>hno ⟨u_2,hu_2W,h12,h2v,t1,t2,o1 ⟨h1,h2⟩,hn⟩, fun t1 t2 h1 h2=>by_contra fun hn=>hno ⟨u_2,hu_2W,h12,h2v,t1,t2,o2 (o1 ⟨h1,h2⟩),hn⟩, fun t1 t2 h1 h2=>by_contra fun hn=>hno ⟨u_2,hu_2W,h12,h2v,t1,t2,o2 (o2 ⟨h1,h2⟩),hn⟩⟩
  rcases gpk_min hGPK hgwo hP ![rW,u_1,v,gx,gy,gz,rL] (by simpa using hex) with ⟨w,hwW,hm,hleast⟩
  rcases (by simpa using hm : RH E rW u_1 w/\RH E rW w v/\∃ t1 t2,
   ((RH E gx u_1 t1/\RH E gx w t2)\/(RH E gy u_1 t1/\RH E gy w t2) ∨ (RH E gz u_1 t1/\RH E gz w t2))/\¬ RH E rL t2 t1) with ⟨hu1w,hwv,t1,t2,hcases,hnot⟩
  by_cases heq : w = u_1
  · subst heq; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ht1L : E t1 L := by rcases h1 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gx (o1 rfl)).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL
      have ht2L : E t2 L := by rcases h2 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gx (o1 rfl)).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL
      rw [(hspv.2.1 gx (o1 rfl)).2 w hwW hwv |>.unique ⟨ht2L,h2⟩ ⟨ht1L,h1⟩] at hnot; exact hnot (hcl.1.2.1 t1 ht1L)
    · have ht1L : E t1 L := by rcases h1 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL
      have ht2L : E t2 L := by rcases h2 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL
      rw [(hspv.2.1 gy (o2 (o1 rfl))).2 w hwW hwv |>.unique ⟨ht2L,h2⟩ ⟨ht1L,h1⟩] at hnot; exact hnot (hcl.1.2.1 t1 ht1L)
    · have ht1L : E t1 L := by rcases h1 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL
      have ht2L : E t2 L := by rcases h2 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL
      rw [(hspv.2.1 gz (o2 (o2 rfl))).2 w hwW hwv |>.unique ⟨ht2L,h2⟩ ⟨ht1L,h1⟩] at hnot; exact hnot (hcl.1.2.1 t1 ht1L)
  · rcases o_tri hgwo.1.1 hgwo.1.2.1 hwW with h0' | ⟨p,hpW,hisp⟩ | hlim'
    · exact heq (hgwo.1.1.2.2.1 w u_1 hwW hu_1W (h0'.2 u_1 hu_1W) hu1w)
    · have hu1p : RH E rW u_1 p := by
       rcases hgwo.1.2.1 u_1 p hu_1W hpW with h | h
       · exact h
       · by_cases hpu : p = u_1
         · exact hpu ▸ hgwo.1.1.2.1 u_1 hu_1W
         · exact (heq (hgwo.1.1.2.2.1 w u_1 hwW hu_1W (hisp.2.2.2 u_1 hu_1W ⟨h,hpu⟩) hu1w)).elim
      have hpv := hgwo.1.1.2.2.2 p w v hpW hwW hvW hisp.2.2.1.1 hwv
      have hok : ∀ s1 s2,(RH E gx u_1 s1->RH E gx p s2->RH E rL s2 s1) ∧
       (RH E gy u_1 s1->RH E gy p s2->RH E rL s2 s1) ∧
       (RH E gz u_1 s1->RH E gz p s2->RH E rL s2 s1) := fun s1 s2=>by
       have hnp : ¬ ∃ a1 a2,((RH E gx u_1 a1/\RH E gx p a2) ∨ (RH E gy u_1 a1/\RH E gy p a2)\/(RH E gz u_1 a1/\RH E gz p a2))/\¬ RH E rL a2 a1 :=
        fun hb=>hisp.2.2.1.2 (hgwo.1.1.2.2.1 p w hpW hwW hisp.2.2.1.1 (hleast p hpW (by dsimp; exact ⟨hu1p,hpv,hb⟩)))
       exact ⟨fun h1 h2=>by_contra fun hn=>hnp ⟨s1,s2,o1 ⟨h1,h2⟩,hn⟩, fun h1 h2=>by_contra fun hn=>hnp ⟨s1,s2,o2 (o1 ⟨h1,h2⟩),hn⟩, fun h1 h2=>by_contra fun hn=>hnp ⟨s1,s2,o2 (o2 ⟨h1,h2⟩),hn⟩⟩
      rcases (hspv.2.1 gx (o1 rfl)).2 p hpW hpv with ⟨xp,⟨hxpL,hxp⟩,_⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).2 p hpW hpv with ⟨yp,⟨hypL,hyp⟩,_⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).2 p hpW hpv with ⟨zp,⟨hzpL,hzp⟩,_⟩; rcases (hspv.2.1 gx (o1 rfl)).2 w hwW hwv with ⟨xw,⟨hxwL,hxw⟩,_⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).2 w hwW hwv with ⟨yw,⟨hywL,hyw⟩,_⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).2 w hwW hwv with ⟨zw,⟨hzwL,hzw⟩,_⟩; have hst := hspv.2.2.2.1 p w hpW hwW hwv hisp xp yp zp xw yw zw hxp hyp hzp hxw hyw hzw; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have ht1L : E t1 L := by rcases h1 with ⟨q,hq,hm⟩; rcases (hspv.2.1 gx (o1 rfl)).1 q hm with ⟨_,_,_,_,hL,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hL
        have ht2L : E t2 L := by rcases h2 with ⟨q,hq,hm⟩; rcases (hspv.2.1 gx (o1 rfl)).1 q hm with ⟨_,_,_,_,hL,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hL
        rw [(hspv.2.1 gx (o1 rfl)).2 w hwW hwv |>.unique ⟨ht2L,h2⟩ ⟨hxwL,hxw⟩] at hnot; rcases hst.1 with ⟨_,_,hm⟩; exact hnot (hcl.1.2.2.2 xw xp t1 hxwL hxpL ht1L hm.2.1 ((hok t1 xp).1 h1 hxp))
      · have ht1L : E t1 L := by rcases h1 with ⟨q,hq,hm⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).1 q hm with ⟨_,_,_,_,hL,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hL
        have ht2L : E t2 L := by rcases h2 with ⟨q,hq,hm⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).1 q hm with ⟨_,_,_,_,hL,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hL
        rw [(hspv.2.1 gy (o2 (o1 rfl))).2 w hwW hwv |>.unique ⟨ht2L,h2⟩ ⟨hywL,hyw⟩] at hnot; rcases hst.2.1 with ⟨_,_,hm⟩; exact hnot (hcl.1.2.2.2 yw yp t1 hywL hypL ht1L hm.2.1 ((hok t1 yp).2.1 h1 hyp))
      · have ht1L : E t1 L := by rcases h1 with ⟨q,hq,hm⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).1 q hm with ⟨_,_,_,_,hL,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hL
        have ht2L : E t2 L := by rcases h2 with ⟨q,hq,hm⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).1 q hm with ⟨_,_,_,_,hL,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hL
        rw [(hspv.2.1 gz (o2 (o2 rfl))).2 w hwW hwv |>.unique ⟨ht2L,h2⟩ ⟨hzwL,hzw⟩] at hnot; rcases hst.2.2 with ⟨_,_,hm⟩; exact hnot (hcl.1.2.2.2 zw zp t1 hzwL hzpL ht1L hm.2.1 ((hok t1 zp).2.2 h1 hzp))
    · rcases hspv.2.2.2.2 w hwW hwv hlim' with ⟨hlx,hly,hlz⟩; rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hnot ((hlx t2 h2).1 u_1 hu_1W ⟨hu1w,fun h=>heq h.symm⟩ t1 h1)
      · exact hnot ((hly t2 h2).1 u_1 hu_1W ⟨hu1w,fun h=>heq h.symm⟩ t1 h1)
      · exact hnot ((hlz t2 h2).1 u_1 hu_1W ⟨hu1w,fun h=>heq h.symm⟩ t1 h1)
 have hgood : ∀ w,E w W->∃ gx gy gz,DSU E L rL a b c W rW w gx gy gz := by
  by_contra hbad; push Not at hbad
  have hP : DP E (fun ρ : Fin 8->M =>
   ¬ ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 0) gx gy gz) :=
   DP.not (DP.ex (DP.ex (DP.ex (hUpDef.rename ![4,5,6,7,8,9,10,3,2,1,0]))))
  rcases gpk_min hGPK hgwo hP ![L,rL,a,b,c,W,rW] (by simpa using hbad) with
   ⟨ws,hwW,hw_no,hw_least⟩
  have hw_no' : ∀ gx gy gz,¬ DSU E L rL a b c W rW ws gx gy gz := by simpa using hw_no
  have hprev : ∀ v,E v W->RS E rW v ws →
   ∃ gx gy gz,DSU E L rL a b c W rW v gx gy gz := fun v hvW hst=>by
   by_contra hno; exact hst.2 (hgwo.1.1.2.2.1 v ws hvW hwW hst.1 (hw_least v hvW (by simpa using hno)))
  rcases o_tri hgwo.1.1 hgwo.1.2.1 hwW with h0 | ⟨v,hvW,his⟩ | hlim
  ·
   rcases gpk_pr hGPK ws a with ⟨pa,hpa⟩; rcases gpk_pr hGPK ws b with ⟨pb,hpb⟩; rcases gpk_pr hGPK ws c with ⟨pc,hpc⟩; rcases gpk_sg hGPK pa with ⟨gx,hgx⟩; rcases gpk_sg hGPK pb with ⟨gy,hgy⟩; rcases gpk_sg hGPK pc with ⟨gz,hgz⟩
   have hrel1 : ∀ f p0 x0,(∀ p,E p f↔p = p0)->IP E ws x0 p0 →
    ∀ u t,RH E f u t↔u = ws/\t = x0 := fun f p0 x0 hf hp0 u t =>
    ⟨fun ⟨p,hp,hm⟩=>ip_inj hwe hp ((hf p).mp hm ▸ hp0),fun ⟨h1,h2⟩=>⟨p0,h1 ▸ h2 ▸ hp0,(hf p0).mpr rfl⟩⟩
   refine hw_no' gx gy gz ⟨hwW,?_,?_,?_,?_⟩
   · intro f hf; rcases hf with rfl | rfl | rfl
     · exact ⟨fun p hp=>⟨ws,a,hwW,hgwo.1.1.2.1 ws hwW,haL,(hgx p).mp hp ▸ hpa⟩,
        fun u huW hule=>by have := hgwo.1.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst this; exact ⟨a,⟨haL,(hrel1 f pa a hgx hpa u a).mpr ⟨rfl,rfl⟩⟩,fun t ⟨_,ht⟩=>((hrel1 f pa a hgx hpa u t).mp ht).2⟩⟩
     · exact ⟨fun p hp=>⟨ws,b,hwW,hgwo.1.1.2.1 ws hwW,hbL,(hgy p).mp hp ▸ hpb⟩,
        fun u huW hule=>by have := hgwo.1.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst this; exact ⟨b,⟨hbL,(hrel1 f pb b hgy hpb u b).mpr ⟨rfl,rfl⟩⟩,fun t ⟨_,ht⟩=>((hrel1 f pb b hgy hpb u t).mp ht).2⟩⟩
     · exact ⟨fun p hp=>⟨ws,c,hwW,hgwo.1.1.2.1 ws hwW,hcL,(hgz p).mp hp ▸ hpc⟩,
        fun u huW hule=>by have := hgwo.1.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst this; exact ⟨c,⟨hcL,(hrel1 f pc c hgz hpc u c).mpr ⟨rfl,rfl⟩⟩,fun t ⟨_,ht⟩=>((hrel1 f pc c hgz hpc u t).mp ht).2⟩⟩
   · intro w_0 hw_0; have := il_uq hgwo.1.1 hw_0 h0; subst this; exact ⟨(hrel1 gx pa a hgx hpa w_0 a).mpr ⟨rfl,rfl⟩,(hrel1 gy pb b hgy hpb w_0 b).mpr ⟨rfl,rfl⟩,(hrel1 gz pc c hgz hpc w_0 c).mpr ⟨rfl,rfl⟩⟩
   · intro u u' huW hu'W hu'le his'; have := hgwo.1.1.2.2.1 u' ws hu'W hwW hu'le (h0.2 u' hu'W); subst this; exact (his'.2.2.1.2 (hgwo.1.1.2.2.1 u u' huW hu'W his'.2.2.1.1 (h0.2 u huW))).elim
   · intro u huW hule hlim'; have := hgwo.1.1.2.2.1 u ws huW hwW hule (h0.2 u huW); subst this; rcases hlim'.2.1 with ⟨v',hv'W,hv'st⟩; exact (hv'st.2 (hgwo.1.1.2.2.1 v' u hv'W huW hv'st.1 (h0.2 v' hv'W))).elim
  ·
   rcases hprev v hvW his.2.2.1 with ⟨gx,gy,gz,hspv⟩; rcases (hspv.2.1 gx (o1 rfl)).2 v hvW (hgwo.1.1.2.1 v hvW) with ⟨xv,⟨hxvL,hxv⟩,_⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).2 v hvW (hgwo.1.1.2.1 v hvW) with ⟨yv,⟨hyvL,hyv⟩,_⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).2 v hvW (hgwo.1.1.2.1 v hvW) with ⟨zv,⟨hzvL,hzv⟩,_⟩; rcases (cl_jm hcl (gpk_up hGPK yv zv) hyvL hzvL).1 with ⟨j1,hj1⟩; rcases (cl_jm hcl (gpk_up hGPK xv j1) hxvL hj1.1).2 with ⟨xw,hxw⟩; rcases (cl_jm hcl (gpk_up hGPK zv xv) hzvL hxvL).1 with ⟨j2,hj2⟩; rcases (cl_jm hcl (gpk_up hGPK yv j2) hyvL hj2.1).2 with ⟨yw,hyw⟩; rcases (cl_jm hcl (gpk_up hGPK xv yv) hxvL hyvL).1 with ⟨j3,hj3⟩; rcases (cl_jm hcl (gpk_up hGPK zv j3) hzvL hj3.1).2 with ⟨zw,hzw⟩
   rcases gpk_pr hGPK ws xw with ⟨px,hpx⟩; rcases gpk_pr hGPK ws yw with ⟨py,hpy⟩; rcases gpk_pr hGPK ws zw with ⟨pz,hpz⟩; rcases gpk_sg hGPK px with ⟨spx,hspx⟩; rcases gpk_sg hGPK py with ⟨spy,hspy⟩; rcases gpk_sg hGPK pz with ⟨spz,hspz⟩; rcases gpk_un hGPK gx spx with ⟨gx',hgx'⟩; rcases gpk_un hGPK gy spy with ⟨gy',hgy'⟩; rcases gpk_un hGPK gz spz with ⟨gz',hgz'⟩
   have hrel_ext : ∀ f f' p0 t0,(∀ p,E p f'↔E p f\/p = p0)->IP E ws t0 p0 →
    ∀ u t,RH E f' u t↔RH E f u t\/(u = ws/\t = t0) := fun f f' p0 t0 hf' hp0 u t =>
    ⟨fun ⟨p,hp,hm⟩=>(hf' p).mp hm |>.elim (fun h=>o1 ⟨p,hp,h⟩) (fun h=>o2 (ip_inj hwe hp (h ▸ hp0))), fun h=>h.elim (fun ⟨p,hp,hm⟩=>⟨p,hp,(hf' p).mpr (o1 hm)⟩) (fun ⟨h1,h2⟩=>⟨p0,h1 ▸ h2 ▸ hp0,(hf' p0).mpr (o2 rfl)⟩)⟩
   have hle_v : ∀ u,E u W->RH E rW u ws->u ≠ ws->RH E rW u v := fun u huW hule hne=>by
    rcases hgwo.1.2.1 u v huW hvW with h | h
    · exact h
    · by_cases huv : u = v
      · exact huv ▸ hgwo.1.1.2.1 v hvW
      · exact (hne (hgwo.1.1.2.2.1 u ws huW hwW hule (his.2.2.2 u huW ⟨h,fun h'=>huv h'.symm⟩))).elim
   have hgx'_iff : ∀ p,E p gx'↔E p gx\/p = px := fun p=>by rw [hgx',hspx]
   have hgy'_iff : ∀ p,E p gy'↔E p gy\/p = py := fun p=>by rw [hgy',hspy]
   have hgz'_iff : ∀ p,E p gz'↔E p gz\/p = pz := fun p=>by rw [hgz',hspz]
   have hfunc_ext : ∀ f f' p0 t0,(f = gx\/f = gy\/f = gz)->(∀ p,E p f'↔E p f\/p = p0) →
    IP E ws t0 p0->E t0 L →
    (∀ p,E p f'->∃ u t,E u W/\RH E rW u ws/\E t L/\IP E u t p) ∧
    (∀ u,E u W->RH E rW u ws->∃! t,E t L/\RH E f' u t) := by
    intro f f' p0 t0 hfm hf' hp0 ht0L; have hdom := (hspv.2.1 f hfm).1; have htot := (hspv.2.1 f hfm).2
    refine ⟨fun p hp=>(hf' p).mp hp |>.elim
     (fun hmf=>by rcases hdom p hmf with ⟨u,t,huW,hule,htL,hpu⟩; exact ⟨u,t,huW,hgwo.1.1.2.2.2 u v ws huW hvW hwW hule his.2.2.1.1,htL,hpu⟩)
     (fun h=>⟨ws,t0,hwW,hgwo.1.1.2.1 ws hwW,ht0L,h ▸ hp0⟩),
     fun u huW hule=>by
      by_cases huw : u = ws
      · subst huw
        exact ⟨t0,⟨ht0L,(hrel_ext f f' p0 t0 hf' hp0 u t0).mpr (o2 ⟨rfl,rfl⟩)⟩,fun t ⟨_,ht⟩=>by
         rcases (hrel_ext f f' p0 t0 hf' hp0 u t).mp ht with ⟨p,hp,hmf⟩ | ⟨_,rfl⟩
         · rcases hdom p hmf with ⟨_,_,_,hu'le,_,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hgwo.1.1.2.2.1 v u hvW hwW his.2.2.1.1 hu'le)).elim
         · rfl⟩
      · rcases htot u huW (hle_v u huW hule huw) with ⟨t,⟨htL,hft⟩,huniq⟩
        exact ⟨t,⟨htL,(hrel_ext f f' p0 t0 hf' hp0 u t).mpr (o1 hft)⟩,fun t' ⟨ht'L,hft'⟩=>by
         rcases (hrel_ext f f' p0 t0 hf' hp0 u t').mp hft' with h1 | ⟨h,_⟩
         · exact huniq t' ⟨ht'L,h1⟩
         · exact (huw h).elim⟩⟩
   refine hw_no' gx' gy' gz' ⟨hwW,?_,?_,?_,?_⟩
   · intro f hf; rcases hf with rfl | rfl | rfl
     · exact hfunc_ext gx f px xw (o1 rfl) hgx'_iff hpx hxw.1
     · exact hfunc_ext gy f py yw (o2 (o1 rfl)) hgy'_iff hpy hyw.1
     · exact hfunc_ext gz f pz zw (o2 (o2 rfl)) hgz'_iff hpz hzw.1
   · intro w_0 hw_0; rcases hspv.2.2.1 w_0 hw_0 with ⟨ha0,hb0,hc0⟩; exact ⟨(hrel_ext gx gx' px xw hgx'_iff hpx w_0 a).mpr (o1 ha0), (hrel_ext gy gy' py yw hgy'_iff hpy w_0 b).mpr (o1 hb0), (hrel_ext gz gz' pz zw hgz'_iff hpz w_0 c).mpr (o1 hc0)⟩
   · intro u u' huW hu'W hu'le his' x y z x' y' z' hx hy hz hx' hy' hz'
     by_cases hu'w : u' = ws
     · subst hu'w; have huv : u = v := is_inj hgwo.1 his' his; subst huv; have hx0 := ((hrel_ext gx gx' px xw hgx'_iff hpx u x).mp hx).resolve_right (fun h=>his.2.2.1.2 h.1); have hy0 := ((hrel_ext gy gy' py yw hgy'_iff hpy u y).mp hy).resolve_right (fun h=>his.2.2.1.2 h.1); have hz0 := ((hrel_ext gz gz' pz zw hgz'_iff hpz u z).mp hz).resolve_right (fun h=>his.2.2.1.2 h.1)
       have hxx := (hspv.2.1 gx (o1 rfl)).2 u huW (hgwo.1.1.2.1 u huW) |>.unique
        ⟨by rcases hx0 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gx (o1 rfl)).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL,hx0⟩ ⟨hxvL,hxv⟩
       have hyy := (hspv.2.1 gy (o2 (o1 rfl))).2 u huW (hgwo.1.1.2.1 u huW) |>.unique
        ⟨by rcases hy0 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL,hy0⟩ ⟨hyvL,hyv⟩
       have hzz := (hspv.2.1 gz (o2 (o2 rfl))).2 u huW (hgwo.1.1.2.1 u huW) |>.unique
        ⟨by rcases hz0 with ⟨p,hp,hm⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨_,_,_,_,hL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hL,hz0⟩ ⟨hzvL,hzv⟩
       have hx'e : x' = xw := by
        rcases (hrel_ext gx gx' px xw hgx'_iff hpx u' x').mp hx' with ⟨p,hp,hm⟩ | ⟨_,rfl⟩
        · rcases (hspv.2.1 gx (o1 rfl)).1 p hm with ⟨_,_,_,hle,_,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hgwo.1.1.2.2.1 u u' huW hwW his.2.2.1.1 hle)).elim
        · rfl
       have hy'e : y' = yw := by
        rcases (hrel_ext gy gy' py yw hgy'_iff hpy u' y').mp hy' with ⟨p,hp,hm⟩ | ⟨_,rfl⟩
        · rcases (hspv.2.1 gy (o2 (o1 rfl))).1 p hm with ⟨_,_,_,hle,_,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hgwo.1.1.2.2.1 u u' huW hwW his.2.2.1.1 hle)).elim
        · rfl
       have hz'e : z' = zw := by
        rcases (hrel_ext gz gz' pz zw hgz'_iff hpz u' z').mp hz' with ⟨p,hp,hm⟩ | ⟨_,rfl⟩
        · rcases (hspv.2.1 gz (o2 (o2 rfl))).1 p hm with ⟨_,_,_,hle,_,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,_⟩; exact (his.2.2.1.2 (hgwo.1.1.2.2.1 u u' huW hwW his.2.2.1.1 hle)).elim
        · rfl
       rw [hxx,hyy,hzz,hx'e,hy'e,hz'e]; exact ⟨⟨j1,hj1,hxw⟩,⟨j2,hj2,hyw⟩,⟨j3,hj3,hzw⟩⟩
     · have huw : u ≠ ws := fun h=>his'.2.2.1.2 (hgwo.1.1.2.2.1 u u' huW hu'W his'.2.2.1.1 (h ▸ hu'le))
       exact hspv.2.2.2.1 u u' huW hu'W (hle_v u' hu'W hu'le hu'w) his' x y z x' y' z'
        (((hrel_ext gx gx' px xw hgx'_iff hpx u x).mp hx).resolve_right (fun h=>huw h.1))
        (((hrel_ext gy gy' py yw hgy'_iff hpy u y).mp hy).resolve_right (fun h=>huw h.1))
        (((hrel_ext gz gz' pz zw hgz'_iff hpz u z).mp hz).resolve_right (fun h=>huw h.1))
        (((hrel_ext gx gx' px xw hgx'_iff hpx u' x').mp hx').resolve_right (fun h=>hu'w h.1))
        (((hrel_ext gy gy' py yw hgy'_iff hpy u' y').mp hy').resolve_right (fun h=>hu'w h.1))
        (((hrel_ext gz gz' pz zw hgz'_iff hpz u' z').mp hz').resolve_right (fun h=>hu'w h.1))
   · intro u huW hule hlim'; have huw : u ≠ ws := fun heq=>hlim'.2.2 v hvW (heq ▸ his.2.2.1) (heq ▸ his); rcases hspv.2.2.2.2 u huW (hle_v u huW hule huw) hlim' with ⟨hlx,hly,hlz⟩
     have hlt_ne : ∀ u',E u' W->RS E rW u' u->u' ≠ ws := fun u' hu'W hst heq =>
      huw (hgwo.1.1.2.2.1 u ws huW hwW hule (heq ▸ hst.1))
     refine ⟨fun t ht=>?_,fun t ht=>?_,fun t ht=>?_⟩
     · have ht0 := ((hrel_ext gx gx' px xw hgx'_iff hpx u t).mp ht).resolve_right (fun h=>huw h.1); exact ⟨fun u' hu'W hst tv htv=>(hlx t ht0).1 u' hu'W hst tv (((hrel_ext gx gx' px xw hgx'_iff hpx u' tv).mp htv).resolve_right (fun h=>hlt_ne u' hu'W hst h.1)), fun s hsL hsb=>(hlx t ht0).2 s hsL fun u' hu'W hst tv htv=>hsb u' hu'W hst tv ((hrel_ext gx gx' px xw hgx'_iff hpx u' tv).mpr (o1 htv))⟩
     · have ht0 := ((hrel_ext gy gy' py yw hgy'_iff hpy u t).mp ht).resolve_right (fun h=>huw h.1); exact ⟨fun u' hu'W hst tv htv=>(hly t ht0).1 u' hu'W hst tv (((hrel_ext gy gy' py yw hgy'_iff hpy u' tv).mp htv).resolve_right (fun h=>hlt_ne u' hu'W hst h.1)), fun s hsL hsb=>(hly t ht0).2 s hsL fun u' hu'W hst tv htv=>hsb u' hu'W hst tv ((hrel_ext gy gy' py yw hgy'_iff hpy u' tv).mpr (o1 htv))⟩
     · have ht0 := ((hrel_ext gz gz' pz zw hgz'_iff hpz u t).mp ht).resolve_right (fun h=>huw h.1); exact ⟨fun u' hu'W hst tv htv=>(hlz t ht0).1 u' hu'W hst tv (((hrel_ext gz gz' pz zw hgz'_iff hpz u' tv).mp htv).resolve_right (fun h=>hlt_ne u' hu'W hst h.1)), fun s hsL hsb=>(hlz t ht0).2 s hsL fun u' hu'W hst tv htv=>hsb u' hu'W hst tv ((hrel_ext gz gz' pz zw hgz'_iff hpz u' tv).mpr (o1 htv))⟩
  ·
   have hDstarP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 0) (ρ 3)) := (GP.ma 0 1).and (GP.rh 2 0 3); rcases hDstarP.cp hGPK ![W,rW,ws] with ⟨W_0,hW0⟩
   have hcoord : ∀ cIdx : Fin 3,∃ t_star G : M,E t_star L ∧
    (∀ p,E p G->∃ u t,E u W_0/\E t L/\IP E u t p ∧ ((RS E rW u ws/\∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (pick3 cIdx gx gy gz) u t) ∨ (u = ws/\t = t_star))) ∧
    (∀ u t,RH E G u t↔E u W_0/\E t L ∧ ((RS E rW u ws/\∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (pick3 cIdx gx gy gz) u t) ∨ (u = ws/\t = t_star))) ∧
    (∀ v tv,E v W->RS E rW v ws → (∃ gx gy gz,DSU E L rL a b c W rW v gx gy gz ∧ RH E (pick3 cIdx gx gy gz) v tv)->RH E rL t_star tv) ∧
    (∀ s,E s L->(∀ v tv,E v W->RS E rW v ws → (∃ gx gy gz,DSU E L rL a b c W rW v gx gy gz ∧ RH E (pick3 cIdx gx gy gz) v tv)->RH E rL s tv) →
     RH E rL s t_star) := by
    intro cIdx
    have hADef : DP E (fun ρ : Fin 9->M =>
     ∃ u : M,E u (ρ 6)/\RS E (ρ 7) u (ρ 8) ∧
      ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
       RH E (pick3 cIdx gx gy gz) u (ρ 0)) := by
     have mk : ∀ (gIdx : Fin 13),DP E (fun ρ : Fin 9->M =>
      ∃ u : M,E u (ρ 6)/\RS E (ρ 7) u (ρ 8) ∧
       ∃ gx gy gz : M,DSU E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) u gx gy gz ∧
        RH E (Fin.cons (α := fun _=>M) gz (Fin.cons (α := fun _=>M) gy (Fin.cons (α := fun _=>M) gx (Fin.cons (α := fun _=>M) u ρ))) gIdx) u (ρ 0)) :=
      fun gIdx=>DP.ex ((DP.ma 0 7).and (((SP.rs (E := E) (τ := ![3,0,0]) 0 1 2 rfl rfl).td.rename ![8,0,9]).and (DP.ex (DP.ex (DP.ex ((hUpDef.rename ![5,6,7,8,9,10,11,3,2,1,0]).and ((GP.rh gIdx 3 4).td)))))))
     fin_cases cIdx
     · exact mk 2
     · exact mk 1
     · exact mk 0
    rcases hADef.closure hGPK ![L,rL,a,b,c,W,rW,ws] with ⟨A,hAcl0⟩
    have hAcl : ∀ x,E x A↔∀ Y : M,
     (∀ z,(∃ u,E u W/\RS E rW u ws ∧ ∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (pick3 cIdx gx gy gz) u z)->E z Y) →
     E x Y := hAcl0
    have hAL : IS E A L := fun x hx=>(hAcl x).mp hx L fun z ⟨_,_,_,gx,gy,gz,hspu,⟨p,hp,hm⟩⟩=>by
     rcases (hspu.2.1 _ (hpick_mem cIdx gx gy gz)).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact htL
    rcases hcl.2.2 A hAL with ⟨t_star,ht_glb⟩
    have ht_lb : ∀ v tv,E v W->RS E rW v ws →
     (∃ gx gy gz,DSU E L rL a b c W rW v gx gy gz ∧ RH E (pick3 cIdx gx gy gz) v tv)->RH E rL t_star tv :=
     fun v tv hvW hst hrel=>ht_glb.2.1 tv ((hAcl tv).mpr fun Y hY=>hY tv ⟨v,hvW,hst,hrel⟩)
    have ht_glb_orig : ∀ s,E s L->(∀ v tv,E v W->RS E rW v ws → (∃ gx gy gz,DSU E L rL a b c W rW v gx gy gz ∧ RH E (pick3 cIdx gx gy gz) v tv)->RH E rL s tv) →
     RH E rL s t_star := fun s hsL hsb=>by
     have hUP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 3) (ρ 0)) := (GP.ma 0 1).and (GP.rh 2 3 0); rcases hUP.cp hGPK ![L,rL,s] with ⟨U,hU⟩; refine ht_glb.2.2 s hsL fun z hzA=>?_; have hzU := (hAcl z).mp hzA U fun z' ⟨v,hvW,hst,hrel⟩=>(hU z').mpr ⟨hAL z' ((hAcl z').mpr fun Y hY=>hY z' ⟨v,hvW,hst,hrel⟩),hsb v z' hvW hst hrel⟩; exact ((hU z).mp hzU).2
    let par : Fin 9->M := ![L,rL,a,b,c,W,rW,ws,t_star]
    let Φ : (Fin 11->M)->Prop := fun ρ =>
     (RS E (ρ 8) (ρ 0) (ρ 9) ∧ ∃ gx gy gz : M,DSU E (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 0) gx gy gz ∧ RH E (pick3 cIdx gx gy gz) (ρ 0) (ρ 1)) ∨
     (ρ 0 = ρ 9/\ρ 1 = ρ 10)
    have hΦdef : DP E Φ := by
     have mk : ∀ (gIdx : Fin 14),DP E (fun ρ : Fin 11->M =>
      (RS E (ρ 8) (ρ 0) (ρ 9) ∧ ∃ gx gy gz : M,DSU E (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 0) gx gy gz ∧ RH E (Fin.cons (α := fun _=>M) gz (Fin.cons (α := fun _=>M) gy (Fin.cons (α := fun _=>M) gx ρ)) gIdx) (ρ 0) (ρ 1)) ∨
      (ρ 0 = ρ 9/\ρ 1 = ρ 10)) :=
      fun gIdx=>((((SP.rs (E := E) (τ := ![3,0,0]) 0 1 2 rfl rfl).td.rename ![8,0,9]).and (DP.ex (DP.ex (DP.ex ((hUpDef.rename ![5,6,7,8,9,10,11,3,2,1,0]).and ((GP.rh gIdx 3 4).td))))))).or ((DP.eq 0 9).and (DP.eq 1 10))
     fin_cases cIdx
     · exact mk 2
     · exact mk 1
     · exact mk 0
    have hΦ_eq : ∀ u t,Φ (Fin.cons u (Fin.cons t par)) ↔ (RS E rW u ws/\∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (pick3 cIdx gx gy gz) u t)\/(u = ws/\t = t_star) := fun _ _=>Iff.rfl
    have hΦ_tot : ∀ u,E u W_0->∃! t,E t L/\Φ (Fin.cons u (Fin.cons t par)) := by
     intro u huW0; rcases (hW0 u).mp huW0 with ⟨huW,hule⟩
     by_cases huw : u = ws
     · subst huw
       exact ⟨t_star,⟨ht_glb.1,(hΦ_eq u t_star).mpr (o2 ⟨rfl,rfl⟩)⟩,fun t ⟨_,hΦ⟩=>by
        rcases (hΦ_eq u t).mp hΦ with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl⟩
     · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx,gy,gz,hspu⟩; rcases (hspu.2.1 _ (hpick_mem cIdx gx gy gz)).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,hrel⟩,_⟩; refine ⟨t,⟨htL,(hΦ_eq u t).mpr (o1 ⟨⟨hule,huw⟩,gx,gy,gz,hspu,hrel⟩)⟩,fun t' ⟨_,hΦ'⟩=>?_⟩; rcases (hΦ_eq u t').mp hΦ' with ⟨_,gx',gy',gz',hspu',hrel'⟩ | ⟨heq,_⟩
       · have hagr := gpk_dua hGPK hcl hgwo (hgwo.1.1.2.1 u huW) hspu' hspu u huW (hgwo.1.1.2.1 u huW)
         fin_cases cIdx
         · exact hagr.1 t' t hrel' hrel
         · exact hagr.2.1 t' t hrel' hrel
         · exact hagr.2.2 t' t hrel' hrel
       · exact (huw heq).elim
    have hΦ_anti : ∀ u_1 u_2 t1 t2,E u_1 W_0->E u_2 W_0->RH E rW u_1 u_2 →
     Φ (Fin.cons u_1 (Fin.cons t1 par))->Φ (Fin.cons u_2 (Fin.cons t2 par))->RH E rL t2 t1 := by
     intro u_1 u_2 t1 t2 hu1 hu2 h12 hΦ1 hΦ2; rcases (hW0 u_1).mp hu1 with ⟨hu1W,_⟩; rcases (hW0 u_2).mp hu2 with ⟨hu2W,_⟩; rcases (hΦ_eq u_1 t1).mp hΦ1 with ⟨hst1,gx1,gy1,gz1,hsp1,hr1⟩ | ⟨hu1w,ht1e⟩
     · rcases (hΦ_eq u_2 t2).mp hΦ2 with ⟨hst2,gx2,gy2,gz2,hsp2,hr2⟩ | ⟨_,ht2e⟩
       · rcases (hsp2.2.1 _ (hpick_mem cIdx gx2 gy2 gz2)).2 u_1 hu1W h12 with ⟨t1',⟨_,hr1'⟩,_⟩; have hagr := gpk_dua hGPK hcl hgwo h12 hsp1 hsp2 u_1 hu1W (hgwo.1.1.2.1 u_1 hu1W); have hanti2 := hspv_anti u_2 gx2 gy2 gz2 hu2W hsp2 u_1 u_2 hu1W hu2W h12 (hgwo.1.1.2.1 u_2 hu2W)
         fin_cases cIdx
         · rw [hagr.1 t1 t1' hr1 hr1']; exact hanti2.1 t1' t2 hr1' hr2
         · rw [hagr.2.1 t1 t1' hr1 hr1']; exact hanti2.2.1 t1' t2 hr1' hr2
         · rw [hagr.2.2 t1 t1' hr1 hr1']; exact hanti2.2.2 t1' t2 hr1' hr2
       · rw [ht2e]; exact ht_lb u_1 t1 hu1W hst1 ⟨gx1,gy1,gz1,hsp1,hr1⟩
     · rcases (hΦ_eq u_2 t2).mp hΦ2 with ⟨hst2,_⟩ | ⟨_,ht2e⟩
       · exact (hst2.2 ((hgwo.1.1.2.2.1 u_2 u_1 hu2W hu1W (hu1w.symm ▸ hst2.1) h12).trans hu1w)).elim
       · rw [ht1e,ht2e]; exact hcl.1.2.1 t_star ht_glb.1
    have hΦ_lim : ∀ u tu,E u W_0->IL E W rW u->Φ (Fin.cons u (Fin.cons tu par)) →
     ∀ s,E s L->(∀ v tv,E v W->RS E rW v u->Φ (Fin.cons v (Fin.cons tv par))->RH E rL s tv) →
      RH E rL s tu := by
     intro u tu huW0 hlimu hΦu s hsL hsb; rcases (hΦ_eq u tu).mp hΦu with ⟨hust,gx,gy,gz,hspu,hru⟩ | ⟨huw,htu⟩
     · rcases hspu.2.2.2.2 u ((hW0 u).mp huW0).1 (hgwo.1.1.2.1 u ((hW0 u).mp huW0).1) hlimu with ⟨hlx,hly,hlz⟩
       have hstep : ∀ v tv,E v W->RS E rW v u →
        RH E (pick3 cIdx gx gy gz) v tv->RH E rL s tv := by
        intro v tv hvW hvu hrv; have hvst : RS E rW v ws := ⟨hgwo.1.1.2.2.2 v u ws hvW ((hW0 u).mp huW0).1 hwW hvu.1 hust.1, fun h=>hust.2 (hgwo.1.1.2.2.1 u ws ((hW0 u).mp huW0).1 hwW hust.1 (h ▸ hvu.1))⟩; rcases hprev v hvW hvst with ⟨gxv,gyv,gzv,hspv⟩; rcases (hspv.2.1 _ (hpick_mem cIdx gxv gyv gzv)).2 v hvW (hgwo.1.1.2.1 v hvW) with ⟨tv',⟨_,hrv'⟩,_⟩; have hagr := gpk_dua hGPK hcl hgwo hvu.1 hspv hspu v hvW (hgwo.1.1.2.1 v hvW)
        have hteq : tv' = tv := by fin_cases cIdx; exact hagr.1 tv' tv hrv' hrv; exact hagr.2.1 tv' tv hrv' hrv; exact hagr.2.2 tv' tv hrv' hrv
        exact hsb v tv hvW hvu ((hΦ_eq v tv).mpr (o1 ⟨hvst,gxv,gyv,gzv,hspv,hteq ▸ hrv'⟩))
       fin_cases cIdx
       · exact (hlx tu hru).2 s hsL fun v hvW hvu tv hrv=>hstep v tv hvW hvu hrv
       · exact (hly tu hru).2 s hsL fun v hvW hvu tv hrv=>hstep v tv hvW hvu hrv
       · exact (hlz tu hru).2 s hsL fun v hvW hvu tv hrv=>hstep v tv hvW hvu hrv
     · rw [huw] at hsb; rw [htu]; exact ht_glb_orig s hsL fun v tv hvW hvu hrel=>hsb v tv hvW hvu ((hΦ_eq v tv).mpr (o1 ⟨hvu,hrel⟩))
    rcases gpk_gcl hGPK hcl hgwo (fun u hu=>((hW0 u).mp hu).1)
     (fun u v hu hv huv=>(hW0 u).mpr ⟨hu,hgwo.1.1.2.2.2 u v ws hu ((hW0 v).mp hv).1 hwW huv ((hW0 v).mp hv).2⟩)
     hΦdef par hΦ_tot hΦ_anti hΦ_lim with ⟨G,hGdom,hGrel⟩
    exact ⟨t_star,G,ht_glb.1,hGdom,hGrel,ht_lb,ht_glb_orig⟩
   rcases hcoord 0 with ⟨tx,Gx,htxL,hGx_dom,hGx_rel,htx_lb,htx_glb0⟩; rcases hcoord 1 with ⟨ty,Gy,htyL,hGy_dom,hGy_rel,hty_lb,hty_glb0⟩; rcases hcoord 2 with ⟨tz,Gz,htzL,hGz_dom,hGz_rel,htz_lb,htz_glb0⟩
   have hagree_loc : ∀ u v gx' gy' gz',E u W->E v W->RH E rW u v->RS E rW v ws →
    DSU E L rL a b c W rW v gx' gy' gz' →
    (∀ t,RH E Gx u t↔RH E gx' u t) ∧
    (∀ t,RH E Gy u t↔RH E gy' u t) ∧
    (∀ t,RH E Gz u t↔RH E gz' u t) := by
    intro u v gx' gy' gz' huW hvW huv hvst hspv; have hust : RS E rW u ws := ⟨hgwo.1.1.2.2.2 u v ws huW hvW hwW huv hvst.1,fun h=>hvst.2 (hgwo.1.1.2.2.1 v ws hvW hwW hvst.1 (h ▸ huv))⟩; have huW0 : E u W_0 := (hW0 u).mpr ⟨huW,hust.1⟩; refine ⟨fun t=>⟨fun hG=>?_,fun hg=>?_⟩,fun t=>⟨fun hG=>?_,fun hg=>?_⟩,fun t=>⟨fun hG=>?_,fun hg=>?_⟩⟩
    · rcases ((hGx_rel u t).mp hG).2.2 with ⟨_,gx1,gy1,gz1,hsp1,h1⟩ | ⟨heq,_⟩
      · rcases (hspv.2.1 gx' (o1 rfl)).2 u huW huv with ⟨t',⟨_,ht'⟩,_⟩; rw [(gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).1 t t' h1 ht']; exact ht'
      · exact (hust.2 heq).elim
    · rcases hprev u huW hust with ⟨gx1,gy1,gz1,hsp1⟩; rcases (hsp1.2.1 gx1 (o1 rfl)).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t1,⟨ht1L,ht1⟩,_⟩; have heq := (gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).1 t1 t ht1 hg; exact (hGx_rel u t).mpr ⟨huW0,heq ▸ ht1L,o1 ⟨hust,gx1,gy1,gz1,hsp1,heq ▸ ht1⟩⟩
    · rcases ((hGy_rel u t).mp hG).2.2 with ⟨_,gx1,gy1,gz1,hsp1,h1⟩ | ⟨heq,_⟩
      · rcases (hspv.2.1 gy' (o2 (o1 rfl))).2 u huW huv with ⟨t',⟨_,ht'⟩,_⟩; rw [(gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.1 t t' h1 ht']; exact ht'
      · exact (hust.2 heq).elim
    · rcases hprev u huW hust with ⟨gx1,gy1,gz1,hsp1⟩; rcases (hsp1.2.1 gy1 (o2 (o1 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t1,⟨ht1L,ht1⟩,_⟩; have heq := (gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.1 t1 t ht1 hg; exact (hGy_rel u t).mpr ⟨huW0,heq ▸ ht1L,o1 ⟨hust,gx1,gy1,gz1,hsp1,heq ▸ ht1⟩⟩
    · rcases ((hGz_rel u t).mp hG).2.2 with ⟨_,gx1,gy1,gz1,hsp1,h1⟩ | ⟨heq,_⟩
      · rcases (hspv.2.1 gz' (o2 (o2 rfl))).2 u huW huv with ⟨t',⟨_,ht'⟩,_⟩; rw [(gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.2 t t' h1 ht']; exact ht'
      · exact (hust.2 heq).elim
    · rcases hprev u huW hust with ⟨gx1,gy1,gz1,hsp1⟩; rcases (hsp1.2.1 gz1 (o2 (o2 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t1,⟨ht1L,ht1⟩,_⟩; have heq := (gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.2 t1 t ht1 hg; exact (hGz_rel u t).mpr ⟨huW0,heq ▸ ht1L,o1 ⟨hust,gx1,gy1,gz1,hsp1,heq ▸ ht1⟩⟩
   refine hw_no' Gx Gy Gz ⟨hwW,?_,?_,?_,?_⟩
   · intro f hf; rcases hf with rfl | rfl | rfl
     · refine ⟨fun p hp=>by rcases hGx_dom p hp with ⟨u,t,hu,ht,hpu,_⟩; exact ⟨u,t,((hW0 u).mp hu).1,((hW0 u).mp hu).2,ht,hpu⟩,
        fun u huW hule=>?_⟩
       by_cases huw : u = ws
       · subst huw; exact ⟨tx,⟨htxL,(hGx_rel u tx).mpr ⟨(hW0 u).mpr ⟨huW,hule⟩,htxL,o2 ⟨rfl,rfl⟩⟩⟩,
          fun t ⟨_,ht⟩=>by rcases ((hGx_rel u t).mp ht).2.2 with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl⟩
       · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gx' (o1 rfl)).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree_loc u u gx' gy' gz' huW huW (hgwo.1.1.2.1 u huW) ⟨hule,huw⟩ hspu).1; exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩
     · refine ⟨fun p hp=>by rcases hGy_dom p hp with ⟨u,t,hu,ht,hpu,_⟩; exact ⟨u,t,((hW0 u).mp hu).1,((hW0 u).mp hu).2,ht,hpu⟩,
        fun u huW hule=>?_⟩
       by_cases huw : u = ws
       · subst huw; exact ⟨ty,⟨htyL,(hGy_rel u ty).mpr ⟨(hW0 u).mpr ⟨huW,hule⟩,htyL,o2 ⟨rfl,rfl⟩⟩⟩,
          fun t ⟨_,ht⟩=>by rcases ((hGy_rel u t).mp ht).2.2 with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl⟩
       · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gy' (o2 (o1 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree_loc u u gx' gy' gz' huW huW (hgwo.1.1.2.1 u huW) ⟨hule,huw⟩ hspu).2.1; exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩
     · refine ⟨fun p hp=>by rcases hGz_dom p hp with ⟨u,t,hu,ht,hpu,_⟩; exact ⟨u,t,((hW0 u).mp hu).1,((hW0 u).mp hu).2,ht,hpu⟩,
        fun u huW hule=>?_⟩
       by_cases huw : u = ws
       · subst huw; exact ⟨tz,⟨htzL,(hGz_rel u tz).mpr ⟨(hW0 u).mpr ⟨huW,hule⟩,htzL,o2 ⟨rfl,rfl⟩⟩⟩,
          fun t ⟨_,ht⟩=>by rcases ((hGz_rel u t).mp ht).2.2 with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl⟩
       · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; rcases (hspu.2.1 gz' (o2 (o2 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree_loc u u gx' gy' gz' huW huW (hgwo.1.1.2.1 u huW) ⟨hule,huw⟩ hspu).2.2; exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩
   · intro w_0 hw_0
     have hw0st : RS E rW w_0 ws := ⟨hw_0.2 ws hwW,fun heq=>by
      rcases hlim.2.1 with ⟨v',hv'W,hv'st⟩; exact hv'st.2 (hgwo.1.1.2.2.1 v' ws hv'W hwW hv'st.1 (heq ▸ hw_0.2 v' hv'W))⟩
     rcases hprev w_0 hw_0.1 hw0st with ⟨gx',gy',gz',hsp0⟩; rcases hsp0.2.2.1 w_0 hw_0 with ⟨ha0,hb0,hc0⟩; have hloc := hagree_loc w_0 w_0 gx' gy' gz' hw_0.1 hw_0.1 (hgwo.1.1.2.1 w_0 hw_0.1) hw0st hsp0; exact ⟨(hloc.1 a).mpr ha0,(hloc.2.1 b).mpr hb0,(hloc.2.2 c).mpr hc0⟩
   · intro u u' huW hu'W hu'le his' x y z x' y' z' hx hy hz hx' hy' hz'; have hu'ne : u' ≠ ws := fun heq=>hlim.2.2 u huW (heq ▸ his'.2.2.1) (heq ▸ his'); rcases hprev u' hu'W ⟨hu'le,hu'ne⟩ with ⟨gx',gy',gz',hspu'⟩; have hlu := hagree_loc u u' gx' gy' gz' huW hu'W his'.2.2.1.1 ⟨hu'le,hu'ne⟩ hspu'; have hlu' := hagree_loc u' u' gx' gy' gz' hu'W hu'W (hgwo.1.1.2.1 u' hu'W) ⟨hu'le,hu'ne⟩ hspu'
     exact hspu'.2.2.2.1 u u' huW hu'W (hgwo.1.1.2.1 u' hu'W) his' x y z x' y' z'
      ((hlu.1 x).mp hx) ((hlu.2.1 y).mp hy) ((hlu.2.2 z).mp hz) ((hlu'.1 x').mp hx') ((hlu'.2.1 y').mp hy') ((hlu'.2.2 z').mp hz')
   · intro u huW hule hlim'
     by_cases huw : u = ws
     · subst huw; refine ⟨fun t ht=>?_,fun t ht=>?_,fun t ht=>?_⟩
       · have hteq : t = tx := by rcases ((hGx_rel u t).mp ht).2.2 with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl
         rw [hteq]
         exact ⟨fun v hvW hst tv htv=>htx_lb v tv hvW hst (by rcases ((hGx_rel v tv).mp htv).2.2 with ⟨_,r⟩ | ⟨h,_⟩; exact r; exact (hst.2 h).elim),
          fun s hsL hsb=>htx_glb0 s hsL fun v tv hvW hst hrel=>hsb v hvW hst tv ((hGx_rel v tv).mpr ⟨(hW0 v).mpr ⟨hvW,hst.1⟩,
           by rcases hrel with ⟨gx',gy',gz',hspv,⟨p,hp,hm⟩⟩; rcases (hspv.2.1 gx' (o1 rfl)).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact htL,
           o1 ⟨hst,hrel⟩⟩)⟩
       · have hteq : t = ty := by rcases ((hGy_rel u t).mp ht).2.2 with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl
         rw [hteq]
         exact ⟨fun v hvW hst tv htv=>hty_lb v tv hvW hst (by rcases ((hGy_rel v tv).mp htv).2.2 with ⟨_,r⟩ | ⟨h,_⟩; exact r; exact (hst.2 h).elim),
          fun s hsL hsb=>hty_glb0 s hsL fun v tv hvW hst hrel=>hsb v hvW hst tv ((hGy_rel v tv).mpr ⟨(hW0 v).mpr ⟨hvW,hst.1⟩,
           by rcases hrel with ⟨gx',gy',gz',hspv,⟨p,hp,hm⟩⟩; rcases (hspv.2.1 gy' (o2 (o1 rfl))).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact htL,
           o1 ⟨hst,hrel⟩⟩)⟩
       · have hteq : t = tz := by rcases ((hGz_rel u t).mp ht).2.2 with ⟨hst,_⟩ | ⟨_,rfl⟩; exact (hst.2 rfl).elim; rfl
         rw [hteq]
         exact ⟨fun v hvW hst tv htv=>htz_lb v tv hvW hst (by rcases ((hGz_rel v tv).mp htv).2.2 with ⟨_,r⟩ | ⟨h,_⟩; exact r; exact (hst.2 h).elim),
          fun s hsL hsb=>htz_glb0 s hsL fun v tv hvW hst hrel=>hsb v hvW hst tv ((hGz_rel v tv).mpr ⟨(hW0 v).mpr ⟨hvW,hst.1⟩,
           by rcases hrel with ⟨gx',gy',gz',hspv,⟨p,hp,hm⟩⟩; rcases (hspv.2.1 gz' (o2 (o2 rfl))).1 p hm with ⟨_,_,_,_,htL,hp'⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact htL,
           o1 ⟨hst,hrel⟩⟩)⟩
     · rcases hprev u huW ⟨hule,huw⟩ with ⟨gx',gy',gz',hspu⟩; have hlu := hagree_loc u u gx' gy' gz' huW huW (hgwo.1.1.2.1 u huW) ⟨hule,huw⟩ hspu; rcases hspu.2.2.2.2 u huW (hgwo.1.1.2.1 u huW) hlim' with ⟨hlx,hly,hlz⟩
       exact ⟨fun t ht=>⟨fun v hvW hst tv htv=>(hlx t ((hlu.1 t).mp ht)).1 v hvW hst tv (((hagree_loc v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).1 tv).mp htv), fun s hsL hsb=>(hlx t ((hlu.1 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree_loc v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).1 tv).mpr htv)⟩, fun t ht=>⟨fun v hvW hst tv htv=>(hly t ((hlu.2.1 t).mp ht)).1 v hvW hst tv (((hagree_loc v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.1 tv).mp htv),
        fun s hsL hsb=>(hly t ((hlu.2.1 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree_loc v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.1 tv).mpr htv)⟩,
        fun t ht=>⟨fun v hvW hst tv htv=>(hlz t ((hlu.2.2 t).mp ht)).1 v hvW hst tv (((hagree_loc v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.2 tv).mp htv), fun s hsL hsb=>(hlz t ((hlu.2.2 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree_loc v u gx' gy' gz' hvW huW hst.1 ⟨hule,huw⟩ hspu).2.2 tv).mpr htv)⟩⟩
 have hglobal : ∀ cIdx : Fin 3,∃ G : M,
  (∀ p,E p G->∃ u t,E u W/\E t L/\IP E u t p ∧ ∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧ RH E (pick3 cIdx gx gy gz) u t) ∧
  (∀ u t,RH E G u t↔E u W/\E t L ∧ ∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧
   RH E (pick3 cIdx gx gy gz) u t) := by
  intro cIdx; let par : Fin 7->M := ![L,rL,a,b,c,W,rW]
  let Φ : (Fin 9->M)->Prop := fun ρ =>
   ∃ gx gy gz : M,DSU E (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 0) gx gy gz ∧
    RH E (pick3 cIdx gx gy gz) (ρ 0) (ρ 1)
  have hΦdef : DP E Φ := by
   have mk : ∀ (gIdx : Fin 12),DP E (fun ρ : Fin 9->M =>
    ∃ gx gy gz : M,DSU E (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 0) gx gy gz ∧
     RH E (Fin.cons (α := fun _=>M) gz (Fin.cons (α := fun _=>M) gy (Fin.cons (α := fun _=>M) gx ρ)) gIdx) (ρ 0) (ρ 1)) :=
    fun gIdx=>DP.ex (DP.ex (DP.ex ((hUpDef.rename ![5,6,7,8,9,10,11,3,2,1,0]).and ((GP.rh gIdx 3 4).td))))
   fin_cases cIdx
   · exact mk 2
   · exact mk 1
   · exact mk 0
  have hΦ_eq : ∀ u t,Φ (Fin.cons u (Fin.cons t par)) ↔ ∃ gx gy gz,DSU E L rL a b c W rW u gx gy gz ∧
   RH E (pick3 cIdx gx gy gz) u t := fun _ _=>Iff.rfl
  have hΦ_tot : ∀ u,E u W->∃! t,E t L/\Φ (Fin.cons u (Fin.cons t par)) := fun u huW=>by
   rcases hgood u huW with ⟨gx,gy,gz,hspu⟩; rcases (hspu.2.1 _ (hpick_mem cIdx gx gy gz)).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,hr⟩,_⟩; refine ⟨t,⟨htL,(hΦ_eq u t).mpr ⟨gx,gy,gz,hspu,hr⟩⟩,fun t' ⟨_,hΦ'⟩=>?_⟩; rcases (hΦ_eq u t').mp hΦ' with ⟨gx',gy',gz',hspu',hr'⟩; have hagr := gpk_dua hGPK hcl hgwo (hgwo.1.1.2.1 u huW) hspu' hspu u huW (hgwo.1.1.2.1 u huW)
   fin_cases cIdx; exact hagr.1 t' t hr' hr; exact hagr.2.1 t' t hr' hr; exact hagr.2.2 t' t hr' hr
  have hΦ_anti : ∀ u_1 u_2 t1 t2,E u_1 W->E u_2 W->RH E rW u_1 u_2 →
   Φ (Fin.cons u_1 (Fin.cons t1 par))->Φ (Fin.cons u_2 (Fin.cons t2 par))->RH E rL t2 t1 := by
   intro u_1 u_2 t1 t2 hu1 hu2 h12 hΦ1 hΦ2; rcases (hΦ_eq u_1 t1).mp hΦ1 with ⟨gx1,gy1,gz1,hsp1,hr1⟩; rcases (hΦ_eq u_2 t2).mp hΦ2 with ⟨gx2,gy2,gz2,hsp2,hr2⟩; rcases (hsp2.2.1 _ (hpick_mem cIdx gx2 gy2 gz2)).2 u_1 hu1 h12 with ⟨t1',⟨_,hr1'⟩,_⟩; have hagr := gpk_dua hGPK hcl hgwo h12 hsp1 hsp2 u_1 hu1 (hgwo.1.1.2.1 u_1 hu1); have hanti2 := hspv_anti u_2 gx2 gy2 gz2 hu2 hsp2 u_1 u_2 hu1 hu2 h12 (hgwo.1.1.2.1 u_2 hu2)
   fin_cases cIdx
   · rw [hagr.1 t1 t1' hr1 hr1']; exact hanti2.1 t1' t2 hr1' hr2
   · rw [hagr.2.1 t1 t1' hr1 hr1']; exact hanti2.2.1 t1' t2 hr1' hr2
   · rw [hagr.2.2 t1 t1' hr1 hr1']; exact hanti2.2.2 t1' t2 hr1' hr2
  have hΦ_lim : ∀ u tu,E u W->IL E W rW u->Φ (Fin.cons u (Fin.cons tu par)) →
   ∀ s,E s L->(∀ v tv,E v W->RS E rW v u->Φ (Fin.cons v (Fin.cons tv par))->RH E rL s tv) →
    RH E rL s tu := by
   intro u tu huW hlimu hΦu s hsL hsb; rcases (hΦ_eq u tu).mp hΦu with ⟨gx,gy,gz,hspu,hru⟩; rcases hspu.2.2.2.2 u huW (hgwo.1.1.2.1 u huW) hlimu with ⟨hlx,hly,hlz⟩
   have hstep : ∀ v tv,E v W->RS E rW v u →
    RH E (pick3 cIdx gx gy gz) v tv->RH E rL s tv := by
    intro v tv hvW hvu hrv; rcases hgood v hvW with ⟨gxv,gyv,gzv,hspv⟩; rcases (hspv.2.1 _ (hpick_mem cIdx gxv gyv gzv)).2 v hvW (hgwo.1.1.2.1 v hvW) with ⟨tv',⟨_,hrv'⟩,_⟩; have hagr := gpk_dua hGPK hcl hgwo hvu.1 hspv hspu v hvW (hgwo.1.1.2.1 v hvW)
    have hteq : tv' = tv := by fin_cases cIdx; exact hagr.1 tv' tv hrv' hrv; exact hagr.2.1 tv' tv hrv' hrv; exact hagr.2.2 tv' tv hrv' hrv
    exact hsb v tv hvW hvu ((hΦ_eq v tv).mpr ⟨gxv,gyv,gzv,hspv,hteq ▸ hrv'⟩)
   fin_cases cIdx
   · exact (hlx tu hru).2 s hsL fun v hvW hvu tv hrv=>hstep v tv hvW hvu hrv
   · exact (hly tu hru).2 s hsL fun v hvW hvu tv hrv=>hstep v tv hvW hvu hrv
   · exact (hlz tu hru).2 s hsL fun v hvW hvu tv hrv=>hstep v tv hvW hvu hrv
  rcases gpk_gcl hGPK hcl hgwo (fun _ h=>h) (fun u _ hu _ _=>hu) hΦdef par hΦ_tot hΦ_anti hΦ_lim with ⟨G,hGdom,hGrel⟩; exact ⟨G,hGdom,hGrel⟩
 rcases hglobal 0 with ⟨Gx,hGx_dom,hGx_rel⟩; rcases hglobal 1 with ⟨Gy,hGy_dom,hGy_rel⟩; rcases hglobal 2 with ⟨Gz,hGz_dom,hGz_rel⟩
 have hagree : ∀ u v gx gy gz,E u W->E v W->RH E rW u v →
  DSU E L rL a b c W rW v gx gy gz →
  (∀ t,RH E Gx u t↔RH E gx u t) ∧
  (∀ t,RH E Gy u t↔RH E gy u t) ∧
  (∀ t,RH E Gz u t↔RH E gz u t) := by
  intro u v gx gy gz huW hvW huv hspv; refine ⟨fun t=>⟨fun hG=>?_,fun hg=>?_⟩,fun t=>⟨fun hG=>?_,fun hg=>?_⟩,fun t=>⟨fun hG=>?_,fun hg=>?_⟩⟩
  · rcases ((hGx_rel u t).mp hG).2.2 with ⟨gx1,gy1,gz1,hsp1,h1⟩; rcases (hspv.2.1 gx (o1 rfl)).2 u huW huv with ⟨t',⟨_,ht'⟩,_⟩; rw [(gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).1 t t' h1 ht']; exact ht'
  · rcases hgood u huW with ⟨gx1,gy1,gz1,hsp1⟩; rcases (hsp1.2.1 gx1 (o1 rfl)).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t1,⟨ht1L,ht1⟩,_⟩; have heq := (gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).1 t1 t ht1 hg; exact (hGx_rel u t).mpr ⟨huW,heq ▸ ht1L,gx1,gy1,gz1,hsp1,heq ▸ ht1⟩
  · rcases ((hGy_rel u t).mp hG).2.2 with ⟨gx1,gy1,gz1,hsp1,h1⟩; rcases (hspv.2.1 gy (o2 (o1 rfl))).2 u huW huv with ⟨t',⟨_,ht'⟩,_⟩; rw [(gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.1 t t' h1 ht']; exact ht'
  · rcases hgood u huW with ⟨gx1,gy1,gz1,hsp1⟩; rcases (hsp1.2.1 gy1 (o2 (o1 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t1,⟨ht1L,ht1⟩,_⟩; have heq := (gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.1 t1 t ht1 hg; exact (hGy_rel u t).mpr ⟨huW,heq ▸ ht1L,gx1,gy1,gz1,hsp1,heq ▸ ht1⟩
  · rcases ((hGz_rel u t).mp hG).2.2 with ⟨gx1,gy1,gz1,hsp1,h1⟩; rcases (hspv.2.1 gz (o2 (o2 rfl))).2 u huW huv with ⟨t',⟨_,ht'⟩,_⟩; rw [(gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.2 t t' h1 ht']; exact ht'
  · rcases hgood u huW with ⟨gx1,gy1,gz1,hsp1⟩; rcases (hsp1.2.1 gz1 (o2 (o2 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t1,⟨ht1L,ht1⟩,_⟩; have heq := (gpk_dua hGPK hcl hgwo huv hsp1 hspv u huW (hgwo.1.1.2.1 u huW)).2.2 t1 t ht1 hg; exact (hGz_rel u t).mpr ⟨huW,heq ▸ ht1L,gx1,gy1,gz1,hsp1,heq ▸ ht1⟩
 refine ⟨Gx,Gy,Gz,
  ⟨fun p hp=>by rcases hGx_dom p hp with ⟨u,t,hu,ht,hpu,_⟩; exact ⟨u,t,hu,ht,hpu⟩,fun u huW=>by
   rcases hgood u huW with ⟨gx,gy,gz,hspu⟩; rcases (hspu.2.1 gx (o1 rfl)).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree u u gx gy gz huW huW (hgwo.1.1.2.1 u huW) hspu).1
   exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩⟩,
  ⟨fun p hp=>by rcases hGy_dom p hp with ⟨u,t,hu,ht,hpu,_⟩; exact ⟨u,t,hu,ht,hpu⟩,fun u huW=>by
   rcases hgood u huW with ⟨gx,gy,gz,hspu⟩; rcases (hspu.2.1 gy (o2 (o1 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree u u gx gy gz huW huW (hgwo.1.1.2.1 u huW) hspu).2.1
   exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩⟩,
  ⟨fun p hp=>by rcases hGz_dom p hp with ⟨u,t,hu,ht,hpu,_⟩; exact ⟨u,t,hu,ht,hpu⟩,fun u huW=>by
   rcases hgood u huW with ⟨gx,gy,gz,hspu⟩; rcases (hspu.2.1 gz (o2 (o2 rfl))).2 u huW (hgwo.1.1.2.1 u huW) with ⟨t,⟨htL,ht⟩,huniq⟩; have hloc := (hagree u u gx gy gz huW huW (hgwo.1.1.2.1 u huW) hspu).2.2
   exact ⟨t,⟨htL,(hloc t).mpr ht⟩,fun t' ⟨ht'L,ht'⟩=>huniq t' ⟨ht'L,(hloc t').mp ht'⟩⟩⟩,
  fun w_0 hw_0=>by
   rcases hgood w_0 hw_0.1 with ⟨gx,gy,gz,hsp0⟩; rcases hsp0.2.2.1 w_0 hw_0 with ⟨ha0,hb0,hc0⟩; have hloc := hagree w_0 w_0 gx gy gz hw_0.1 hw_0.1 (hgwo.1.1.2.1 w_0 hw_0.1) hsp0
   exact ⟨(hloc.1 a).mpr ha0,(hloc.2.1 b).mpr hb0,(hloc.2.2 c).mpr hc0⟩,
  fun u u' huW hu'W his x y z x' y' z' hx hy hz hx' hy' hz'=>by
   rcases hgood u' hu'W with ⟨gx,gy,gz,hspu'⟩; have hlu := hagree u u' gx gy gz huW hu'W his.2.2.1.1 hspu'; have hlu' := hagree u' u' gx gy gz hu'W hu'W (hgwo.1.1.2.1 u' hu'W) hspu'
   exact hspu'.2.2.2.1 u u' huW hu'W (hgwo.1.1.2.1 u' hu'W) his x y z x' y' z'
    ((hlu.1 x).mp hx) ((hlu.2.1 y).mp hy) ((hlu.2.2 z).mp hz) ((hlu'.1 x').mp hx') ((hlu'.2.1 y').mp hy') ((hlu'.2.2 z').mp hz'),
  fun u huW hlim=>by
   rcases hgood u huW with ⟨gx,gy,gz,hspu⟩; have hlu := hagree u u gx gy gz huW huW (hgwo.1.1.2.1 u huW) hspu; rcases hspu.2.2.2.2 u huW (hgwo.1.1.2.1 u huW) hlim with ⟨hlx,hly,hlz⟩
   exact ⟨fun t ht=>⟨fun v hvW hst tv htv=>(hlx t ((hlu.1 t).mp ht)).1 v hvW hst tv (((hagree v u gx gy gz hvW huW hst.1 hspu).1 tv).mp htv), fun s hsL hsb=>(hlx t ((hlu.1 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree v u gx gy gz hvW huW hst.1 hspu).1 tv).mpr htv)⟩, fun t ht=>⟨fun v hvW hst tv htv=>(hly t ((hlu.2.1 t).mp ht)).1 v hvW hst tv (((hagree v u gx gy gz hvW huW hst.1 hspu).2.1 tv).mp htv), fun s hsL hsb=>(hly t ((hlu.2.1 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree v u gx gy gz hvW huW hst.1 hspu).2.1 tv).mpr htv)⟩,
    fun t ht=>⟨fun v hvW hst tv htv=>(hlz t ((hlu.2.2 t).mp ht)).1 v hvW hst tv (((hagree v u gx gy gz hvW huW hst.1 hspu).2.2 tv).mp htv), fun s hsL hsb=>(hlz t ((hlu.2.2 t).mp ht)).2 s hsL fun v hvW hst tv htv=>hsb v hvW hst tv (((hagree v u gx gy gz hvW huW hst.1 hspu).2.2 tv).mpr htv)⟩⟩⟩
lemma gpk_sps (hGPK : IsGPKInftyPlusModel M E)
 {L rL a b c W rW gx gy gz : M}
 (hcl : ICL E L rL)
 (hfree : ∀ K rK x y z : M,ICL E K rK->E x K->E y K->E z K → ∃! F : M,IsCompleteLatticeHom E L rL K rK F ∧ RH E F a x/\RH E F b y/\RH E F c z)
 (hgwo : GWO E W rW) (hne : ∃ w,E w W)
 (hsp : DS E L rL a b c W rW gx gy gz) :
 ∀ u v tu tv,E u W->E v W->RS E rW u v →
  RH E gx u tu->RH E gx v tv->RS E rL tv tu := by
 have hwe := gpk_we hGPK; rcases gpk_PW hGPK hgwo with ⟨K,rK,e,np,par,Ppure,hclK,hord,hPpure_def,hPpure_iff⟩; rcases hgwo.1.2.2 W (fun _ h=>h) hne with ⟨w_0,hw_0W,hw0_least⟩
 rcases hfree K rK (e (.pure 0 ⟨w_0,hw_0W⟩)).1 (e (.pure 1 ⟨w_0,hw_0W⟩)).1 (e (.pure 2 ⟨w_0,hw_0W⟩)).1
  hclK (e _).2 (e _).2 (e _).2 with ⟨F,⟨hhom,hFa,hFb,hFc⟩,_⟩
 have hF_on : ∀ (w : M) (hw : E w W),
  (∀ tx,RH E gx w tx->RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∧
  (∀ ty,RH E gy w ty->RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∧
  (∀ tz,RH E gz w tz->RH E F tz (e (.pure 2 ⟨w,hw⟩)).1) := by
  refine hom_se hwe (gpk_up hGPK) hcl hclK hgwo.1.1 hgwo.1.2.1 e hord hhom hsp ?_ ?_ ?_
  · intro w_0' hw_0' hleast'; have := il_uq hgwo.1.1 hleast' ⟨hw_0W,hw0_least⟩; subst this; exact ⟨hFa,hFb,hFc⟩
  · intro u huW _ f cIdx hf hprev
    have hADef : DP E (fun ρ : Fin 5->M =>
     ∃ v : M,E v (ρ 1)/\RS E (ρ 2) v (ρ 3)/\RH E (ρ 4) v (ρ 0)) :=
     DP.ex ((DP.ma 0 2).and (((SP.rs (E := E) (τ := ![3,0,0]) 0 1 2 rfl rfl).td.rename ![3,0,4]).and ((GP.rh 5 0 1).td)))
    rcases hADef.closure hGPK ![W,rW,u,f] with ⟨A,hAcl⟩
    have hAcl' : ∀ t,E t A↔∀ Y : M,(∀ z,(∃ v,E v W/\RS E rW v u/\RH E f v z)->E z Y)->E t Y := fun t=>by
     rw [hAcl t]; refine forall_congr' fun Y=>imp_congr (forall_congr' fun z=>imp_congr ?_ Iff.rfl) Iff.rfl; rfl
    have hf_fn : IsFunction E W L f := by rcases hf with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩; exact hsp.1; exact hsp.2.1; exact hsp.2.2.1
    refine ⟨A,fun t ht=>(hAcl' t).mp ht L fun z ⟨_,_,_,hfz⟩=>(rh_cod hwe hf_fn hfz).2, fun v hvW hst tv htv=>(hAcl' tv).mpr fun Y hY=>hY tv ⟨v,hvW,hst,htv⟩, fun s hsL hsb z hzA=>?_,fun z hzA fz hFz=>?_⟩
    · have hUP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 3) (ρ 0)) := (GP.ma 0 1).and (GP.rh 2 3 0); rcases hUP.cp hGPK ![L,rL,s] with ⟨U,hU⟩
      exact ((hU z).mp ((hAcl' z).mp hzA U fun z' ⟨v,hvW,hst,hfz⟩ =>
       (hU z').mpr ⟨(rh_cod hwe hf_fn hfz).2,hsb v hvW hst z' hfz⟩)).2
    ·
     have hBP : GP E (fun ρ : Fin 5->M =>
      E (ρ 0) (ρ 1)/\∃ fz : M,RH E (ρ 2) (ρ 0) fz/\RH E (ρ 3) (ρ 4) fz) :=
      (GP.ma 0 1).and (GP.ex (((GP.rh 3 1 0)).and (GP.rh 4 5 0)))
     rcases hBP.cp hGPK ![L,F,rK,(e (.pure cIdx ⟨u,huW⟩)).1] with ⟨B,hB⟩
     have hzB := (hAcl' z).mp hzA B fun z' ⟨v,hvW,hst,hfz⟩=>(hB z').mpr
      ⟨(rh_cod hwe hf_fn hfz).2,(e (.pure cIdx ⟨v,hvW⟩)).1,hprev v hvW hst z' hfz, (hord (.pure cIdx ⟨u,huW⟩) (.pure cIdx ⟨v,hvW⟩)).mpr ⟨rfl,hst.1⟩⟩
     rcases ((hB z).mp hzB).2 with ⟨fz',hFz',hle⟩; rw [rh_uq hwe hhom.1 hFz hFz']; exact hle
  · intro hex; let renP : Fin (np + 2)->Fin (np + 7) := Fin.cons 2 (Fin.cons 0 (fun i=>i.succ.succ.succ.succ.succ.succ.succ))
    have hbadDef : DP E (fun ρ : Fin (np + 5)->M =>
     (∃ tx y : M,RH E (ρ 1) (ρ 0) tx/\Ppure 0 (Fin.cons (ρ 0) (Fin.cons y (fun i=>ρ i.succ.succ.succ.succ.succ)))/\¬ RH E (ρ 4) tx y) ∨
     (∃ ty y : M,RH E (ρ 2) (ρ 0) ty/\Ppure 1 (Fin.cons (ρ 0) (Fin.cons y (fun i=>ρ i.succ.succ.succ.succ.succ)))/\¬ RH E (ρ 4) ty y) ∨
     (∃ tz y : M,RH E (ρ 3) (ρ 0) tz/\Ppure 2 (Fin.cons (ρ 0) (Fin.cons y (fun i=>ρ i.succ.succ.succ.succ.succ)))/\¬ RH E (ρ 4) tz y)) := by
     have mk : ∀ (c : Fin 3) (gIdx : Fin (np + 7)),DP E (fun ρ : Fin (np + 5)->M =>
      ∃ t y : M,RH E (Fin.cons (α := fun _=>M) y (Fin.cons (α := fun _=>M) t ρ) gIdx) (ρ 0) t ∧
       Ppure c (Fin.cons (ρ 0) (Fin.cons y (fun i=>ρ i.succ.succ.succ.succ.succ)))/\¬ RH E (ρ 4) t y) := by
      intro c gIdx
      have hP' : DP E (fun ρ : Fin (np + 7)->M =>
       Ppure c (Fin.cons (ρ 2) (Fin.cons (ρ 0) (fun i=>ρ i.succ.succ.succ.succ.succ.succ.succ)))) :=
       (hPpure_def c).rename renP |>.congr fun ρ=>by
        have : ρ ∘ renP = Fin.cons (ρ 2) (Fin.cons (ρ 0) (fun i=>ρ i.succ.succ.succ.succ.succ.succ.succ)) := by
         funext i; refine Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
        rw [this]
      exact (DP.ex (DP.ex (((GP.rh gIdx 2 1).td).and (hP'.and (DP.not ((GP.rh 6 1 0).td)))))).congr fun _=>Iff.rfl
     exact (mk 0 3).or ((mk 1 4).or (mk 2 5))
    have hiff : ∀ (w : M) (hw : E w W),
     ((∃ tx,RH E gx w tx/\¬ RH E F tx (e (.pure 0 ⟨w,hw⟩)).1) ∨ (∃ ty,RH E gy w ty/\¬ RH E F ty (e (.pure 1 ⟨w,hw⟩)).1) ∨ (∃ tz,RH E gz w tz/\¬ RH E F tz (e (.pure 2 ⟨w,hw⟩)).1)) ↔
     ((∃ tx y,RH E gx w tx/\Ppure 0 (Fin.cons w (Fin.cons y par))/\¬ RH E F tx y) ∨ (∃ ty y,RH E gy w ty/\Ppure 1 (Fin.cons w (Fin.cons y par))/\¬ RH E F ty y) ∨
      (∃ tz y,RH E gz w tz/\Ppure 2 (Fin.cons w (Fin.cons y par))/\¬ RH E F tz y)) := by
     intro w hw; constructor
     · rintro (⟨t,ht,hn⟩ | ⟨t,ht,hn⟩ | ⟨t,ht,hn⟩)
       · exact o1 ⟨t,_,ht,(hPpure_iff 0 w hw _).mpr rfl,hn⟩
       · exact o2 (o1 ⟨t,_,ht,(hPpure_iff 1 w hw _).mpr rfl,hn⟩)
       · exact o2 (o2 ⟨t,_,ht,(hPpure_iff 2 w hw _).mpr rfl,hn⟩)
     · rintro (⟨t,y,ht,hy,hn⟩ | ⟨t,y,ht,hy,hn⟩ | ⟨t,y,ht,hy,hn⟩)
       · rw [(hPpure_iff 0 w hw y).mp hy] at hn; exact o1 ⟨t,ht,hn⟩
       · rw [(hPpure_iff 1 w hw y).mp hy] at hn; exact o2 (o1 ⟨t,ht,hn⟩)
       · rw [(hPpure_iff 2 w hw y).mp hy] at hn; exact o2 (o2 ⟨t,ht,hn⟩)
    rcases hex with ⟨w0,hw0,hb0⟩
    rcases gpk_min hGPK hgwo hbadDef (Fin.cons gx (Fin.cons gy (Fin.cons gz (Fin.cons F par))))
     ⟨w0,hw0,(hiff w0 hw0).mp hb0⟩ with ⟨w,hwW,hm,hleast⟩
    exact ⟨w,hwW,(hiff w hwW).mpr hm,fun v hvW hbv=>hleast v hvW ((hiff v hvW).mp hbv)⟩
 intro u v tu tv huW hvW huv htu htv; refine ⟨(gpk_dsa hGPK hcl hgwo hsp u v huW hvW huv.1).1 tu tv htu htv,fun heq=>?_⟩; subst heq; have hpeq := rh_uq hwe hhom.1 ((hF_on u huW).1 tv htu) ((hF_on v hvW).1 tv htv)
 have heinj : (SE.pure (0 : Fin 3) (⟨u,huW⟩ : {w : M // E w W})) =
  SE.pure (0 : Fin 3) (⟨v,hvW⟩ : {w : M // E w W}) := e.injective (Subtype.ext hpeq)
 cases heinj; exact huv.2 rfl
theorem gpk_no_freeCompleteLattice3 {M : Type u} {E : M->M->Prop}
 (hGPK : IsGPKInftyPlusModel M E) : ¬ HasFreeCompleteLattice3 M E := by
 have hwe := gpk_we hGPK; rintro ⟨L,rL,a,b,c,hcl,haL,hbL,hcL,hfree⟩
 let S0 (x : M) : Prop := E x L/\∃ W rW gx gy gz w : M,
  GWO E W rW/\DS E L rL a b c W rW gx gy gz/\E w W/\RH E gx w x
 have hSpDef : DP E (fun ρ : Fin 10->M =>
  DS E (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9)) :=
  (SP.ids (E := E) (τ := ![1,3,0,0,0,1,3,3,3,3]) 0 1 2 3 4 5 6 7 8 9 ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩).td
 have hS0Def : DP E (fun ρ : Fin 6->M =>
  E (ρ 0) (ρ 1)/\∃ W rW gx gy gz w : M,
   GWO E W rW/\DS E (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) W rW gx gy gz ∧
   E w W/\RH E gx w (ρ 0)) :=
  (DP.ma 0 1).and (DP.ex (DP.ex (DP.ex (DP.ex (DP.ex (DP.ex ((DP.igwo 5 4).and ((hSpDef.rename ![7,8,9,10,11,5,4,3,2,1]).and ((DP.ma 0 5).and ((GP.rh 3 0 6).td))))))))))
 rcases hS0Def.closure hGPK ![L,rL,a,b,c] with ⟨S,hScl⟩
 have hS : ∀ x,E x S↔∀ Y : M,(∀ z,S0 z->E z Y)->E x Y := fun x=>by
  rw [hScl x]; refine forall_congr' fun Y=>imp_congr (forall_congr' fun z=>imp_congr ?_ Iff.rfl) Iff.rfl; rfl
 have hS0_sub_S : ∀ x,S0 x->E x S := fun x hx=>(hS x).mpr fun Y hY=>hY x hx; have hSL : IS E S L := fun x hx=>(hS x).mp hx L fun z hz=>hz.1
 have hS0_le_a : ∀ x,S0 x->RH E rL x a := fun x ⟨_,W,rW,gx,gy,gz,w,hgwo,hsp,hwW,hgx⟩=>by
  rcases hgwo.1.2.2 W (fun _ h=>h) ⟨w,hwW⟩ with ⟨w_0,hw_0W,hw0_least⟩; exact (gpk_dsa hGPK hcl hgwo hsp w_0 w hw_0W hwW (hw0_least w hwW)).1 a x (hsp.2.2.2.1 w_0 ⟨hw_0W,hw0_least⟩).1 hgx
 have hS_le_a : ∀ x,E x S->RH E rL x a := fun x hx=>by
  have hDP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 0) (ρ 3)) := (GP.ma 0 1).and (GP.rh 2 0 3); rcases hDP.cp hGPK ![L,rL,a] with ⟨Da,hDa⟩; exact ((hDa x).mp ((hS x).mp hx Da fun z hz=>(hDa z).mpr ⟨hz.1,hS0_le_a z hz⟩)).2
 have haS0 : S0 a := by
  rcases gpk_sg hGPK a with ⟨W1,hW1⟩; rcases gpk_pr hGPK a a with ⟨paa,hpaa⟩; rcases gpk_sg hGPK paa with ⟨R1,hR1⟩
  have hR1_rel : ∀ x y,RH E R1 x y↔x = a/\y = a := fun x y =>
   ⟨fun ⟨p,hp,hm⟩=>ip_inj hwe hp ((hR1 p).mp hm ▸ hpaa),fun ⟨h1,h2⟩=>⟨paa,h1 ▸ h2 ▸ hpaa,(hR1 paa).mpr rfl⟩⟩
  have hgwo1 : GWO E W1 R1 := ⟨⟨⟨fun p hp=>⟨a,a,(hW1 a).mpr rfl,(hW1 a).mpr rfl,(hR1 p).mp hp ▸ hpaa⟩, fun x hx=>(hR1_rel x x).mpr ⟨(hW1 x).mp hx,(hW1 x).mp hx⟩, fun x y hx hy _ _=>((hW1 x).mp hx).trans ((hW1 y).mp hy).symm, fun x y z hx _ hz _ _=>(hR1_rel x z).mpr ⟨(hW1 x).mp hx,(hW1 z).mp hz⟩⟩, fun x y hx hy=>o1 ((hR1_rel x y).mpr ⟨(hW1 x).mp hx,(hW1 y).mp hy⟩), fun A hA ⟨x,hx⟩=>⟨x,hx,fun y hy=>(hR1_rel x y).mpr ⟨(hW1 x).mp (hA x hx),(hW1 y).mp (hA y hy)⟩⟩⟩, fun u hu ⟨v,hv,hst⟩=>(hst.2 (((hW1 u).mp hu).trans ((hW1 v).mp hv).symm)).elim⟩; rcases gpk_dse hGPK hcl haL hbL hcL hgwo1 with ⟨gx,gy,gz,hsp1⟩; exact ⟨haL,W1,R1,gx,gy,gz,a,hgwo1,hsp1,(hW1 a).mpr rfl, (hsp1.2.2.2.1 a ⟨(hW1 a).mpr rfl,fun u hu=>(hR1_rel a u).mpr ⟨rfl,(hW1 u).mp hu⟩⟩).1⟩
 have haS : E a S := hS0_sub_S a haS0
 have hb_not_S : ¬ E b S := fun hbS=>by
  rcases gpk_cl2 hGPK with ⟨K2,R2,e0,e1,hcl2,he0,he1,hnot⟩; rcases hfree K2 R2 e0 e1 e0 hcl2 he0 he1 he0 with ⟨F2,⟨hhom2,hFa,hFb,_⟩,_⟩; have hj : IJ E L rL a b a := ⟨haL,hcl.1.2.1 a haL,hS_le_a b hbS,fun _ _ h _=>h⟩; exact hnot (hom_j hwe hhom2 (gpk_up hGPK a b) haL hbL hj hFa hFb hFa).2.1
 rcases hcl.2.2 S hSL with ⟨ub,hub_glb⟩
 have hS_dichot : ∀ x,E x S->S0 x\/x = ub := by
  intro x hxS
  by_cases hxu : x = ub
  · exact o2 hxu
  · left
    have hnot_lb : ∃ y0,S0 y0/\¬ RH E rL x y0 := by
     by_contra hno; push Not at hno; have hUP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\RH E (ρ 2) (ρ 3) (ρ 0)) := (GP.ma 0 1).and (GP.rh 2 3 0); rcases hUP.cp hGPK ![L,rL,x] with ⟨U,hU⟩
     have hxle : RH E rL x ub := hub_glb.2.2 x (hSL x hxS) fun z hzS =>
      ((hU z).mp ((hS z).mp hzS U fun y hy=>(hU y).mpr ⟨hy.1,hno y hy⟩)).2
     exact hxu (hcl.1.2.2.1 x ub (hSL x hxS) hub_glb.1 hxle (hub_glb.2.1 x hxS))
    rcases hnot_lb with ⟨y0,⟨_,W,rW,gx,gy,gz,w_0,hgwo,hsp,hw_0W,hgx_0⟩,hnx⟩
    have hCP' : GP E (fun ρ : Fin 8->M =>
     E (ρ 0) (ρ 1)/\(RH E (ρ 2) (ρ 0) (ρ 3) ∨ ∃ w : M,E w (ρ 4)/\RH E (ρ 5) w (ρ 6)/\RH E (ρ 7) w (ρ 0))) :=
     (GP.ma 0 1).and ((GP.rh 2 0 3).or (GP.ex ((GP.ma 0 5).and ((GP.rh 6 0 7).and (GP.rh 8 0 1)))))
    rcases hCP'.cp hGPK ![L,rL,y0,W,rW,w_0,gx] with ⟨C,hC⟩
    have hS0_sub_C : ∀ z,S0 z->E z C := by
     intro z ⟨hzL,W',R',gx',gy',gz',w',hgwo',hsp',hw'W,hgx'⟩; refine (hC z).mpr ⟨hzL,?_⟩; have ⟨_,_,_,_,_,hdown2,hcov⟩ := gpk_gwc hGPK hgwo hgwo'; have hagr := gpk_dsi hGPK hcl hgwo hgwo' hsp hsp'
     by_cases hw'_in : ∃ w,E w W/\∃ f,ISI E W rW W' R' w w' f
     · rcases hw'_in with ⟨w,hwW,hpi⟩; rcases hsp.1.2 w hwW with ⟨z',⟨_,hz'⟩,_⟩; have hzeq := (hagr w w' hpi).1 z' z hz' hgx'; subst hzeq; rcases hgwo.1.2.1 w w_0 hwW hw_0W with h | h
       · exact o2 ⟨w,hwW,h,hz'⟩
       · exact o1 ((gpk_dsa hGPK hcl hgwo hsp w_0 w hw_0W hwW h).1 y0 z' hgx_0 hz')
     · have hcovW : ∀ u,E u W->∃ v,E v W'/\∃ f,ISI E W rW W' R' u v f := by
        rcases hcov with h1 | h2; exact h1; exact (hw'_in (h2 w' hw'W)).elim
       rcases hcovW w_0 hw_0W with ⟨v0,hv0W',hpi⟩
       have hv0_le : RH E R' v0 w' := by
        rcases hgwo'.1.2.1 v0 w' hv0W' hw'W with h | h; exact h; exact (hw'_in (hdown2 w_0 w' v0 hw'W h hpi)).elim
       rcases hsp'.1.2 v0 hv0W' with ⟨y',⟨_,hy'⟩,_⟩; have hyeq := (hagr w_0 v0 hpi).1 y0 y' hgx_0 hy'; subst hyeq; exact o1 ((gpk_dsa hGPK hcl hgwo' hsp' v0 w' hv0W' hw'W hv0_le).1 y0 z hy' hgx')
    rcases ((hC x).mp ((hS x).mp hxS C hS0_sub_C)).2 with hxy | ⟨w,hwW,_,hgxw⟩
    ·
     exact (hnx hxy).elim
    · exact ⟨hSL x hxS,W,rW,gx,gy,gz,w,hgwo,hsp,hwW,hgxw⟩
 rcases gpk_du hGPK S rL with ⟨rS,hRS_p⟩
 have hRS : ∀ u v,RH E rS u v↔E u S/\E v S/\RH E rL v u := fun u v =>
  ⟨fun ⟨p,hp,hm⟩=>by rcases (hRS_p p).mp hm with ⟨x,y,hx,hy,hp',hle⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact ⟨hx,hy,hle⟩,
   fun ⟨hu,hv,hle⟩=>by rcases gpk_pr hGPK u v with ⟨p,hp⟩; exact ⟨p,hp,(hRS_p p).mpr ⟨u,v,hu,hv,hp,hle⟩⟩⟩
 have hwoS : IWO E S rS := by
  refine ⟨⟨fun p hp=>by rcases (hRS_p p).mp hp with ⟨x,y,hx,hy,hp',_⟩; exact ⟨x,y,hx,hy,hp'⟩,
   fun x hx=>(hRS x x).mpr ⟨hx,hx,hcl.1.2.1 x (hSL x hx)⟩,
   fun x y hx hy h1 h2=>hcl.1.2.2.1 x y (hSL x hx) (hSL y hy) ((hRS y x).mp h2).2.2 ((hRS x y).mp h1).2.2,
   fun x y z hx hy hz h1 h2=>(hRS x z).mpr ⟨hx,hz, hcl.1.2.2.2 z y x (hSL z hz) (hSL y hy) (hSL x hx) ((hRS y z).mp h2).2.2 ((hRS x y).mp h1).2.2⟩⟩,
   ?_,?_⟩
  · intro u v huS hvS; rcases hS_dichot u huS with ⟨_,W1,R1,gx1,gy1,gz1,w1,hgwo1,hsp1,hw1,hgx1⟩ | hu_bot
    · rcases hS_dichot v hvS with ⟨_,W2,R2,gx2,gy2,gz2,w2,hgwo2,hsp2,hw2,hgx2⟩ | hv_bot
      · have ⟨_,_,_,_,_,_,hcov⟩ := gpk_gwc hGPK hgwo1 hgwo2; have hagr := gpk_dsi hGPK hcl hgwo1 hgwo2 hsp1 hsp2; rcases hcov with hcov1 | hcov2
        · rcases hcov1 w1 hw1 with ⟨w1',hw1',hpi⟩; rcases hsp2.1.2 w1' hw1' with ⟨u',⟨_,hu'⟩,_⟩; have := (hagr w1 w1' hpi).1 u u' hgx1 hu'; subst this; rcases hgwo2.1.2.1 w1' w2 hw1' hw2 with hle | hle
          · exact o1 ((hRS u v).mpr ⟨huS,hvS,(gpk_dsa hGPK hcl hgwo2 hsp2 w1' w2 hw1' hw2 hle).1 u v hu' hgx2⟩)
          · exact o2 ((hRS v u).mpr ⟨hvS,huS,(gpk_dsa hGPK hcl hgwo2 hsp2 w2 w1' hw2 hw1' hle).1 v u hgx2 hu'⟩)
        · rcases hcov2 w2 hw2 with ⟨w2',hw2',hpi⟩; rcases hsp1.1.2 w2' hw2' with ⟨v',⟨_,hv'⟩,_⟩; have := (hagr w2' w2 hpi).1 v' v hv' hgx2; subst this; rcases hgwo1.1.2.1 w1 w2' hw1 hw2' with hle | hle
          · exact o1 ((hRS u v').mpr ⟨huS,hvS,(gpk_dsa hGPK hcl hgwo1 hsp1 w1 w2' hw1 hw2' hle).1 u v' hgx1 hv'⟩)
          · exact o2 ((hRS v' u).mpr ⟨hvS,huS,(gpk_dsa hGPK hcl hgwo1 hsp1 w2' w1 hw2' hw1 hle).1 v' u hv' hgx1⟩)
      · rw [hv_bot]; exact o1 ((hRS u ub).mpr ⟨huS,hv_bot ▸ hvS,hub_glb.2.1 u huS⟩)
    · rw [hu_bot]; exact o2 ((hRS v ub).mpr ⟨hvS,hu_bot ▸ huS,hub_glb.2.1 v hvS⟩)
  · intro A hAS ⟨u0,hu0A⟩
    by_cases hA_S0 : ∃ y,E y A/\S0 y
    · rcases hA_S0 with ⟨y0,hy0A,⟨_,W0,R0,gx0,gy0,gz0,w0,hgwo0,hsp0,hw0,hgx0⟩⟩; have hBP : DP E (fun ρ : Fin 3->M=>∃ u : M,E u (ρ 1)/\RH E (ρ 2) (ρ 0) u) := DP.ex ((DP.ma 0 2).and ((GP.rh 3 1 0).td)); rcases gpk_min hGPK hgwo0 hBP ![A,gx0] (by simpa using ⟨w0,hw0,y0,hy0A,hgx0⟩) with ⟨m,hmW0,hmB,hm_least⟩; rcases (by simpa using hmB : ∃ u,E u A/\RH E gx0 m u) with ⟨u_star,hu_starA,hgx0_m⟩; refine ⟨u_star,hu_starA,fun u huA=>?_⟩; rcases hS_dichot u (hAS u huA) with ⟨_,W1,R1,gx1,gy1,gz1,w1,hgwo1,hsp1,hw1,hgx1⟩ | hu_bot
      · have ⟨_,_,_,_,_,hdown2,hcov⟩ := gpk_gwc hGPK hgwo0 hgwo1; have hagr := gpk_dsi hGPK hcl hgwo0 hgwo1 hsp0 hsp1
        by_cases hw1_in : ∃ w',E w' W0/\∃ f,ISI E W0 R0 W1 R1 w' w1 f
        · rcases hw1_in with ⟨w',hw'W0,hpi⟩; rcases hsp0.1.2 w' hw'W0 with ⟨u',⟨_,hu'⟩,_⟩; have := (hagr w' w1 hpi).1 u' u hu' hgx1; subst this; have hmw' := hm_least w' hw'W0 (by dsimp; exact ⟨u',huA,hu'⟩); exact (hRS u_star u').mpr ⟨hAS u_star hu_starA,hAS u' huA,(gpk_dsa hGPK hcl hgwo0 hsp0 m w' hmW0 hw'W0 hmw').1 u_star u' hgx0_m hu'⟩
        · have hcov0 : ∀ x,E x W0->∃ y,E y W1/\∃ f,ISI E W0 R0 W1 R1 x y f := by
           rcases hcov with h0 | h1; exact h0; exact (hw1_in (h1 w1 hw1)).elim
          rcases hcov0 m hmW0 with ⟨vm,hvmW1,hpi⟩
          have hvm_le : RH E R1 vm w1 := by
           rcases hgwo1.1.2.1 vm w1 hvmW1 hw1 with h | h; exact h; exact (hw1_in (hdown2 m w1 vm hw1 h hpi)).elim
          rcases hsp1.1.2 vm hvmW1 with ⟨us',⟨_,hus'⟩,_⟩; have := (hagr m vm hpi).1 u_star us' hgx0_m hus'; subst this; exact (hRS u_star u).mpr ⟨hAS u_star hu_starA,hAS u huA,(gpk_dsa hGPK hcl hgwo1 hsp1 vm w1 hvmW1 hw1 hvm_le).1 u_star u hus' hgx1⟩
      · rw [hu_bot]; exact (hRS u_star ub).mpr ⟨hAS u_star hu_starA,hAS ub (hu_bot ▸ huA),hub_glb.2.1 u_star (hAS u_star hu_starA)⟩
    · push Not at hA_S0; have hu0b : u0 = ub := (hS_dichot u0 (hAS u0 hu0A)).resolve_left (hA_S0 u0 hu0A)
      exact ⟨u0,hu0A,fun y hyA=>by
       have hyb : y = ub := (hS_dichot y (hAS y hyA)).resolve_left (hA_S0 y hyA)
       rw [hu0b,hyb]; exact (hRS ub ub).mpr ⟨hu0b ▸ hAS u0 hu0A,hu0b ▸ hAS u0 hu0A,hcl.1.2.1 ub hub_glb.1⟩⟩
 have hgwoS : GWO E S rS := by
  refine ⟨hwoS,fun u huS ⟨v_gt,hv_gtS,huv_gt⟩=>?_⟩
  have hu_S0 : S0 u := (hS_dichot u huS).resolve_right fun h=>by
   subst h; exact huv_gt.2 (hcl.1.2.2.1 u v_gt hub_glb.1 (hSL v_gt hv_gtS) (hub_glb.2.1 v_gt hv_gtS) ((hRS u v_gt).mp huv_gt.1).2.2)
  rcases hu_S0 with ⟨_,W,rW,gx,gy,gz,w,hgwo,hsp,hwW,hgxw⟩; rcases gpk_5d hGPK with ⟨tag,htag_inj⟩; let e0 := tag 0; let e1 := tag 1; rcases gpk_pr hGPK e1 e0 with ⟨topP,htopP⟩; have hWpP : GP E (fun ρ : Fin 4->M=>(∃ x : M,E x (ρ 1)/\IP E (ρ 2) x (ρ 0))\/ρ 0 = ρ 3) := (GP.ex ((GP.ma 0 2).and (GP.ip 3 0 1))).or (GP.eq 0 3); rcases hWpP.cp hGPK ![W,e0,topP] with ⟨Wp,hWp0⟩; have hWp : ∀ z,E z Wp↔(∃ x,E x W/\IP E e0 x z)\/z = topP := hWp0
  have hRpP : GP E (fun ρ : Fin 7->M =>
   ∃ x y : M,IP E x y (ρ 0) ∧
    ((∃ w1 w2 : M,E w1 (ρ 1)/\E w2 (ρ 1)/\RH E (ρ 2) w1 w2 ∧ IP E (ρ 3) w1 x/\IP E (ρ 3) w2 y)\/(E x (ρ 4)/\y = ρ 5))) :=
   GP.ex (GP.ex ((GP.ip 1 0 2).and ((GP.ex (GP.ex ((GP.ma 1 5).and ((GP.ma 0 5).and ((GP.rh 6 1 0).and ((GP.ip 7 1 3).and (GP.ip 7 0 2))))))).or ((GP.ma 1 6).and (GP.eq 0 7)))))
  rcases hRpP.cp hGPK ![W,rW,e0,Wp,topP,e0] with ⟨Rp,hRp0⟩
  have hRp_p : ∀ q,E q Rp↔∃ x y,IP E x y q ∧
   ((∃ w1 w2,E w1 W/\E w2 W/\RH E rW w1 w2/\IP E e0 w1 x/\IP E e0 w2 y) ∨ (E x Wp/\y = topP)) := hRp0
  have hRp : ∀ x y,RH E Rp x y ↔ (∃ w1 w2,E w1 W/\E w2 W/\RH E rW w1 w2/\IP E e0 w1 x/\IP E e0 w2 y) ∨
   (E x Wp/\y = topP) := fun x y =>
   ⟨fun ⟨q,hq,hm⟩=>by rcases (hRp_p q).mp hm with ⟨x',y',hq',hb⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact hb,
    fun hb=>by rcases gpk_pr hGPK x y with ⟨q,hq⟩; exact ⟨q,hq,(hRp_p q).mpr ⟨x,y,hq,hb⟩⟩⟩
  have hne_top : ∀ x z,IP E e0 x z->z ≠ topP := fun x z hz heq =>
   (by decide : (0 : Fin 5) ≠ 1) (htag_inj (ip_inj hwe hz (heq ▸ htopP)).1)
  have hgwoWp : GWO E Wp Rp := by
   refine ⟨⟨⟨fun q hq=>by
    rcases (hRp_p q).mp hq with ⟨x,y,hq',⟨w1,w2,hw1,hw2,_,hx,hy⟩ | ⟨hx,rfl⟩⟩
    · exact ⟨x,y,(hWp x).mpr (o1 ⟨w1,hw1,hx⟩),(hWp y).mpr (o1 ⟨w2,hw2,hy⟩),hq'⟩
    · exact ⟨x,y,hx,(hWp y).mpr (o2 rfl),hq'⟩,
    fun x hx=>by rcases (hWp x).mp hx with ⟨w1,hw1,h1⟩ | rfl; exact (hRp x x).mpr (o1 ⟨w1,w1,hw1,hw1,hgwo.1.1.2.1 w1 hw1,h1,h1⟩); exact (hRp x x).mpr (o2 ⟨hx,rfl⟩),
    fun x y hx hy h1 h2=>by
     rcases (hRp x y).mp h1 with ⟨w1,w2,hw1,hw2,h12,hx1,hy2⟩ | ⟨_,rfl⟩
     · rcases (hRp y x).mp h2 with ⟨w2',w1',_,_,h21,hy2',hx1'⟩ | ⟨_,rfl⟩
       · rcases ip_inj hwe hx1 hx1' with ⟨_,rfl⟩; rcases ip_inj hwe hy2 hy2' with ⟨_,rfl⟩; rw [hgwo.1.1.2.2.1 w1 w2 hw1 hw2 h12 h21] at hx1; exact ip_uq hwe hx1 hy2
       · exact (hne_top w1 x hx1 rfl).elim
     · rcases (hRp y x).mp h2 with ⟨w1,_,_,_,_,hy1,_⟩ | ⟨_,rfl⟩; exact (hne_top w1 y hy1 rfl).elim; rfl,
    fun x y z hx hy hz h1 h2=>by
     rcases (hRp y z).mp h2 with ⟨w2,w3,hw2,hw3,h23,hy2,hz3⟩ | ⟨_,rfl⟩
     · rcases (hRp x y).mp h1 with ⟨w1,w2',hw1,_,h12,hx1,hy2'⟩ | ⟨_,rfl⟩
       · rcases ip_inj hwe hy2 hy2' with ⟨_,rfl⟩; exact (hRp x z).mpr (o1 ⟨w1,w3,hw1,hw3,hgwo.1.1.2.2.2 w1 w2 w3 hw1 hw2 hw3 h12 h23,hx1,hz3⟩)
       · exact (hne_top w2 y hy2 rfl).elim
     · exact (hRp x z).mpr (o2 ⟨hx,rfl⟩)⟩,
    fun x y hx hy=>by
     rcases (hWp x).mp hx with ⟨w1,hw1,hx1⟩ | rfl
     · rcases (hWp y).mp hy with ⟨w2,hw2,hy2⟩ | rfl
       · exact (hgwo.1.2.1 w1 w2 hw1 hw2).elim (fun h=>o1 ((hRp x y).mpr (o1 ⟨w1,w2,hw1,hw2,h,hx1,hy2⟩)))
          (fun h=>o2 ((hRp y x).mpr (o1 ⟨w2,w1,hw2,hw1,h,hy2,hx1⟩)))
       · exact o1 ((hRp x y).mpr (o2 ⟨hx,rfl⟩))
     · exact o2 ((hRp y x).mpr (o2 ⟨hy,rfl⟩)),
    fun A hA ⟨z0,hz0⟩=>by
     by_cases hex : ∃ w1 z,E w1 W/\IP E e0 w1 z/\E z A
     · have hBP : GP E (fun ρ : Fin 4->M=>E (ρ 0) (ρ 1)/\∃ z : M,IP E (ρ 2) (ρ 0) z/\E z (ρ 3)) := (GP.ma 0 1).and (GP.ex ((GP.ip 3 1 0).and (GP.ma 0 4))); rcases hBP.cp hGPK ![W,e0,A] with ⟨B,hB⟩; rcases hex with ⟨w1,z1,hw1,hz1p,hz1A⟩; rcases hgwo.1.2.2 B (fun x hx=>((hB x).mp hx).1) ⟨w1,(hB w1).mpr ⟨hw1,z1,hz1p,hz1A⟩⟩ with ⟨m,hmB,hm_least⟩; rcases (hB m).mp hmB with ⟨hmW,zm,hzmP,hzmA⟩; refine ⟨zm,hzmA,fun y hyA=>?_⟩; rcases (hWp y).mp (hA y hyA) with ⟨wy,hwyW,hyP⟩ | rfl
       · exact (hRp zm y).mpr (o1 ⟨m,wy,hmW,hwyW,hm_least wy ((hB wy).mpr ⟨hwyW,y,hyP,hyA⟩),hzmP,hyP⟩)
       · exact (hRp zm y).mpr (o2 ⟨hA zm hzmA,rfl⟩)
     · push Not at hex; have hz0t : z0 = topP := ((hWp z0).mp (hA z0 hz0)).resolve_left fun ⟨w1,hw1,hp⟩=>hex w1 z0 hw1 hp hz0
       exact ⟨z0,hz0,fun y hyA=>(hRp z0 y).mpr (o2 ⟨hA z0 hz0,((hWp y).mp (hA y hyA)).resolve_left fun ⟨w1,hw1,hp⟩=>hex w1 y hw1 hp hyA⟩)⟩⟩,
    fun z hz ⟨y,hy,hzy⟩=>by
     rcases (hWp z).mp hz with ⟨wz,hwz,hzp⟩ | rfl
     · by_cases hgt : ∃ v,E v W/\RS E rW wz v
       · rcases hgwo.2 wz hwz hgt with ⟨wz',his⟩; rcases gpk_pr hGPK e0 wz' with ⟨z',hz'p⟩; have hz'W : E z' Wp := (hWp z').mpr (o1 ⟨wz',his.2.1,hz'p⟩); refine ⟨z',hz,hz'W,⟨(hRp z z').mpr (o1 ⟨wz,wz',hwz,his.2.1,his.2.2.1.1,hzp,hz'p⟩), fun h=>his.2.2.1.2 (ip_inj hwe hzp (h ▸ hz'p)).2⟩,fun q hq hzq=>?_⟩; rcases (hWp q).mp hq with ⟨wq,hwq,hqp⟩ | rfl
         · rcases (hRp z q).mp hzq.1 with ⟨a1,a2,_,_,hle,ha1,ha2⟩ | ⟨_,ht⟩
           · rcases ip_inj hwe hzp ha1 with ⟨_,rfl⟩; rcases ip_inj hwe hqp ha2 with ⟨_,rfl⟩; exact (hRp z' q).mpr (o1 ⟨wz',wq,his.2.1,hwq,his.2.2.2 wq hwq ⟨hle,fun h=>hzq.2 (ip_uq hwe hzp (h ▸ hqp))⟩,hz'p,hqp⟩)
           · exact (hne_top wq q hqp ht).elim
         · exact (hRp z' q).mpr (o2 ⟨hz'W,rfl⟩)
       · push Not at hgt; refine ⟨topP,hz,(hWp topP).mpr (o2 rfl),⟨(hRp z topP).mpr (o2 ⟨hz,rfl⟩),hne_top wz z hzp⟩,fun q hq hzq=>?_⟩; rcases (hWp q).mp hq with ⟨wq,hwq,hqp⟩ | hqt
         · rcases (hRp z q).mp hzq.1 with ⟨a1,a2,_,_,hle,ha1,ha2⟩ | ⟨_,ht⟩
           · rcases ip_inj hwe hzp ha1 with ⟨_,rfl⟩; rcases ip_inj hwe hqp ha2 with ⟨_,rfl⟩; exact (hgt wq hwq ⟨hle,fun h=>hzq.2 (ip_uq hwe hzp (h ▸ hqp))⟩).elim
           · exact (hne_top wq q hqp ht).elim
         · rw [hqt]; exact (hRp topP topP).mpr (o2 ⟨(hWp topP).mpr (o2 rfl),rfl⟩)
     · rcases (hRp z y).mp hzy.1 with ⟨w1,_,_,_,_,hz1,_⟩ | ⟨_,rfl⟩
       · exact (hne_top w1 z hz1 rfl).elim
       · exact (hzy.2 rfl).elim⟩
  rcases gpk_pr hGPK e0 w with ⟨pw,hpw⟩; have hpwWp : E pw Wp := (hWp pw).mpr (o1 ⟨w,hwW,hpw⟩); rcases hgwoWp.2 pw hpwWp ⟨topP,(hWp topP).mpr (o2 rfl),(hRp pw topP).mpr (o2 ⟨hpwWp,rfl⟩),hne_top w pw hpw⟩ with ⟨sw,his_sw⟩; rcases gpk_dse hGPK hcl haL hbL hcL hgwoWp with ⟨gxp,gyp,gzp,hspp⟩
  have hisoP : GP E (fun ρ : Fin 5->M =>
   ∃ x y : M,E x (ρ 1)/\RH E (ρ 2) x (ρ 3)/\IP E (ρ 4) x y/\IP E x y (ρ 0)) :=
   GP.ex (GP.ex ((GP.ma 1 3).and ((GP.rh 4 1 5).and ((GP.ip 6 1 0).and (GP.ip 1 0 2)))))
  rcases hisoP.cp hGPK ![W,rW,w,e0] with ⟨f_iso,hf_iso⟩
  have hf_iso_rel : ∀ x y,RH E f_iso x y↔E x W/\RH E rW x w/\IP E e0 x y := fun x y =>
   ⟨fun ⟨q,hq,hm⟩=>by rcases (hf_iso q).mp hm with ⟨x',y',hx',hle,hp1,hq'⟩; rcases ip_inj hwe hq hq' with ⟨rfl,rfl⟩; exact ⟨hx',hle,hp1⟩,
    fun ⟨hx,hle,hp1⟩=>by rcases gpk_pr hGPK x y with ⟨q,hq⟩; exact ⟨q,hq,(hf_iso q).mpr ⟨x,y,hx,hle,hp1,hq⟩⟩⟩
  have hiso_w : ISI E W rW Wp Rp w pw f_iso := by
   refine ⟨hwW,hpwWp,fun q hq=>by
    rcases (hf_iso q).mp hq with ⟨x,y,hxW,hle,hp1,hq'⟩
    exact ⟨x,y,hxW,hle,(hWp y).mpr (o1 ⟨x,hxW,hp1⟩),(hRp y pw).mpr (o1 ⟨x,w,hxW,hwW,hle,hp1,hpw⟩),hq'⟩,
    fun x hxW hle=>by
     rcases gpk_pr hGPK e0 x with ⟨px,hpx⟩
     exact ⟨px,⟨(hWp px).mpr (o1 ⟨x,hxW,hpx⟩),(hRp px pw).mpr (o1 ⟨x,w,hxW,hwW,hle,hpx,hpw⟩), (hf_iso_rel x px).mpr ⟨hxW,hle,hpx⟩⟩,fun y ⟨_,_,hy⟩=>ip_uq hwe ((hf_iso_rel x y).mp hy).2.2 hpx⟩,
    fun y hyWp hle=>by
     rcases (hRp y pw).mp hle with ⟨x,w',hxW,_,hxle,hxy,hww'⟩ | ⟨_,ht⟩
     · rcases ip_inj hwe hpw hww' with ⟨_,rfl⟩; exact ⟨x,⟨hxW,hxle,(hf_iso_rel x y).mpr ⟨hxW,hxle,hxy⟩⟩,fun x' ⟨_,_,hx'⟩=>(ip_inj hwe ((hf_iso_rel x' y).mp hx').2.2 hxy).2⟩
     · exact (hne_top w pw hpw ht).elim,
    fun x1 x2 y1 y2 h1 h2=>by
     rcases (hf_iso_rel x1 y1).mp h1 with ⟨hx1,_,hy1⟩; rcases (hf_iso_rel x2 y2).mp h2 with ⟨hx2,_,hy2⟩; refine ⟨fun h=>(hRp y1 y2).mpr (o1 ⟨x1,x2,hx1,hx2,h,hy1,hy2⟩),fun h=>?_⟩; rcases (hRp y1 y2).mp h with ⟨a1,a2,_,_,hle,ha1,ha2⟩ | ⟨_,ht⟩
     · rcases ip_inj hwe hy1 ha1 with ⟨_,rfl⟩; rcases ip_inj hwe hy2 ha2 with ⟨_,rfl⟩; exact hle
     · exact (hne_top x2 y2 hy2 ht).elim⟩
  rcases hspp.1.2 pw hpwWp with ⟨u_pw,⟨_,hupw⟩,_⟩; have hu_eq : u = u_pw := (gpk_dsi hGPK hcl hgwo hgwoWp hsp hspp w pw ⟨f_iso,hiso_w⟩).1 u u_pw hgxw hupw; subst hu_eq; rcases hspp.1.2 sw his_sw.2.1 with ⟨u',⟨hu'L,hu'rel⟩,_⟩; have hu'S : E u' S := hS0_sub_S u' ⟨hu'L,Wp,Rp,gxp,gyp,gzp,sw,hgwoWp,hspp,his_sw.2.1,hu'rel⟩; have hstL := gpk_sps hGPK hcl hfree hgwoWp ⟨pw,hpwWp⟩ hspp pw sw u u' hpwWp his_sw.2.1 his_sw.2.2.1 hupw hu'rel; refine ⟨u',huS,hu'S,⟨(hRS u u').mpr ⟨huS,hu'S,hstL.1⟩,fun h=>hstL.2 h.symm⟩,fun z hzS huz=>?_⟩; rcases hS_dichot z hzS with ⟨_,Wz,Rz,gxz,gyz,gzz,wz,hgwoz,hspz,hwz,hgxz⟩ | rfl
  · have ⟨_,_,_,hord_p,hdown1_p,hdown2_p,hcov_p⟩ := gpk_gwc hGPK hgwoWp hgwoz; have hagr_p := gpk_dsi hGPK hcl hgwoWp hgwoz hspp hspz
    by_cases hsw_in : ∃ vz,E vz Wz/\∃ f,ISI E Wp Rp Wz Rz sw vz f
    · rcases hsw_in with ⟨vz,hvz,hpi_sw⟩; rcases hdown1_p pw sw vz hpwWp his_sw.2.2.1.1 hpi_sw with ⟨vp,hvp,hpi_pw⟩
      have hvz_le_wz : RH E Rz vz wz := by
       rcases hgwoz.1.2.1 vz wz hvz hwz with h | h
       · exact h
       · rcases hdown2_p sw wz vz hwz h hpi_sw with ⟨qw,hqw,hpi_qw⟩; have hle_qw : RH E Rp qw sw := (hord_p qw sw wz vz hpi_qw hpi_sw).mpr h; rcases hspp.1.2 qw hqw with ⟨zq,⟨_,hzq⟩,_⟩; have hzeq := (hagr_p qw wz hpi_qw).1 zq z hzq hgxz; subst hzeq; rcases hgwoWp.1.2.1 qw pw hqw hpwWp with hqp | hpq
         · have hzu := (gpk_dsa hGPK hcl hgwoWp hspp qw pw hqw hpwWp hqp).1 zq u hzq hupw; exact (huz.2 (hcl.1.2.2.1 u zq (hSL u huS) (hSL zq hzS) hzu ((hRS u zq).mp huz.1).2.2)).elim
         · by_cases hqpeq : pw = qw
           · subst hqpeq; rw [rh_uq hwe hspp.1 hzq hupw] at huz; exact (huz.2 rfl).elim
           · have := his_sw.2.2.2 qw hqw ⟨hpq,hqpeq⟩; exact (hord_p sw qw vz wz hpi_sw hpi_qw).mp this
      rcases hspz.1.2 vz hvz with ⟨u'',⟨_,hu''⟩,_⟩; have hu'eq := (hagr_p sw vz hpi_sw).1 u' u'' hu'rel hu''; subst hu'eq; exact (hRS u' z).mpr ⟨hu'S,hzS,(gpk_dsa hGPK hcl hgwoz hspz vz wz hvz hwz hvz_le_wz).1 u' z hu'' hgxz⟩
    · have hcov_z : ∀ x,E x Wz->∃ y,E y Wp/\∃ f,ISI E Wp Rp Wz Rz y x f := by
       rcases hcov_p with h1 | h2; exact (hsw_in (h1 sw his_sw.2.1)).elim; exact h2
      rcases hcov_z wz hwz with ⟨qw,hqw,hpi_qw⟩
      have hqw_lt_sw : RS E Rp qw sw := by
       rcases hgwoWp.1.2.1 qw sw hqw his_sw.2.1 with h | h
       · exact ⟨h,fun heq=>hsw_in ⟨wz,hwz,heq ▸ hpi_qw⟩⟩
       · exact (hsw_in (hdown1_p sw qw wz his_sw.2.1 h hpi_qw)).elim
      have hqw_le_pw : RH E Rp qw pw := by
       rcases hgwoWp.1.2.1 qw pw hqw hpwWp with h | h
       · exact h
       · by_cases heq : pw = qw
         · exact heq ▸ hgwoWp.1.1.2.1 qw hqw
         · exact (hqw_lt_sw.2 (hgwoWp.1.1.2.2.1 qw sw hqw his_sw.2.1 hqw_lt_sw.1 (his_sw.2.2.2 qw hqw ⟨h,heq⟩))).elim
      rcases hspp.1.2 qw hqw with ⟨zq,⟨_,hzq⟩,_⟩; have hzeq := (hagr_p qw wz hpi_qw).1 zq z hzq hgxz; subst hzeq; have hzu := (gpk_dsa hGPK hcl hgwoWp hspp qw pw hqw hpwWp hqw_le_pw).1 zq u hzq hupw; exact (huz.2 (hcl.1.2.2.1 u zq (hSL u huS) (hSL zq hzS) hzu ((hRS u zq).mp huz.1).2.2)).elim
  · exact (hRS u' z).mpr ⟨hu'S,hzS,hub_glb.2.1 u' hu'S⟩
 rcases gpk_sg hGPK b with ⟨sb,hsb⟩; rcases gpk_un hGPK S sb with ⟨Ws,hWstar_u⟩
 have hWstar : ∀ u,E u Ws↔E u S\/u = b := fun u=>by rw [hWstar_u,hsb]
 have hRWP : GP E (fun ρ : Fin 5->M =>
  ∃ u v : M,IP E u v (ρ 0) ∧
   ((E u (ρ 1)/\E v (ρ 1)/\RH E (ρ 2) u v)\/(E u (ρ 3)/\v = ρ 4))) :=
  GP.ex (GP.ex ((GP.ip 1 0 2).and (((GP.ma 1 3).and ((GP.ma 0 3).and (GP.rh 4 1 0))).or ((GP.ma 1 5).and (GP.eq 0 6)))))
 rcases hRWP.cp hGPK ![S,rS,Ws,b] with ⟨rWs,hRW_p⟩
 have hRW : ∀ u v,RH E rWs u v↔(E u S/\E v S/\RH E rS u v)\/(E u Ws/\v = b) := fun u v =>
  ⟨fun ⟨p,hp,hm⟩=>by rcases (hRW_p p).mp hm with ⟨u',v',hp',hb⟩; rcases ip_inj hwe hp hp' with ⟨rfl,rfl⟩; exact hb,
   fun hb=>by rcases gpk_pr hGPK u v with ⟨p,hp⟩; exact ⟨p,hp,(hRW_p p).mpr ⟨u,v,hp,hb⟩⟩⟩
 have hgwoWstar : GWO E Ws rWs := by
  refine ⟨⟨⟨fun p hp=>by
   rcases (hRW_p p).mp hp with ⟨u,v,hp',⟨huS,hvS,_⟩ | ⟨huW,rfl⟩⟩
   · exact ⟨u,v,(hWstar u).mpr (o1 huS),(hWstar v).mpr (o1 hvS),hp'⟩
   · exact ⟨u,v,huW,(hWstar v).mpr (o2 rfl),hp'⟩,
   fun x hx=>by rcases (hWstar x).mp hx with hxS | rfl; exact (hRW x x).mpr (o1 ⟨hxS,hxS,hwoS.1.2.1 x hxS⟩); exact (hRW x x).mpr (o2 ⟨hx,rfl⟩),
   fun x y hx hy h1 h2=>by
    rcases (hRW x y).mp h1 with ⟨hxS,hyS,h1S⟩ | ⟨_,rfl⟩
    · rcases (hRW y x).mp h2 with ⟨_,_,h2S⟩ | ⟨_,rfl⟩; exact hwoS.1.2.2.1 x y hxS hyS h1S h2S; exact (hb_not_S hxS).elim
    · rcases (hRW y x).mp h2 with ⟨hyS,_,_⟩ | ⟨_,rfl⟩; exact (hb_not_S hyS).elim; rfl,
   fun x y z hx hy hz h1 h2=>by
    rcases (hRW y z).mp h2 with ⟨hyS,hzS,h2S⟩ | ⟨_,rfl⟩
    · rcases (hRW x y).mp h1 with ⟨hxS,_,h1S⟩ | ⟨_,rfl⟩
      · exact (hRW x z).mpr (o1 ⟨hxS,hzS,hwoS.1.2.2.2 x y z hxS hyS hzS h1S h2S⟩)
      · exact (hb_not_S hyS).elim
    · exact (hRW x z).mpr (o2 ⟨hx,rfl⟩)⟩,
   fun x y hx hy=>by
    rcases (hWstar x).mp hx with hxS | rfl
    · rcases (hWstar y).mp hy with hyS | rfl
      · exact (hwoS.2.1 x y hxS hyS).elim (fun h=>o1 ((hRW x y).mpr (o1 ⟨hxS,hyS,h⟩))) (fun h=>o2 ((hRW y x).mpr (o1 ⟨hyS,hxS,h⟩)))
      · exact o1 ((hRW x y).mpr (o2 ⟨hx,rfl⟩))
    · exact o2 ((hRW y x).mpr (o2 ⟨hy,rfl⟩)),
   fun A hA ⟨x0,hx0A⟩=>by
    by_cases hAS : ∃ x,E x A/\E x S
    · have hP : GP E (fun ρ : Fin 3->M=>E (ρ 0) (ρ 1)/\E (ρ 0) (ρ 2)) := (GP.ma 0 1).and (GP.ma 0 2); rcases hP.cp hGPK ![A,S] with ⟨AS,hAS'⟩; rcases hAS with ⟨x1,hx1A,hx1S⟩; rcases hwoS.2.2 AS (fun x hx=>((hAS' x).mp hx).2) ⟨x1,(hAS' x1).mpr ⟨hx1A,hx1S⟩⟩ with ⟨m,hmAS,hm_least⟩; rcases (hAS' m).mp hmAS with ⟨hmA,hmS⟩; refine ⟨m,hmA,fun y hyA=>?_⟩; rcases (hWstar y).mp (hA y hyA) with hyS | rfl
      · exact (hRW m y).mpr (o1 ⟨hmS,hyS,hm_least y ((hAS' y).mpr ⟨hyA,hyS⟩)⟩)
      · exact (hRW m y).mpr (o2 ⟨hA m hmA,rfl⟩)
    · push Not at hAS
      exact ⟨x0,hx0A,fun y hyA=>(hRW x0 y).mpr (o2 ⟨hA x0 hx0A,((hWstar y).mp (hA y hyA)).resolve_left (hAS y hyA)⟩)⟩⟩,
   fun u hu ⟨v,hv,huv⟩=>by
    rcases (hWstar u).mp hu with huS | rfl
    · by_cases hgt : ∃ w,E w S/\RS E rS u w
      · rcases hgwoS.2 u huS hgt with ⟨u',his⟩; have hu'W : E u' Ws := (hWstar u').mpr (o1 his.2.1); refine ⟨u',hu,hu'W,⟨(hRW u u').mpr (o1 ⟨huS,his.2.1,his.2.2.1.1⟩),his.2.2.1.2⟩,fun z hz huz=>?_⟩; rcases (hWstar z).mp hz with hzS | rfl
        · rcases (hRW u z).mp huz.1 with ⟨_,_,hle⟩ | ⟨_,hzb⟩
          · exact (hRW u' z).mpr (o1 ⟨his.2.1,hzS,his.2.2.2 z hzS ⟨hle,huz.2⟩⟩)
          · exact (hb_not_S (hzb ▸ hzS)).elim
        · exact (hRW u' z).mpr (o2 ⟨hu'W,rfl⟩)
      · push Not at hgt; refine ⟨b,hu,(hWstar b).mpr (o2 rfl),⟨(hRW u b).mpr (o2 ⟨hu,rfl⟩),fun h=>hb_not_S (h ▸ huS)⟩,fun z hz huz=>?_⟩; rcases (hWstar z).mp hz with hzS | hzb
        · rcases (hRW u z).mp huz.1 with ⟨_,_,hle⟩ | ⟨_,hzb'⟩
          · exact (hgt z hzS ⟨hle,huz.2⟩).elim
          · exact (hb_not_S (hzb' ▸ hzS)).elim
        · rw [hzb]; exact (hRW b b).mpr (o2 ⟨(hWstar b).mpr (o2 rfl),rfl⟩)
    · rcases (hRW u v).mp huv.1 with ⟨huS,_,_⟩ | ⟨_,rfl⟩
      · exact (hb_not_S huS).elim
      · exact (huv.2 rfl).elim⟩
 rcases gpk_dse hGPK hcl haL hbL hcL hgwoWstar with ⟨gx,gy,gz,hsp⟩; have hstrict := gpk_sps hGPK hcl hfree hgwoWstar ⟨a,(hWstar a).mpr (o1 haS)⟩ hsp
 have hgx_in_S : ∀ w t,E w Ws->RH E gx w t->E t S := fun w t hw hgx =>
  hS0_sub_S t ⟨(rh_cod hwe hsp.1 hgx).2,Ws,rWs,gx,gy,gz,w,hgwoWstar,hsp,hw,hgx⟩
 have hgx_inc : ∀ u v tu tv,E u Ws->E v Ws->RS E rWs u v →
  RH E gx u tu->RH E gx v tv->RS E rS tu tv := fun u v tu tv hu hv huv htu htv=>by
  have hstL := hstrict u v tu tv hu hv huv htu htv; exact ⟨(hRS tu tv).mpr ⟨hgx_in_S u tu hu htu,hgx_in_S v tv hv htv,hstL.1⟩,fun h=>hstL.2 h.symm⟩
 have hle_gx : ∀ u t,E u S->RH E gx u t->RH E rS u t := by
  by_contra hbad; push Not at hbad; have hP : DP E (fun ρ : Fin 3->M=>∃ t : M,RH E (ρ 1) (ρ 0) t/\¬ RH E (ρ 2) (ρ 0) t) := DP.ex (((GP.rh 2 1 0).td).and (DP.not ((GP.rh 3 1 0).td)))
  have hne : ∃ u,E u S/\∃ t,RH E gx u t/\¬ RH E rS u t := by
   rcases hbad with ⟨u,t,huS,hgx,hn⟩; exact ⟨u,huS,t,hgx,hn⟩
  rcases gpk_min hGPK hgwoS hP ![gx,rS] (by simpa using hne) with ⟨u,huS,hm,hleast⟩; rcases (by simpa using hm : ∃ t,RH E gx u t/\¬ RH E rS u t) with ⟨t,htu,hnot⟩; have htS := hgx_in_S u t ((hWstar u).mpr (o1 huS)) htu
  have htu_st : RS E rS t u := by
   rcases hwoS.2.1 t u htS huS with h | h
   · exact ⟨h,fun heq=>hnot (heq ▸ hwoS.1.2.1 t htS)⟩
   · exact (hnot h).elim
  rcases hsp.1.2 t ((hWstar t).mpr (o1 htS)) with ⟨gt,⟨_,hgt⟩,_⟩
  have hgt_st := hgx_inc t u gt t ((hWstar t).mpr (o1 htS)) ((hWstar u).mpr (o1 huS))
   ⟨(hRW t u).mpr (o1 ⟨htS,huS,htu_st.1⟩),htu_st.2⟩ hgt htu
  have hnot_gt : ¬ RH E rS t gt := fun h =>
   hgt_st.2 (hwoS.1.2.2.1 gt t (hgx_in_S t gt ((hWstar t).mpr (o1 htS)) hgt) htS hgt_st.1 h)
  exact htu_st.2 (hwoS.1.2.2.1 t u htS huS htu_st.1 (hleast t htS (by dsimp; exact ⟨gt,hgt,hnot_gt⟩)))
 have hbW : E b Ws := (hWstar b).mpr (o2 rfl); rcases hsp.1.2 b hbW with ⟨tb,⟨_,htb⟩,_⟩; have htbS := hgx_in_S b tb hbW htb; have htbW : E tb Ws := (hWstar tb).mpr (o1 htbS); rcases hsp.1.2 tb htbW with ⟨gtb,⟨_,hgtb⟩,_⟩; have hst := hgx_inc tb b gtb tb htbW hbW ⟨(hRW tb b).mpr (o2 ⟨htbW,rfl⟩),fun h=>hb_not_S (h ▸ htbS)⟩ hgtb htb; exact hst.2 (hwoS.1.2.2.1 gtb tb (hgx_in_S tb gtb htbW hgtb) htbS hst.1 (hle_gx tb gtb htbS hgtb))
end GPKProof
end OMA.S_mo_405269.Proof
theorem OMA.solution : type_of% @OMA.S_mo_405269.main := ⟨fun _ _ h => OMA.S_mo_405269.Proof.nfu_no_freeCompleteLattice3 h, fun _ _ h => OMA.S_mo_405269.Proof.gpk_no_freeCompleteLattice3 h⟩
