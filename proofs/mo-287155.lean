import OMAStatements.S_mo_287155
import Mathlib

open OMA.S_mo_287155

namespace OMA.P_mo_287155

open Formula Prov

lemma copy {b Γ A} (h : A ∈ Γ) : Prov b Γ [] A :=
  Prov.derelict h (Prov.id Γ A)

lemma shiftSub (A : Formula) (c : ℕ) :
    (A.shift (c+1)).subst c c = A := by
  induction A generalizing c with
  | atom p x =>
    simp only [Formula.shift, Formula.subst, Formula.atom.injEq, true_and]
    unfold shiftVar substVar
    split <;> split <;> (try split) <;> omega
  | ex A ih => simp [Formula.shift, Formula.subst, ih]
  | _ => simp_all [Formula.shift, Formula.subst]

def sem : Formula → ℕ → Prop
  | .atom _ _, n => n = 1
  | .one, n => n = 0
  | .zero, _ => False
  | .top, _ => True
  | .tensor A B, n => ∃ x y, sem A x ∧ sem B y ∧ x+y=n
  | .lolli A B, n => ∀ x, sem A x → sem B (n+x)
  | .oplus A B, n => sem A n ∨ sem B n
  | .with_ A B, n => sem A n ∧ sem B n
  | .bang A, n => n=0 ∧ sem A 0
  | .ex A, n => sem A n

lemma sem_shift (A : Formula) (c : ℕ) : sem (A.shift c) = sem A := by
  induction A generalizing c <;> simp_all [Formula.shift, sem]

lemma sem_subst (A : Formula) (c t : ℕ) : sem (A.subst c t) = sem A := by
  induction A generalizing c t <;> simp_all [Formula.subst, sem]

def ctx : List Formula → ℕ → Prop
  | [], n => n=0
  | A::Δ, n => ∃ x y, sem A x ∧ ctx Δ y ∧ x+y=n

lemma ctx_append (L M : List Formula) (n : ℕ) :
    ctx (L++M) n ↔ ∃ x y, ctx L x ∧ ctx M y ∧ x+y=n := by
  induction L generalizing n with
  | nil => simp [ctx]
  | cons A L ih =>
    simp only [List.cons_append, ctx, ih]
    constructor
    · rintro ⟨a,b,ha,⟨x,y,hx,hy,hb⟩,hn⟩
      exact ⟨a+x,y,⟨a,x,ha,hx,rfl⟩,hy,by omega⟩
    · rintro ⟨u,y,⟨a,x,ha,hx,hu⟩,hy,hn⟩
      exact ⟨a,x+y,ha,⟨x,y,hx,hy,rfl⟩,by omega⟩

lemma ctx_perm {L M : List Formula} (h : List.Perm L M) (n : ℕ) :
    ctx L n ↔ ctx M n := by
  induction h generalizing n with
  | nil => rfl
  | cons A h ih => simp [ctx, ih]
  | swap A B L =>
    simp only [ctx]
    constructor <;> rintro ⟨a,b,ha,⟨c,d,hc,hd,hb⟩,hn⟩ <;>
      exact ⟨c,a+d,hc,⟨a,d,ha,hd,rfl⟩,by omega⟩
  | trans h k ih1 ih2 => exact (ih1 n).trans (ih2 n)

lemma ctx_shift (L : List Formula) : ctx (L.map (Formula.shift 0)) = ctx L := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [ctx, sem_shift, ih]

def modal (Γ : List Formula) : Prop := ∀ A ∈ Γ, sem A 0

lemma modal_cons (A : Formula) (Γ : List Formula) :
    modal (A::Γ) ↔ sem A 0 ∧ modal Γ := by
  simp [modal]

lemma modal_shift (Γ : List Formula) : modal (Γ.map (Formula.shift 0)) ↔ modal Γ := by
  simp [modal, sem_shift]

lemma sound {b Γ Δ C} (h : Prov b Γ Δ C) :
    modal Γ → ∀ n, ctx Δ n → sem C n := by
  induction h with
  | id Γ A => simp [ctx]
  | exchLin hp _ ih => exact fun hg n hn => ih hg n ((ctx_perm hp n).mpr hn)
  | modalSub hs _ ih => exact fun hg => ih (fun A hA => hg A (hs A hA))
  | derelict hm _ ih =>
    exact fun hg n hn => ih hg n ⟨0,n,hg _ hm,hn,by omega⟩
  | oneR => simp [ctx, sem]
  | oneL _ ih => simpa [ctx, sem] using ih
  | zeroL => simp [ctx, sem]
  | topR => simp [sem]
  | tensorL _ ih =>
    intro hg n hn
    obtain ⟨u,v,⟨a,b,ha,hb,hu⟩,hv,hn⟩ := hn
    exact ih hg n ⟨a,b+v,ha,⟨b,v,hb,hv,rfl⟩,by omega⟩
  | tensorR _ _ ih1 ih2 =>
    intro hg n hn
    obtain ⟨x,y,hx,hy,hn⟩ := (ctx_append _ _ _).mp hn
    exact ⟨x,y,ih1 hg x hx,ih2 hg y hy,hn⟩
  | lolliL _ _ ih1 ih2 =>
    intro hg n hn
    obtain ⟨u,v,hu,hv,hN⟩ := hn
    obtain ⟨x,y,hx,hy,hv⟩ := (ctx_append _ _ _).mp hv
    exact ih2 hg n ⟨u+x,y,hu x (ih1 hg x hx),hy,by omega⟩
  | lolliR _ ih =>
    intro hg n hn x hx
    exact ih hg (n+x) ⟨x,n,hx,hn,by omega⟩
  | oplusL _ _ ih1 ih2 =>
    rintro hg n ⟨x,y,hx|hx,hy,hn⟩
    · exact ih1 hg n ⟨x,y,hx,hy,hn⟩
    · exact ih2 hg n ⟨x,y,hx,hy,hn⟩
  | oplusR1 _ ih => exact fun hg n hn => Or.inl (ih hg n hn)
  | oplusR2 _ ih => exact fun hg n hn => Or.inr (ih hg n hn)
  | withL1 _ ih =>
    rintro hg n ⟨x,y,hx,hy,hn⟩
    exact ih hg n ⟨x,y,hx.1,hy,hn⟩
  | withL2 _ ih =>
    rintro hg n ⟨x,y,hx,hy,hn⟩
    exact ih hg n ⟨x,y,hx.2,hy,hn⟩
  | withR _ _ ih1 ih2 => exact fun hg n hn => ⟨ih1 hg n hn,ih2 hg n hn⟩
  | exL _ ih => simpa [modal_shift, ctx, sem_shift, sem, ctx_shift] using ih
  | exR t _ ih => simpa [sem_subst, sem] using ih
  | bangL _ ih =>
    rintro hg n ⟨x,y,⟨hx,hA⟩,hy,hn⟩
    subst x
    have hyN : y=n := by omega
    exact ih ((modal_cons _ _).mpr ⟨hA,hg⟩) n (hyN ▸ hy)
  | bangR _ ih =>
    intro hg n hn
    change n=0 at hn
    exact ⟨hn,ih hg 0 rfl⟩
  | modalTensorL _ ih =>
    intro hg
    obtain ⟨⟨x,y,hx,hy,hn⟩,hΓ⟩ := (modal_cons _ _).mp hg
    have hx0 : x=0 := by omega
    have hy0 : y=0 := by omega
    subst x
    subst y
    exact ih ((modal_cons _ _).mpr ⟨hx,(modal_cons _ _).mpr ⟨hy,hΓ⟩⟩)
  | modalOplusL _ _ ih1 ih2 =>
    intro hg
    obtain ⟨hA|hB,hΓ⟩ := (modal_cons _ _).mp hg
    · exact ih1 ((modal_cons _ _).mpr ⟨hA,hΓ⟩)
    · exact ih2 ((modal_cons _ _).mpr ⟨hB,hΓ⟩)
  | modalZeroL => simp [modal_cons, sem]
  | modalExL _ ih => simpa [modal_cons, modal_shift, sem_shift, ctx_shift, sem] using ih
  | cutLin _ _ _ ih1 ih2 =>
    intro hg n hn
    obtain ⟨x,y,hx,hy,hn⟩ := (ctx_append _ _ _).mp hn
    exact ih2 hg n ⟨x,y,ih1 hg x hx,hy,hn⟩
  | cutModal _ _ _ ih1 ih2 =>
    exact fun hg => ih2 ((modal_cons _ _).mpr ⟨ih1 hg 0 rfl,hg⟩)

def wt : Formula → ℤ
  | .atom p _ => if p=0 then 1 else -1
  | .tensor A B => wt A+wt B
  | .lolli A B => wt B-wt A
  | _ => 0

def isL : Formula → Prop
  | .lolli _ _ => True
  | _ => False

def good : Formula → Prop
  | .atom _ _ => True
  | .one => True
  | .tensor A B | .lolli A B => good A ∧ good B
  | .bang A => good A ∧ isL A ∧ wt A=0
  | _ => False

def gm (Γ : List Formula) := ∀ A ∈ Γ, good A ∧ isL A ∧ wt A=0
def gl (Δ : List Formula) := ∀ A ∈ Δ, good A
def total (Δ : List Formula) := (Δ.map wt).sum

lemma gm_cons (A : Formula) (Γ : List Formula) :
    gm (A::Γ) ↔ (good A ∧ isL A ∧ wt A=0) ∧ gm Γ := by simp [gm]
lemma gl_cons (A : Formula) (Δ : List Formula) :
    gl (A::Δ) ↔ good A ∧ gl Δ := by simp [gl]
lemma gl_append (L M : List Formula) :
    gl (L++M) ↔ gl L ∧ gl M := by simp [gl, List.mem_append, or_imp, forall_and]
lemma total_cons (A : Formula) (Δ : List Formula) :
    total (A::Δ) = wt A + total Δ := rfl
lemma total_append (L M : List Formula) :
    total (L++M) = total L + total M := by simp [total]
lemma total_perm {L M : List Formula} (h : List.Perm L M) :
    total L = total M := (h.map wt).sum_eq

lemma cutfree {Γ Δ C} (h : Prov false Γ Δ C) :
    gm Γ → gl Δ → good C → total Δ = wt C := by
  induction h with
  | exchLin hp _ ih =>
    intro hg hd hc
    exact (total_perm hp).symm.trans (ih hg (fun A hA => hd A (hp.mem_iff.mp hA)) hc)
  | modalSub hs _ ih => exact fun hg => ih (fun A hA => hg A (hs A hA))
  | derelict hm _ ih =>
    intro hg hd hc
    obtain ⟨ha,_,hw⟩ := hg _ hm
    simpa [total_cons, hw] using ih hg ((gl_cons _ _).mpr ⟨ha,hd⟩) hc
  | tensorL _ ih =>
    simp only [gl_cons, good, total_cons, wt] at *
    grind
  | tensorR _ _ ih1 ih2 =>
    simp only [gl_append, good, total_append, wt]
    grind
  | lolliL _ _ ih1 ih2 =>
    simp only [gl_cons, gl_append, good, total_cons, total_append, wt] at *
    grind
  | lolliR _ ih =>
    simp only [gl_cons, good, total_cons, wt] at *
    grind
  | bangL _ ih =>
    simp only [gl_cons, good, total_cons, wt, gm_cons] at *
    grind
  | bangR _ ih => simp [total, wt]
  | modalTensorL _ ih => simp [gm_cons, isL]
  | modalOplusL _ _ ih1 ih2 => simp [gm_cons, isL]
  | modalZeroL => simp [gm_cons, isL]
  | modalExL _ ih => simp [gm_cons, isL]
  | cutLin e => cases e
  | cutModal e => cases e
  | id => simp [total]
  | oneR => simp [total, wt]
  | oneL _ ih => simpa [gl_cons, good, total_cons, wt] using ih
  | zeroL => simp [gl_cons, good]
  | topR => simp [good]
  | oplusL _ _ ih1 ih2 => simp [gl_cons, good]
  | oplusR1 _ ih => simp [good]
  | oplusR2 _ ih => simp [good]
  | withL1 _ ih => simp [gl_cons, good]
  | withL2 _ ih => simp [gl_cons, good]
  | withR _ _ ih1 ih2 => simp [good]
  | exL _ ih => simp [gl_cons, good]
  | exR t _ ih => simp [good]

lemma fromBang {A C} (h : Prov true [A] [] C) : Prov true [] [.bang A] C :=
  bangL h

lemma intoBang {A B C} (h : Prov true [B,A] [] C) :
    Prov true [] [.tensor (.bang A) (.bang B)] (.bang C) :=
  tensorL (bangL (bangL (bangR h)))

end OMA.P_mo_287155

open OMA.P_mo_287155 Formula Prov

theorem OMA.solution : type_of% @OMA.S_mo_287155.main := by
  refine ⟨fun A B => ?_, ?_, ?_⟩
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
    · exact fromBang (modalTensorL (tensorR (bangR (copy (by simp))) (bangR (copy (by simp)))))
    · exact intoBang (tensorR (copy (by simp)) (copy (by simp)))
    · exact fromBang (modalOplusL (oplusR1 (bangR (copy (by simp)))) (oplusR2 (bangR (copy (by simp)))))
    · exact oplusL (fromBang (bangR (oplusR1 (copy (by simp))))) (fromBang (bangR (oplusR2 (copy (by simp)))))
    · apply fromBang
      apply modalExL
      simp only [List.map_nil, Formula.shift]
      apply exR 0
      simpa only [Formula.subst, shiftSub] using (bangR (copy (b:=true) (Γ:=[A]) (A:=A) (by simp)))
    · apply exL
      simp only [List.map_nil, Formula.shift]
      apply bangL
      apply bangR
      apply exR 0
      simpa only [shiftSub] using (copy (b:=true) (Γ:=[A]) (A:=A) (by simp))
    · exact fromBang (oneR _)
    · exact oneL (bangR (oneR _))
    · exact fromBang (modalZeroL _ _ _)
    · exact zeroL _ _ _
    · exact fromBang (copy (by simp))
    · exact fromBang (bangR (bangR (copy (by simp))))
    · exact fromBang (tensorR (bangR (copy (by simp))) (bangR (copy (by simp))))
    · exact fromBang (oneR _)
    · exact fromBang (tensorR (bangR (derelict (A := .with_ A B) (by simp) (withL1 (Prov.id _ _))))
        (bangR (derelict (A := .with_ A B) (by simp) (withL2 (Prov.id _ _)))))
    · exact intoBang (withR (copy (by simp)) (copy (by simp)))
  · have hg : modal [] := by simp [modal]
    refine ⟨?_,?_,?_,?_⟩ <;> intro h
    · exact sound h hg 0 rfl
    · have hh := sound h hg 1 (by simp [ctx, sem])
      simp [sem] at hh
    · have hh := sound h hg 1 (by simp [ctx, sem])
      simp [sem] at hh
    · have hh := sound h hg 1 (by simp [ctx, sem])
      simp [sem] at hh
  · constructor
    · apply fromBang
      apply cutModal rfl (A := .tensor (.atom 0 0) (.atom 1 0))
      · exact derelict (by simp) (lolliL (oneR _) (Prov.id _ _))
      · exact modalTensorL (copy (by simp))
    · intro h
      have hh := cutfree h (by simp [gm]) (by simp [gl_cons, gl, good, wt, isL]) (by trivial)
      norm_num [total, wt] at hh
