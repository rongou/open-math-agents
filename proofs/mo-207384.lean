import OMAStatements.S_mo_207384

namespace AffineFreeObstruction

abbrev V := Multiplicative (Fin 2 × Fin 2)
abbrev Q := MulAut V
abbrev E := SemidirectProduct V Q (MonoidHom.id Q)
def vec (x y:Fin 2) : V := Multiplicative.ofAdd (x,y)
def A : Q where
  toFun p := vec p.toAdd.2 p.toAdd.1
  invFun p := vec p.toAdd.2 p.toAdd.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
def B : Q where
  toFun p := vec (p.toAdd.1+p.toAdd.2) p.toAdd.1
  invFun p := vec p.toAdd.2 (p.toAdd.1-p.toAdd.2)
  left_inv p := by
    show ((p.toAdd.1,p.toAdd.1+p.toAdd.2-p.toAdd.1):Fin 2 × Fin 2)=p.toAdd
    simp
  right_inv p := by
    show ((p.toAdd.2+(p.toAdd.1-p.toAdd.2),p.toAdd.2):Fin 2 × Fin 2)=p.toAdd
    simp
  map_mul' p q := by
    show (p.toAdd.1+q.toAdd.1+(p.toAdd.2+q.toAdd.2),p.toAdd.1+q.toAdd.1)=
      (p.toAdd.1+p.toAdd.2+(q.toAdd.1+q.toAdd.2),p.toAdd.1+q.toAdd.1)
    congr 1 <;> abel

def action (g:E) (v:V) := g.left * g.right v
def line (v:V) : Prop := v.toAdd.2=0
def good (g:E) : Prop := ∀ v:V,line (action g v) ↔ line v
theorem action_mul (f g:E) (v:V) : action (f*g) v=action f (action g v) := by
  simp [action,mul_assoc]
theorem act_one (v:V) : action 1 v=v := by simp [action]
def K : Subgroup E where
  carrier := good
  one_mem' := fun v => by rw [act_one]
  mul_mem' {f g} hf hg := fun v => (by rw [action_mul]; exact (hf _).trans (hg v))
  inv_mem' {g} hg := fun v => by
    have H := hg (action g⁻¹ v)
    rw [← action_mul,mul_inv_cancel,act_one] at H
    exact H.symm

def U {G:Type*} [Group G] (x y:G) := x*x*y⁻¹*x*y
def T {G:Type*} [Group G] (x y:G) := x⁻¹*U x y*y
theorem certificate : ∀ a b:V,
    good (U (⟨a,A⟩:E) ⟨b,B⟩) ∧ good (T (⟨a,A⟩:E) ⟨b,B⟩) := by
  unfold good line
  decide +kernel

abbrev F := FreeGroup ℕ
def x (n:ℕ) : F := FreeGroup.of n
def rho : F →* Q := FreeGroup.lift (fun n => if n=0 then A else B)
def proj : E →* Q := SemidirectProduct.rightHom
def H : Subgroup F where
  carrier := {g | ∀ f:F →* E,proj.comp f=rho → f g∈K}
  one_mem' f _ := by rw [map_one]; exact K.one_mem
  mul_mem' hg hh f hf := by rw [map_mul]; exact K.mul_mem (hg f hf) (hh f hf)
  inv_mem' hg f hf := by rw [map_inv]; exact K.inv_mem (hg f hf)

theorem generators (n:ℕ) : U (x 0) (x (n+1))∈H ∧ T (x 0) (x (n+1))∈H := by
  have E' (f:F→*E) (hf:proj.comp f=rho) :
      f (x 0)=⟨(f (x 0)).left,A⟩ ∧ f (x (n+1))=⟨(f (x (n+1))).left,B⟩ := by
    constructor
    · apply SemidirectProduct.ext
      · rfl
      · simpa [rho,proj,x] using DFunLike.congr_fun hf (x 0)
    · apply SemidirectProduct.ext
      · rfl
      · simpa [rho,proj,x] using DFunLike.congr_fun hf (x (n+1))
  constructor
  · intro f hf
    obtain ⟨ha,hb⟩ := E' f hf
    show good (f (U _ _))
    have C := (certificate (f (x 0)).left (f (x (n+1))).left).1
    rw [← ha,← hb] at C
    simpa only [U,map_mul,map_inv] using C
  · intro f hf
    obtain ⟨ha,hb⟩ := E' f hf
    show good (f (T _ _))
    have C := (certificate (f (x 0)).left (f (x (n+1))).left).2
    rw [← ha,← hb] at C
    simpa only [T,U,map_mul,map_inv] using C

theorem generates : Subgroup.closure (↑H ∪ {x 0})=⊤ := by
  let L := Subgroup.closure (↑H ∪ {x 0})
  have x0 : x 0∈L := Subgroup.subset_closure (Or.inr rfl)
  have incl : H≤L := fun _ h => Subgroup.subset_closure (Or.inl h)
  apply top_unique
  rw [← FreeGroup.closure_range_of ℕ]
  apply (Subgroup.closure_le L).mpr
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero => exact x0
  | succ n =>
    obtain ⟨hu,ht⟩ := generators n
    have h := L.mul_mem (L.mul_mem (L.inv_mem (incl hu)) x0) (incl ht)
    show x (n+1)∈L
    simpa only [T,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using h

end AffineFreeObstruction
open AffineFreeObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207384.main) := by
  intro claim
  obtain ⟨ι,b,i,hi⟩ := claim H generates
  let assign (j:ι) : E := ⟨vec 0 1,rho (b j)⟩
  let f : F→*E := b.lift assign
  have he (j:ι) : f (b j)=assign j := by simp [f,FreeGroupBasis.lift]
  have hf : proj.comp f=rho := b.ext_hom _ _ (fun j => by
    show (f (b j)).right=rho (b j)
    rw [he])
  have hg : good (assign i) := he i ▸ hi f hf
  have hbad := (hg 1).mpr rfl
  change ((vec 0 1)*rho (b i) (1:V)).toAdd.2=0 at hbad
  rw [map_one,mul_one] at hbad
  exact (by decide : (1:Fin 2) ≠ 0) hbad
