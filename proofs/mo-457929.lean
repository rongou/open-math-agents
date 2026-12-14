import OMAStatements.S_mo_457929

open Finset DihedralGroup RegularWreathProduct Multiplicative Filter
open scoped Pointwise Classical
namespace TorsionBalls

private abbrev D := DihedralGroup 0
private abbrev L := ZMod 5
private abbrev W := RegularWreathProduct (Multiplicative L) D
private def lamp (i : L) : W := ⟨fun x => if x=1 then ofAdd i else 1,r 1⟩
private def rho : W := RegularWreathProduct.inl (sr 0)

private def base : (D → Multiplicative L) →* W where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

private lemma reflTorsion (w : W) (j : ZMod 0) (h : w.right = sr j) : IsOfFinOrder w := by
  have hr : (w^2).right = 1 := by simp [pow_two,h]
  have he : w^2 = base (w^2).left := RegularWreathProduct.ext rfl hr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨2*5,by decide,?_⟩
  rw [pow_mul,he,← map_pow]
  suffices hp : (w^2).left ^ 5 = 1 by rw [hp,map_one]
  funext x
  change ofAdd (5 • ((w^2).left x).toAdd) = 1
  simp only [ofAdd_eq_one,nsmul_eq_mul]
  change (5 : ZMod 5) * _ = 0
  rw [show (5 : ZMod 5) = 0 by decide, zero_mul]

private lemma rhoSq : rho*rho = 1 := by
  unfold rho
  rw [← map_mul]
  simp

private noncomputable def generators : Finset W := by classical exact insert rho (univ.image lamp)
private abbrev H := Subgroup.closure (generators : Set W)
private noncomputable def u (i : L) : H := ⟨lamp i, Subgroup.subset_closure (by classical simp [generators])⟩
private noncomputable def R : H := ⟨rho,Subgroup.subset_closure (by classical simp [generators])⟩
private lemma RR : R*R = 1 := Subtype.ext rhoSq

private noncomputable def K : Finset H := by classical exact {1,R}
private noncomputable def U : Finset H := by classical exact insert 1 ((univ.image u) ∪ (univ.image u)⁻¹)
private noncomputable def A : Finset H := by classical exact K*U*K

private lemma oneA : (1:H) ∈ A := by
  classical
  exact mul_one (1:H) ▸ Finset.mul_mem_mul (mul_one (1:H) ▸
    Finset.mul_mem_mul (by simp [K] : (1:H) ∈ K) (by simp [U] : (1:H) ∈ U)) (by simp [K] : (1:H) ∈ K)

private lemma uA (i : L) : u i ∈ A := by
  classical
  have h1 : (1:H) ∈ K := by simp [K]
  have hu : u i ∈ U := by simp [U]
  simpa [A] using Finset.mul_mem_mul (Finset.mul_mem_mul h1 hu) h1

private lemma stableR (x : H) (hx : x ∈ A) : x*R ∈ A := by
  classical
  obtain ⟨b,hb,k,hk,rfl⟩ := Finset.mem_mul.mp hx
  rw [mul_assoc]
  apply Finset.mul_mem_mul hb
  simp only [K,mem_insert,mem_singleton] at hk ⊢
  rcases hk with rfl|rfl <;> simp [RR]

private lemma symmetricA : A⁻¹ = A := by
  classical
  have hi : R⁻¹ = R := inv_eq_of_mul_eq_one_right RR
  have hk : K⁻¹=K := by ext x; simp [K,hi,inv_eq_iff_eq_inv]
  have hu : U⁻¹=U := by ext x; simp [U,or_comm,or_left_comm,or_assoc]
  simp [A,mul_inv_rev,hk,hu,mul_assoc]

private lemma closureA : Subgroup.closure (A : Set H) = ⊤ := by
  classical
  apply top_unique
  rintro ⟨x,hx⟩ _
  change (⟨x,hx⟩ : H) ∈ Subgroup.closure (A : Set H)
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    change x ∈ generators at hx
    simp only [generators,mem_insert,mem_image,mem_univ,true_and] at hx
    rcases hx with rfl|⟨i,rfl⟩
    · change R ∈ Subgroup.closure (A : Set H)
      exact Subgroup.subset_closure (by simpa using stableR 1 oneA)
    · exact Subgroup.subset_closure (uA i)
  | one => exact Subgroup.one_mem _
  | mul a b ha hb ia ib => exact Subgroup.mul_mem _ (ia (by trivial)) (ib (by trivial))
  | inv a ha ia => exact Subgroup.inv_mem _ (ia (by trivial))

private noncomputable def word : (n : ℕ) → (Fin n → L) → H
  | 0,_ => 1
  | n+1,f => word n (fun i => f i.castSucc) * u (f (Fin.last n))

private lemma word_mem (n : ℕ) (f : Fin n → L) : word n f ∈ A^n := by
  classical
  induction n with
  | zero => simp [word]
  | succ n ih => rw [pow_succ]; exact Finset.mul_mem_mul (ih _) (uA _)

private lemma word_right (n : ℕ) (f : Fin n → L) : (word n f).val.right = r (n:ZMod 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (word n _).val.right * r 1 = _
    rw [ih,r_mul_r]
    rfl

private lemma word_at (n : ℕ) (f : Fin n → L) (j : ℕ) :
    (word n f).val.left (r (j:ZMod 0)) = if h : j<n then ofAdd (f ⟨j,h⟩) else 1 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    change (word n _).val.left (r (j:ZMod 0)) *
      (if (word n _).val.right⁻¹ * r (j:ZMod 0) = 1 then ofAdd (f (Fin.last n)) else 1) = _
    simp only [word_right,inv_r,r_mul_r,one_def,r.injEq,ih]
    by_cases hj : j<n
    · have hne : -(n:ZMod 0)+j ≠ 0 := by change -(n:ℤ)+j ≠ 0; omega
      simp [hj,hne,Nat.lt_succ_of_lt hj]
    · by_cases he : j=n
      · subst j
        simp [Fin.last]
      · have hne : -(n:ZMod 0)+j ≠ 0 := by change -(n:ℤ)+j ≠ 0; omega
        have hnot : ¬j < n+1 := by omega
        simp [hj,hne,hnot]

private lemma growth (n : ℕ) : 5^n ≤ (A^n).card := by
  classical
  have hinj : Function.Injective (word n) := by
    intro f g he
    funext i
    have := congrArg (fun w : H => w.val.left (r (i.val:ZMod 0))) he
    apply ofAdd.injective
    simpa only [word_at,dif_pos i.isLt] using this
  have h := Finset.card_le_card (show univ.image (word n) ⊆ A^n by
    intro x hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    exact word_mem _ _)
  simpa [Finset.card_image_of_injective _ hinj, Fintype.card_fun, ZMod.card] using h

private lemma half (n : ℕ) : (A^(n+1)).card ≤ 2*((A^(n+1)).filter IsOfFinOrder).card := by
  classical
  let B := A^(n+1)
  let F := B.filter IsOfFinOrder
  have hs (x : H) (hx : x ∈ B) : x*R ∈ B := by
    change x ∈ A^(n+1) at hx
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    change a*b*R ∈ A^(n+1)
    rw [mul_assoc,pow_succ]
    exact mul_mem_mul ha (stableR _ hb)
  have ht (x : H) (j : ZMod 0) (hx : x.val.right = sr j) : IsOfFinOrder x := by
    obtain ⟨m,hm,he⟩ := (reflTorsion _ _ hx).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext he⟩
  have sub : B ⊆ F ∪ F.image (fun x => x*R) := by
    intro x hx
    cases he : x.val.right with
    | sr j => exact mem_union_left _ (mem_filter.mpr ⟨hx,ht x j he⟩)
    | r j =>
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨x*R,mem_filter.mpr ⟨hs _ hx,ht (x*R) (-j) ?_⟩,?_⟩
      · change x.val.right * sr 0 = _
        simp [he]
      · rw [mul_assoc,RR,mul_one]
  have h1 := card_le_card sub
  have h2 := card_union_le F (F.image (fun x => x*R))
  have h3 := card_image_le (s := F) (f := fun x => x*R)
  change B.card ≤ 2*F.card
  omega


private abbrev Z := Multiplicative ℤ
private abbrev G := H × Z
private def step : Z := ofAdd 1
private noncomputable def E : Finset Z := {1,step,step⁻¹}
private noncomputable def vert : Finset G := {(1,step),(1,step⁻¹)}
private noncomputable def hor (a : Finset H) : Finset G := a ×ˢ {1}
private noncomputable def S := hor A ∪ vert
private noncomputable def T := A ×ˢ E

private lemma oneE : (1:Z) ∈ E := by simp [E]
private lemma oneS : (1:G) ∈ S := by
  apply mem_union_left
  exact mem_product.mpr ⟨oneA,mem_singleton_self _⟩
private lemma oneT : (1:G) ∈ T := mem_product.mpr ⟨oneA,oneE⟩

private lemma symS : S⁻¹=S := by
  have h1 : (hor A)⁻¹ = hor A := by simp only [hor,Finset.inv_product,symmetricA,Finset.inv_singleton,inv_one]
  have h2 : vert⁻¹ = vert := by
    ext x
    rcases x with ⟨h,z⟩
    simp [vert,Finset.mem_inv',inv_eq_iff_eq_inv,or_comm]
  ext x
  simp only [S,Finset.mem_inv',mem_union]
  simp only [← Finset.mem_inv',h1,h2]
private lemma symT : T⁻¹=T := by
  have h : E⁻¹=E := by ext x; simp [E,inv_eq_iff_eq_inv,or_comm,or_left_comm,or_assoc]
  simp [T,Finset.inv_product,symmetricA,h]

private lemma subST : S ⊆ T := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_product.mpr ⟨h₁,by simpa [mem_singleton.mp h₂] using oneE⟩
  · simp only [vert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> exact mem_product.mpr ⟨oneA,by simp [E]⟩

private lemma closureS : Subgroup.closure (S : Set G) = ⊤ := by
  let K' := Subgroup.closure (S : Set G)
  let inc : H →* G := MonoidHom.inl H Z
  have hhor : ∀ h : H, (h,(1:Z)) ∈ K' := by
    have hsub : Subgroup.closure (A : Set H) ≤ K'.comap inc := by
      apply (Subgroup.closure_le _).mpr
      intro h hh
      exact Subgroup.subset_closure (mem_union_left _ (mem_product.mpr ⟨hh,mem_singleton_self (1:Z)⟩))
    rw [closureA] at hsub
    exact fun h => hsub (Subgroup.mem_top h)
  have hstep : ((1:H),step) ∈ K' := Subgroup.subset_closure (mem_union_right _ (by simp [vert]))
  apply top_unique
  rintro ⟨h,z⟩ _
  have hz := K'.zpow_mem hstep z.toAdd
  have he : ((1:H),step)^z.toAdd = (1,z) := by
    ext <;> simp [step,← ofAdd_zsmul]
  rw [he] at hz
  simpa using K'.mul_mem (hhor h) hz

private lemma hor_pow (n : ℕ) : hor (A^n) ⊆ S^n := by
  have ht : hor A ⊆ S := subset_union_left
  have hm := Finset.pow_subset_pow_left (n := n) ht
  simpa only [hor,Finset.product_pow,Finset.singleton_pow,one_pow] using hm

private lemma Scover (n : ℕ) : S^(n+1) ⊆ hor (A^(n+1)) ∪ S^n*vert := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    rcases mem_union.mp hz with hhor|hv
    · obtain ⟨hzA,hz1⟩ := mem_product.mp hhor
      rcases mem_union.mp (ih hy) with hyh|hyv
      · obtain ⟨hyA,hy1⟩ := mem_product.mp hyh
        apply mem_union_left
        apply mem_product.mpr
        refine ⟨?_,?_⟩
        · rw [pow_succ]; exact mul_mem_mul hyA hzA
        · simp [mem_singleton.mp hy1,mem_singleton.mp hz1]
      · obtain ⟨t,ht,v,hv,rfl⟩ := mem_mul.mp hyv
        have hc : v*z=z*v := by
          simp only [vert,mem_insert,mem_singleton] at hv
          rcases hv with rfl|rfl <;> ext <;> simp [mem_singleton.mp hz1]
        rw [mul_assoc,hc,← mul_assoc]
        apply mem_union_right
        apply mul_mem_mul _ hv
        rw [pow_succ]
        exact mul_mem_mul ht hz
    · exact mem_union_right _ (mul_mem_mul hy hv)

private lemma Scount (n : ℕ) : (S^(n+1)).card ≤ (A^(n+1)).card + 2*(S^n).card := by
  have hv : vert.card ≤ 2 := Finset.card_le_two
  have h1 := card_le_card (Scover n)
  have h2 := card_union_le (hor (A^(n+1))) (S^n*vert)
  have h3 := card_mul_le (s := S^n) (t := vert)
  have hg := Nat.mul_le_mul_left (S^n).card hv
  rw [show (hor (A^(n+1))).card = (A^(n+1)).card by simp [hor]] at h2
  omega

private lemma Sgrowth (n : ℕ) : 5^n ≤ (S^n).card := by
  have h := card_le_card (hor_pow n)
  simp [hor] at h
  exact (growth n).trans h

private lemma jumps (p : ℕ → ℕ) (hg : ∀ n, 5^n ≤ p n) : ∃ᶠ n in atTop, 4*p n ≤ p (n+1) := by
  by_contra h
  have he : ∀ᶠ n in atTop, ¬ 4*p n ≤ p (n+1) := not_frequently.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hpow (m : ℕ) : p (N+m) ≤ 4^m*p N := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hN (N+m) (by omega)
      rw [pow_succ]
      change p (N+m+1) ≤ _
      exact (le_of_lt (lt_of_not_ge h)).trans (by nlinarith [Nat.mul_le_mul_left 4 ih])
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (p N : ℝ) (by norm_num : (1:ℝ) < 5/4)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hm
  have h := (hg (N+m)).trans (hpow m)
  have hle : (5:ℕ)^m ≤ 5^(N+m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hg' : (5:ℝ)^m ≤ 4^m*p N := by exact_mod_cast hle.trans h
  linarith

private noncomputable def ratio {X : Type*} [Group X] (F : Finset X) :=
  (((F.filter IsOfFinOrder).card : ℝ) / F.card)

private lemma ratio_le_one {X : Type*} [Group X] (F : Finset X) : ratio F ≤ 1 := by
  unfold ratio
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_filter_le F IsOfFinOrder

private lemma ballPow {X : Type*} [Group X] [inst : DecidableEq X] (B : Finset X) (hi : B⁻¹=B) (hb : 1 ∈ B) (n : ℕ) :
    OMA.S_mo_457929.wordBall B n = B^n := by
  unfold OMA.S_mo_457929.wordBall
  rw [Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) inst]
  simp only [hi,Finset.union_self,Finset.insert_eq_of_mem hb]

private lemma cmpS : (1/4:ℝ) ≤ OMA.S_mo_457929.upperTorsionDensity S := by
  have hb (n : ℕ) : OMA.S_mo_457929.wordBall S n = S^n := ballPow S symS oneS n
  unfold OMA.S_mo_457929.upperTorsionDensity
  simp_rw [hb]
  change _ ≤ limsup (fun n : ℕ => ratio (S^n)) atTop
  rw [← limsup_nat_add (fun n : ℕ => ratio (S^n)) 1]
  apply le_limsup_of_frequently_le _ (show atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => ratio (S^(n+1))) from ⟨1,by change ∀ᶠ n : ℕ in atTop, ratio (S^(n+1)) ≤ 1; exact Eventually.of_forall fun n => ratio_le_one _⟩)
  apply (jumps _ Sgrowth).mono
  intro n hj
  have hsub : hor ((A^(n+1)).filter IsOfFinOrder) ⊆ (S^(n+1)).filter IsOfFinOrder := by
    rintro ⟨x,z⟩ hx
    obtain ⟨hx,hz⟩ := mem_product.mp hx
    obtain ⟨hm,ht⟩ := mem_filter.mp hx
    have hz' : z=1 := mem_singleton.mp hz
    subst z
    refine mem_filter.mpr ⟨hor_pow _ (mem_product.mpr ⟨hm,mem_singleton_self _⟩),?_⟩
    obtain ⟨m,hm,he⟩ := ht.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by ext <;> simp [he]⟩
  have hf := card_le_card hsub
  simp [hor] at hf
  have h := Scount n
  have hh := half n
  have hp : 0 < (S^(n+1)).card := card_pos.mpr ⟨1,one_mem_pow oneS⟩
  change (1/4:ℝ) ≤ _ / _
  apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
  have hfinal : (S^(n+1)).card ≤ 4*((S^(n+1)).filter IsOfFinOrder).card := by omega
  linarith [show ((S^(n+1)).card:ℝ) ≤ 4*((S^(n+1)).filter IsOfFinOrder).card by exact_mod_cast hfinal]

private lemma verticalGrowth (n : ℕ) : n+1 ≤ (E^n).card := by
  let v (i : Fin (n+1)) : Z := ofAdd (i.val:ℤ)
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (ofAdd.injective h : (i.val:ℤ) = j.val)
  have hs : step ∈ E := by simp [E]
  have h := card_le_card (show univ.image v ⊆ E^n by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply Finset.pow_subset_pow_right oneE (Nat.le_of_lt_succ i.isLt)
    have he : v i = step^i.val := by simp [v,step,← ofAdd_nsmul]
    rw [he]
    exact pow_mem_pow hs)
  simpa [Finset.card_image_of_injective _ hi] using h

private lemma cmpT : OMA.S_mo_457929.upperTorsionDensity T = 0 := by
  have hb (n : ℕ) : OMA.S_mo_457929.wordBall T n = (A^n) ×ˢ (E^n) := by
    rw [ballPow T symT oneT, T,Finset.product_pow]
  unfold OMA.S_mo_457929.upperTorsionDensity
  simp_rw [hb]
  apply Tendsto.limsup_eq
  apply squeeze_zero (fun _ => by positivity) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  have hsub : (((A^n) ×ˢ (E^n)).filter IsOfFinOrder) ⊆ hor (A^n) := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    obtain ⟨m,hm,he⟩ := ht.exists_pow_eq_one
    have hz : IsOfFinOrder x.2 := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg Prod.snd he⟩
    exact mem_product.mpr ⟨(mem_product.mp hx).1,mem_singleton.mpr hz.eq_one'⟩
  have h := card_le_card hsub
  simp [hor] at h
  have hp : 0 < (A^n).card := card_pos.mpr ⟨1,one_mem_pow oneA⟩
  have hz := verticalGrowth n
  have hpz : 0 < (E^n).card := by omega
  rw [card_product,Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : ((((A^n) ×ˢ (E^n)).filter IsOfFinOrder).card : ℝ) ≤ (A^n).card := by exact_mod_cast h
  have hv : (n:ℝ)+1 ≤ (E^n).card := by exact_mod_cast hz
  grw [hh,hv]
  simp

end TorsionBalls

open TorsionBalls in
theorem OMA.solution : type_of% @OMA.S_mo_457929.main := by
  intro h
  have he := h G S T closureS (top_unique (closureS ▸ Subgroup.closure_mono (show (S : Set G) ⊆ (T : Set G) from subST)))
  have hpos := cmpS
  rw [he,cmpT] at hpos
  norm_num at hpos
