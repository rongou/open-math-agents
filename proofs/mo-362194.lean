import OMAStatements.S_mo_362194
open OMA.S_mo_362194
open Set Topology

open unitInterval

noncomputable def moA (z : Circle) : ℝ := 2 * Real.pi * (z : ℂ).im

noncomputable def moF (z : Circle) : Circle := Circle.exp (moA z)

lemma moA_cont : Continuous moA :=
  continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)

lemma moF_cont : Continuous moF := Circle.exp.continuous.comp moA_cont

abbrev moD := ℕ × (I × Circle)

noncomputable def moE (d : moD) : ℝ × (ℂ × ℂ) :=
  let t : ℂ := (d.2.1 : ℝ)
  ((d.1 : ℝ) + (d.2.1 : ℝ),
    (1 - t) * (d.2.2 : ℂ) + t * (moF d.2.2 : ℂ),
    t * (1 - t) * ((d.2.2 : ℂ) - 1))

abbrev moX := Set.range moE

noncomputable def moQ (d : moD) : moX := ⟨moE d, ⟨d, rfl⟩⟩

lemma moE_cont : Continuous moE := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  have ht : Continuous (fun d : I × Circle => ((d.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous (fun d : I × Circle => (d.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous (fun d : I × Circle => (moF d.2 : ℂ)) :=
    continuous_subtype_val.comp (moF_cont.comp continuous_snd)
  change Continuous (fun d : I × Circle => ((n : ℝ) + (d.1 : ℝ),
    (1 - ((d.1 : ℝ) : ℂ)) * (d.2 : ℂ) + ((d.1 : ℝ) : ℂ) * (moF d.2 : ℂ),
    ((d.1 : ℝ) : ℂ) * (1 - ((d.1 : ℝ) : ℂ)) * ((d.2 : ℂ) - 1)))
  exact (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
    (((continuous_const.sub ht).mul hz |>.add (ht.mul hf)).prodMk
      ((ht.mul (continuous_const.sub ht)).mul (hz.sub continuous_const)))

lemma moQ_cont : Continuous moQ := moE_cont.subtype_mk _

lemma moQ_surj : Function.Surjective moQ := by
  rintro ⟨x, d, rfl⟩
  exact ⟨d, rfl⟩

lemma moQ_seam (n : ℕ) (z : Circle) :
    moQ (n, 1, z) = moQ (n + 1, 0, moF z) := by
  apply Subtype.ext
  simp [moQ, moE]

lemma moQ_eq {d e : moD} (h : moQ d = moQ e) :
    d = e ∨ (∃ n z w, d = (n, 1, z) ∧ e = (n, 1, w) ∧ moF z = moF w) ∨ (∃ n z, d = (n, 1, z) ∧ e = (n + 1, 0, moF z)) ∨
      (∃ n z, e = (n, 1, z) ∧ d = (n + 1, 0, moF z)) := by
  obtain ⟨n,t,z⟩ := d
  obtain ⟨m,s,w⟩ := e
  have he := congrArg Subtype.val h
  have hh : (n : ℝ) + (t : ℝ) = (m : ℝ) + (s : ℝ) := congrArg Prod.fst he
  have hs := s.property
  have ht := t.property
  rcases lt_trichotomy n m with hn | rfl | hn
  · have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
    have hm : m = n+1 := by exact_mod_cast (show (m : ℝ) = (n : ℝ) + 1 by linarith [hs.1, ht.2])
    have ht' : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith [hs.1, ht.2])
    have hs' : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith [hs.1, ht.2])
    subst m
    subst t
    subst s
    have hw : w = moF z := Circle.coe_injective (by
      have hh := congrArg (fun x : ℝ × (ℂ × ℂ) => x.2.1) he
      simpa [moQ, moE] using hh.symm)
    exact Or.inr (Or.inr (Or.inl ⟨n,z,rfl,by rw [hw]⟩))
  · have ht' : t = s := Subtype.ext (by linarith)
    subst s
    have h1 := congrArg (fun x : ℝ × (ℂ × ℂ) => x.2.1) he
    have h2 := congrArg (fun x : ℝ × (ℂ × ℂ) => x.2.2) he
    by_cases h0 : t = 0
    · have hh' : z = w := Circle.coe_injective (by simpa [moQ, moE, h0] using h1)
      exact Or.inl (by rw [hh'])
    by_cases h1' : t = 1
    · subst t
      exact Or.inr (Or.inl ⟨n,z,w,rfl,rfl,Circle.coe_injective (by simpa [moQ, moE] using h1)⟩)
    · have hzw : (z : ℂ) = (w : ℂ) := by
        have hc : ((t : ℝ) : ℂ) * (1 - ((t : ℝ) : ℂ)) ≠ 0 := by
          apply mul_ne_zero
          · exact_mod_cast (show (t : ℝ) ≠ 0 from fun h => h0 (Subtype.ext h))
          · apply sub_ne_zero.mpr
            exact_mod_cast (show (1 : ℝ) ≠ t from fun h => h1' (Subtype.ext h.symm))
        have hh : (z : ℂ) - 1 = (w : ℂ) - 1 := mul_left_cancel₀ hc h2
        linear_combination hh
      exact Or.inl (by rw [Circle.coe_injective hzw])
  · have hnm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hm : n = m+1 := by exact_mod_cast (show (n : ℝ) = (m : ℝ) + 1 by linarith [ht.1, hs.2])
    have ht' : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [ht.1, hs.2])
    have hs' : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith [ht.1, hs.2])
    subst n
    subst t
    subst s
    have hw : z = moF w := Circle.coe_injective (by
      have hh := congrArg (fun x : ℝ × (ℂ × ℂ) => x.2.1) he
      simpa [moQ, moE] using hh)
    exact Or.inr (Or.inr (Or.inr ⟨m,w,rfl,by rw [hw]⟩))

universe u v

lemma moQprod_closed {P : Type v} [TopologicalSpace P] [CompactSpace P] [T2Space P] :
    IsClosedMap (fun x : P × moD => (x.1, moQ x.2)) := by
  let f : P × moD → P × moX := fun x => (x.1, moQ x.2)
  have hc : Continuous f := continuous_fst.prodMk (moQ_cont.comp continuous_snd)
  intro S hS
  let j (n : ℕ) (p : P × (I × Circle)) : P × moD := (p.1, n, p.2)
  have hj (n : ℕ) : Continuous (j n) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  let T (n : ℕ) := (f ∘ j n) '' ((j n) ⁻¹' S)
  have hT (n : ℕ) : IsClosed (T n) :=
    (((hS.preimage (hj n)).isCompact).image (hc.comp (hj n))).isClosed
  have hlocal : LocallyFinite T := by
    intro p
    let g : P × moX → ℝ := fun x => x.2.val.1
    have hg : Continuous g := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    refine ⟨{x | g x < g p + 1}, (isOpen_lt hg continuous_const).mem_nhds (by dsimp; linarith), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (g p + 1)
    apply (Set.finite_lt_nat N).subset
    rintro n ⟨x, ⟨a, ha, rfl⟩, hx⟩
    have hh : (n : ℝ) ≤ g (f (j n a)) := by
      change (n : ℝ) ≤ (n : ℝ) + (a.2.1 : ℝ)
      linarith [a.2.1.property.1]
    change g (f (j n a)) < g p + 1 at hx
    exact_mod_cast (show (n : ℝ) < N by linarith)
  have he : f '' S = ⋃ n, T n := by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨p,n,a⟩, h, rfl⟩
      exact ⟨n, (p,a), h, rfl⟩
    · rintro ⟨n,a,h,rfl⟩
      exact ⟨j n a,h,rfl⟩
  rw [he]
  exact hlocal.isClosed_iUnion hT
 
lemma moQprod_quot {P : Type v} [TopologicalSpace P] [CompactSpace P] [T2Space P] :
    IsQuotientMap (fun x : P × moD => (x.1, moQ x.2)) := by
  apply moQprod_closed.isQuotientMap (continuous_fst.prodMk (moQ_cont.comp continuous_snd))
  rintro ⟨p,x⟩
  obtain ⟨d,rfl⟩ := moQ_surj x
  exact ⟨(p,d),rfl⟩

noncomputable def moRep (x : moX) : moD := Classical.choose (moQ_surj x)

lemma moRep_eq (x : moX) : moQ (moRep x) = x := Classical.choose_spec (moQ_surj x)

lemma moDesc {P : Type v} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {Y : Type u} [TopologicalSpace Y] (F : P → moD → Y)
    (hs : ∀ p n z, F p (n,1,z) = F p (n+1,0,moF z))
    (hf : ∀ n : ℕ, Continuous (fun x : P × (I × Circle) => F x.1 (n,x.2))) :
    Continuous (fun x : P × moX => F x.1 (moRep x.2)) ∧
      ∀ p d, F p (moRep (moQ d)) = F p d := by
  have he (p : P) (d : moD) : F p (moRep (moQ d)) = F p d := by
    rcases moQ_eq (moRep_eq (moQ d)) with h | ⟨n,z,w,h,k,l⟩ | ⟨n,z,h,k⟩ | ⟨n,z,h,k⟩
    · rw [h]
    · rw [h,k,hs,hs,l]
    · rw [h,k,hs]
    · rw [k,h,hs]
  refine ⟨moQprod_quot.continuous_iff.mpr ?_, he⟩
  have hc : Continuous (fun x : P × moD => F x.1 x.2) := by
    have h : Continuous (fun x : ℕ × (P × (I × Circle)) => F x.2.1 (x.1,x.2.2)) :=
      continuous_prod_of_discrete_left.mpr hf
    exact h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  convert hc using 1
  funext x
  exact he x.1 x.2


lemma moQ_quot : IsQuotientMap moQ := by
  apply IsClosedMap.isQuotientMap _ moQ_cont moQ_surj
  intro S hS
  have hs : IsClosed (Set.univ ×ˢ S : Set (Unit × moD)) := isClosed_univ.prod hS
  have hi := moQprod_closed (P := Unit) _ hs
  convert hi.preimage (continuous_const.prodMk continuous_id : Continuous (fun x : moX => ((),x))) using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨((),d),hd,rfl⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y.2,hy,congrArg Prod.snd he⟩

noncomputable def moI (r : ℝ) : I := ⟨max 0 (min 1 r), by
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)⟩

lemma moI_cont : Continuous moI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma moI_val {r : ℝ} (h : 0 ≤ r) (k : r ≤ 1) : (moI r : ℝ) = r := by
  simp [moI, h, k]

@[simp] lemma moI_zero : moI 0 = 0 := Subtype.ext (moI_val le_rfl zero_le_one)

@[simp] lemma moI_one : moI 1 = 1 := Subtype.ext (moI_val zero_le_one le_rfl)

@[simp] lemma moI_sub (t : I) : moI (t : ℝ) = t :=
  Subtype.ext (moI_val t.2.1 t.2.2)

@[simp] lemma moA_one : moA 1 = 0 := by simp [moA]

@[simp] lemma moF_one : moF 1 = 1 := by simp [moF]

noncomputable def moT (s t : I) : ℝ :=
  (t : ℝ) + (s : ℝ) * (1 + min (2 * (t : ℝ)) 1 - (t : ℝ))

@[simp] lemma moT_zero_left (t : I) : moT 0 t = t := by simp [moT]

@[simp] lemma moT_zero_right (s : I) : moT s 0 = s := by simp [moT]

@[simp] lemma moT_one_right (s : I) : moT s 1 = 1 + (s : ℝ) := by
  simp [moT]

@[simp] lemma moT_one_left (t : I) : moT 1 t = 1 + min (2 * (t : ℝ)) 1 := by
  simp [moT]

noncomputable def moShift (s : I) (d : moD) : moX :=
  if moT s d.2.1 ≤ 1 then moQ (d.1, moI (moT s d.2.1), d.2.2)
  else moQ (d.1+1, moI (moT s d.2.1 - 1), moF d.2.2)

lemma moShift_seam (s : I) (n : ℕ) (z : Circle) :
    moShift s (n,1,z) = moShift s (n+1,0,moF z) := by
  by_cases hs : (s : ℝ) = 0
  · have hh : s = 0 := Subtype.ext hs
    subst s
    simp [moShift, moQ_seam]
  · have hh : ¬ 1 + (s : ℝ) ≤ 1 := by linarith [s.2.1, lt_of_le_of_ne s.2.1 (Ne.symm hs)]
    simp [moShift, hh, s.2.2]

lemma moShift_cont (n : ℕ) :
    Continuous (fun x : I × (I × Circle) => moShift x.1 (n,x.2)) := by
  have hs : Continuous (fun x : I × (I × Circle) => (x.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun x : I × (I × Circle) => (x.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hz : Continuous (fun x : I × (I × Circle) => x.2.2) := continuous_snd.comp continuous_snd
  have hT : Continuous (fun x : I × (I × Circle) => moT x.1 x.2.1) :=
    ht.add (hs.mul ((continuous_const.add ((continuous_const.mul ht).min continuous_const)).sub ht))
  change Continuous (fun x : I × (I × Circle) =>
    if moT x.1 x.2.1 ≤ 1 then moQ (n, moI (moT x.1 x.2.1), x.2.2)
    else moQ (n + 1, moI (moT x.1 x.2.1 - 1), moF x.2.2))
  refine Continuous.if_le (moQ_cont.comp (continuous_const.prodMk ((moI_cont.comp hT).prodMk hz)))
    (moQ_cont.comp (continuous_const.prodMk ((moI_cont.comp (hT.sub continuous_const)).prodMk
      (moF_cont.comp hz)))) hT continuous_const ?_
  intro x hx
  change moT x.1 x.2.1 = 1 at hx
  change moQ (n, moI (moT x.1 x.2.1), x.2.2) =
    moQ (n+1, moI (moT x.1 x.2.1 - 1), moF x.2.2)
  simp [hx, moQ_seam]

noncomputable def moG (s : I) (z : Circle) : Circle := Circle.exp ((1 - (s : ℝ)) * moA z)

noncomputable def moB (s t : I) (z : Circle) : Circle :=
  Circle.exp ((2 - 2 * (t : ℝ)) * moA (moG s z) +
    (2 * (t : ℝ) - 1) * ((1 - (s : ℝ)) * moA (moF z)))

noncomputable def moFold (s : I) (d : moD) : moX :=
  if 2 * (d.2.1 : ℝ) ≤ 1 then
    moQ (d.1+1, moI (2 * (d.2.1 : ℝ)), moG s d.2.2)
  else moQ (d.1+2, 0, moB s d.2.1 d.2.2)

lemma moFold_seam (s : I) (n : ℕ) (z : Circle) :
    moFold s (n,1,z) = moFold s (n+1,0,moF z) := by
  have h : ¬ (2 : ℝ) * 1 ≤ 1 := by norm_num
  norm_num [moFold, moB, moG, show n+2 = n+1+1 by omega]

lemma moFold_cont (n : ℕ) :
    Continuous (fun x : I × (I × Circle) => moFold x.1 (n,x.2)) := by
  have hs : Continuous (fun x : I × (I × Circle) => (x.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun x : I × (I × Circle) => 2 * (x.2.1 : ℝ)) :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hz : Continuous (fun x : I × (I × Circle) => x.2.2) := continuous_snd.comp continuous_snd
  have hG : Continuous (fun x : I × (I × Circle) => moG x.1 x.2.2) :=
    Circle.exp.continuous.comp ((continuous_const.sub hs).mul (moA_cont.comp hz))
  have hB : Continuous (fun x : I × (I × Circle) => moB x.1 x.2.1 x.2.2) :=
    Circle.exp.continuous.comp
      (((continuous_const.sub ht).mul (moA_cont.comp hG)).add
        ((ht.sub continuous_const).mul ((continuous_const.sub hs).mul
          (moA_cont.comp (moF_cont.comp hz)))))
  change Continuous (fun x : I × (I × Circle) =>
    if 2 * (x.2.1 : ℝ) ≤ 1 then moQ (n+1, moI (2 * (x.2.1 : ℝ)), moG x.1 x.2.2)
    else moQ (n+2, 0, moB x.1 x.2.1 x.2.2))
  refine Continuous.if_le (moQ_cont.comp (continuous_const.prodMk ((moI_cont.comp ht).prodMk hG)))
    (moQ_cont.comp (continuous_const.prodMk (continuous_const.prodMk hB))) ht continuous_const ?_
  intro x hx
  change 2 * (x.2.1 : ℝ) = 1 at hx
  change moQ (n+1, moI (2 * (x.2.1 : ℝ)), moG x.1 x.2.2) =
    moQ (n+2, 0, moB x.1 x.2.1 x.2.2)
  norm_num [hx, moQ_seam, moB, moF, show n+1+1 = n+2 by omega]

lemma moShift_start (d : moD) : moShift 0 d = moQ d := by
  obtain ⟨n,t,z⟩ := d
  simp [moShift, t.2.2]

lemma moShift_finish (d : moD) : moShift 1 d = moFold 0 d := by
  obtain ⟨n,t,z⟩ := d
  have h0 : 0 ≤ (2 : ℝ) * t := by linarith [t.2.1]
  by_cases ht : (t : ℝ) = 0
  · have hh : t = 0 := Subtype.ext ht
    subst t
    simp [moShift, moFold, moG, moF, moQ_seam]
  have hp : ¬ 1 + min (2 * (t : ℝ)) 1 ≤ 1 := by
    have := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    linarith [lt_min (show 0 < 2 * (t : ℝ) by linarith) zero_lt_one]
  by_cases ht' : 2 * (t : ℝ) ≤ 1
  · have hh : ¬ 2 * (t : ℝ) ≤ 0 := by
      have := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      linarith
    simp [moShift, moFold, ht', hh, moG, moF]
  · have hm : min (2 * (t : ℝ)) 1 = 1 := min_eq_right (le_of_not_ge ht')
    have hb : moB 0 t z = moF (moF z) := by
      simp [moB, moG, moF, ← Circle.exp_add]
      congr 1
      ring
    simp [moShift, moFold, hp, ht', hm, hb, moQ_seam, show n+1+1 = n+2 by omega]

noncomputable def moH : moX → ℝ := fun x => x.val.1

lemma moH_cont : Continuous moH := continuous_fst.comp continuous_subtype_val

lemma moH_nonneg (x : moX) : 0 ≤ moH x := by
  obtain ⟨⟨n,t,z⟩,rfl⟩ := moQ_surj x
  exact add_nonneg (Nat.cast_nonneg _) t.2.1

lemma moQ_ray (n : ℕ) (t : I) :
    (moQ (n,t,1)).val = ((n : ℝ) + (t : ℝ), 1, 0) := by
  simp [moQ, moE]

lemma moRay_mem (r : ℝ) (hr : 0 ≤ r) : (r, (1 : ℂ), (0 : ℂ)) ∈ Set.range moE := by
  let n := ⌊r⌋₊
  let t : I := ⟨r - n, by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hr)
    · linarith [Nat.lt_floor_add_one r]⟩
  refine ⟨(n,t,1), ?_⟩
  change (moQ (n,t,1)).val = _
  rw [moQ_ray]
  congr 1
  change (n : ℝ) + (r - n) = r
  ring

noncomputable def moRay (s : I) (x : moX) : moX :=
  ⟨((1-(s : ℝ)) * moH x, 1, 0),
    moRay_mem _ (mul_nonneg (sub_nonneg.mpr s.2.2) (moH_nonneg x))⟩

lemma moRay_cont : Continuous (fun x : I × moX => moRay x.1 x.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (moH_cont.comp continuous_snd)).prodMk continuous_const).subtype_mk _

lemma moFold_finish (d : moD) :
    moRay 0 (moFold 1 d) = moFold 1 d := by
  obtain ⟨n,t,z⟩ := d
  have hg : moG 1 z = 1 := by simp [moG]
  have hb : moB 1 t z = 1 := by simp [moB, hg]
  simp only [moFold, hg, hb]
  split <;> (apply Subtype.ext; simp [moRay, moH, moQ_ray])

lemma moContractible : ContractibleSpace moX := by
  obtain ⟨hS,hSe⟩ := moDesc moShift moShift_seam moShift_cont
  obtain ⟨hF,hFe⟩ := moDesc moFold moFold_seam moFold_cont
  let a : C(moX,moX) := ⟨fun x => moFold 0 (moRep x),
    hF.comp (continuous_const.prodMk continuous_id)⟩
  let b : C(moX,moX) := ⟨fun x => moFold 1 (moRep x),
    hF.comp (continuous_const.prodMk continuous_id)⟩
  refine (contractible_iff_id_nullhomotopic moX).mpr ⟨moQ (0,0,1), ?_⟩
  have h₁ : (ContinuousMap.id moX).Homotopic a := by
    refine ⟨⟨⟨_,hS⟩, ?_, ?_⟩⟩
    · intro x
      exact (moShift_start _).trans (moRep_eq x)
    · intro x
      exact moShift_finish _
  have h₂ : a.Homotopic b := ⟨⟨⟨_,hF⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have h₃ : b.Homotopic (ContinuousMap.const moX (moQ (0,0,1))) := by
    refine ⟨⟨⟨fun p : I × moX => moRay p.1 (b p.2), ?_⟩, ?_, ?_⟩⟩
    · exact moRay_cont.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))
    · intro x
      exact moFold_finish _
    · intro x
      apply Subtype.ext
      simp [moRay, moQ_ray]
  exact h₁.trans (h₂.trans h₃)

lemma moF_surj : Function.Surjective moF := by
  intro z
  let y := (z : ℂ).arg / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have ha := Complex.neg_pi_lt_arg (z : ℂ)
  have hb := Complex.arg_le_pi (z : ℂ)
  have h₁ : -1 ≤ y := (le_div_iff₀ hpi).mpr (by linarith [Real.pi_pos])
  have h₂ : y ≤ 1 := (div_le_iff₀ hpi).mpr (by linarith [Real.pi_pos])
  have h₃ : 0 ≤ 1 - y*y := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1+y by linarith)]
  let w : ℂ := ⟨Real.sqrt (1-y*y), y⟩
  have hw : ‖w‖ = 1 := by
    have hs := Complex.sq_norm w
    change ‖w‖ ^ 2 = (Real.sqrt (1-y*y)) * (Real.sqrt (1-y*y)) + y*y at hs
    nlinarith [Real.sq_sqrt h₃, norm_nonneg w]
  let a : Circle := ⟨w, by simpa [Circle, Submonoid.unitSphere] using hw⟩
  refine ⟨a, ?_⟩
  change Circle.exp (2 * Real.pi * y) = z
  rw [← Circle.exp_arg z]
  congr 1
  dsimp [y]
  field_simp

noncomputable def moC (n : ℕ) : C(Circle, moX) :=
  ⟨fun z => moQ (n,0,z), moQ_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

noncomputable def moP (n : ℕ) (z a : Circle) (d : moD) : ℂ :=
  let t : ℝ := d.2.1
  let w := d.2.2
  if d.1 < n then ((moF^[n-d.1]) w : Circle)
  else if d.1 = n then
    ((1-t : ℝ) : ℂ) * (w : ℂ) - ((t * dist (moF w) z : ℝ) : ℂ) * (a : ℂ)
  else if d.1 = n+1 then
    -((((1-t) * dist w z + t : ℝ) : ℂ) * (a : ℂ))
  else -(a : ℂ)

lemma moP_seam (n : ℕ) (z a : Circle) (m : ℕ) (w : Circle) :
    moP n z a (m,1,w) = moP n z a (m+1,0,moF w) := by
  rcases lt_trichotomy m n with hm | rfl | hm
  · have hh : n-m = n-(m+1)+1 := by omega
    by_cases h : m+1 < n
    · simp [moP, hm, h, hh, Function.iterate_succ_apply]
    · have he : m+1=n := by omega
      have hh' : n-m=1 := by omega
      simp [moP, hm, h, he, hh']
  · simp [moP]
  · have h₁ : ¬ m < n := by omega
    have h₂ : ¬ m+1 < n := by omega
    have h₃ : m ≠ n := by omega
    have h₄ : m+1 ≠ n := by omega
    have h₅ : m+1 ≠ n+1 := by omega
    by_cases h : m = n+1
    · have h₆ : ¬ n+1+1 < n := by omega
      have h₇ : n+1+1 ≠ n := by omega
      simp [moP, h, h₆, h₇]
    · simp [moP,h,h₁,h₂,h₃,h₄,h₅]

lemma moP_cont (n : ℕ) (z a : Circle) (m : ℕ) :
    Continuous (fun x : Unit × (I × Circle) => moP n z a (m,x.2)) := by
  have ht : Continuous (fun x : Unit × (I × Circle) => (x.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hw : Continuous (fun x : Unit × (I × Circle) => x.2.2) := continuous_snd.comp continuous_snd
  have hD : Continuous (fun x : Unit × (I × Circle) => dist (moF x.2.2) z) :=
    (moF_cont.comp hw).dist continuous_const
  have hD' : Continuous (fun x : Unit × (I × Circle) => dist x.2.2 z) :=
    hw.dist continuous_const
  by_cases h₁ : m < n
  · simp only [moP, if_pos h₁]
    exact continuous_subtype_val.comp ((moF_cont.iterate _).comp hw)
  by_cases h₂ : m = n
  · simp only [moP, if_neg h₁, if_pos h₂]
    exact ((Complex.continuous_ofReal.comp ((continuous_const (y := (1 : ℝ))).sub ht)).mul
      (continuous_subtype_val.comp hw)).sub
        ((Complex.continuous_ofReal.comp (ht.mul hD)).mul (continuous_const (y := (a : ℂ))))
  by_cases h₃ : m = n+1
  · simp only [moP, if_neg h₁, if_neg h₂, if_pos h₃]
    exact ((Complex.continuous_ofReal.comp ((((continuous_const (y := (1 : ℝ))).sub ht).mul hD').add ht)).mul
      (continuous_const (y := (a : ℂ)))).neg
  · simp only [moP, if_neg h₁, if_neg h₂, if_neg h₃]
    exact continuous_const

lemma moP_zero (n : ℕ) (z a : Circle) (ha : moF a = z) (d : moD)
    (hz : moP n z a d = 0) : moQ d = moC (n+1) z := by
  obtain ⟨m,t,w⟩ := d
  have hw : (w : ℂ) ≠ 0 := by
    intro h
    simpa [h] using Circle.norm_coe w
  have han : (a : ℂ) ≠ 0 := by
    intro h
    simpa [h] using Circle.norm_coe a
  have ht := t.2.1
  have ht' := t.2.2
  simp only [moP] at hz
  split at hz
  · have hh := Circle.norm_coe ((moF^[n-m]) w)
    simp [hz] at hh
  split at hz
  · rename_i hm
    subst m
    have he := sub_eq_zero.mp hz
    have hn := congrArg norm he
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht'
    have htd : 0 ≤ (t : ℝ) * dist (moF w) z := mul_nonneg ht dist_nonneg
    rw [abs_of_nonneg ht0, abs_of_nonneg ht, abs_of_nonneg dist_nonneg] at hn
    by_cases h : t = 1
    · subst t
      simp at hn
      have hfw : moF w = z := hn
      change moQ (n,1,w) = moQ (n+1,0,z)
      rw [moQ_seam, hfw]
    · have hne : (1 - (t : ℝ)) ≠ 0 := fun hh => h (Subtype.ext (by change (t : ℝ) = 1; linarith))
      rw [← hn] at he
      have hnc : (((1 - (t : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
      have hwa := Circle.coe_injective (mul_left_cancel₀ hnc he)
      subst w
      rw [ha, dist_self, mul_zero] at hn
      exact False.elim (hne hn)
  split at hz
  · rename_i hm
    subst m
    have hh : (1 - (t : ℝ)) * dist w z + (t : ℝ) = 0 := by
      exact_mod_cast ((mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right han)
    have ht0 : (t : ℝ) = 0 := by
      linarith [mul_nonneg (sub_nonneg.mpr ht') (dist_nonneg : 0 ≤ dist w z)]
    have ht1 : t = 0 := Subtype.ext ht0
    subst t
    have hwz : w = z := dist_eq_zero.mp (by simpa using hh)
    subst w
    rfl
  · exact False.elim (han (neg_eq_zero.mp hz))

noncomputable def moNorm (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), by
    have h : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
    simpa [Circle, Submonoid.unitSphere] using h⟩

lemma moPuncture (n : ℕ) (z : Circle) :
    ∃ r : C({x : moX // x ≠ moC (n+1) z}, Circle),
      ∀ w (h : moC n w ≠ moC (n+1) z), r ⟨moC n w,h⟩ = w := by
  obtain ⟨a,ha⟩ := moF_surj z
  obtain ⟨hc,he⟩ := moDesc (fun (_ : Unit) => moP n z a)
    (fun _ => moP_seam n z a) (moP_cont n z a)
  let f : {x : moX // x ≠ moC (n+1) z} → ℂ := fun x => moP n z a (moRep x)
  have hf : Continuous f := hc.comp ((continuous_const (y := ())).prodMk continuous_subtype_val)
  have hn (x) : f x ≠ 0 := by
    intro h
    exact x.2 ((moRep_eq x).symm.trans (moP_zero n z a ha _ h))
  refine ⟨⟨fun x => moNorm (f x) (hn x), ?_⟩, ?_⟩
  · exact (hf.div (Complex.continuous_ofReal.comp hf.norm) (fun x => by
      change (↑‖f x‖ : ℂ) ≠ 0
      exact_mod_cast (norm_ne_zero_iff.mpr (hn x)))).subtype_mk _
  · intro w hw
    apply Circle.coe_injective
    have hh : f ⟨moC n w,hw⟩ = (w : ℂ) := by
      change moP n z a (moRep (moQ (n,0,w))) = _
      rw [he ()]
      simp [moP]
    change f ⟨moC n w,hw⟩ / (‖f ⟨moC n w,hw⟩‖ : ℂ) = _
    rw [hh, Circle.norm_coe]
    simp

lemma moCircleObstruction : ¬ ContractibleSpace Circle := by
  intro hc
  obtain ⟨z, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Circle).mp hc
  obtain ⟨r, hr⟩ := Circle.exp_surjective z
  let G := H.symm
  have h0 (a : Circle) : G.toContinuousMap (0, a) = Circle.exp ((ContinuousMap.const Circle r) a) := by
    change G (0, a) = Circle.exp r
    rw [G.apply_zero, hr]
    rfl
  let s := Circle.isCoveringMap_exp.liftHomotopy G.toContinuousMap (ContinuousMap.const Circle r) h0
  let f : ℝ → ℝ := fun x => s (1, Circle.exp x)
  have hf : Continuous f := s.continuous.comp (continuous_const.prodMk Circle.exp.continuous)
  have he (x : ℝ) : Circle.exp (f x) = Circle.exp x := by
    have hh := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G.toContinuousMap
      (ContinuousMap.const Circle r) h0) (1, Circle.exp x)
    exact hh.trans (G.apply_one (Circle.exp x))
  have ha (x : ℝ) : Circle.exp (x + f 0) = Circle.exp x := by
    rw [Circle.exp_add, he, Circle.exp_zero, mul_one]
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq hf (continuous_id.add continuous_const)
    (funext fun x => (he x).trans (ha x).symm) 0 (zero_add (f 0)).symm
  have hper : f (2 * Real.pi) = f 0 := by
    change s (1, Circle.exp (2 * Real.pi)) = s (1, Circle.exp 0)
    rw [Circle.exp_zero]
    simpa using congrArg (fun z : Circle => s (1, z)) (Circle.exp_int_mul_two_pi 1)
  have hh := congrFun h (2 * Real.pi)
  change f (2 * Real.pi) = 2 * Real.pi + f 0 at hh
  linarith [Real.pi_pos]

lemma moCircleRetraction {Y : Type u} [TopologicalSpace Y]
    (i : C(Circle, Y)) (r : C(Y, Circle)) (hr : ∀ z, r (i z) = z)
    (hy : ContractibleSpace Y) : False := by
  apply moCircleObstruction
  apply (contractible_iff_id_nullhomotopic Circle).mpr
  obtain ⟨y, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp hy
  refine ⟨r y, ⟨⟨⟨fun p => r (H (p.1, i p.2)), ?_⟩, ?_, ?_⟩⟩⟩
  · exact r.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (i.continuous.comp continuous_snd)))
  · intro z
    change r (H (0, i z)) = z
    rw [H.apply_zero]
    exact hr z
  · intro z
    change r (H (1, i z)) = r y
    rw [H.apply_one]
    rfl

lemma moCircleLPC : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective).locallyPathConnectedSpace

lemma moCircleRangePeano {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] (f : C(Circle, X)) :
    IsPeanoContinuum (Set.range f) := by
  letI := moCircleLPC
  let g : Circle → Set.range f := fun z => ⟨f z, ⟨z, rfl⟩⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  have hs : Function.Surjective g := by
    rintro ⟨x, ⟨z, rfl⟩⟩
    exact ⟨z, rfl⟩
  letI : LocallyPathConnectedSpace (Set.range f) :=
    (Topology.IsQuotientMap.of_surjective_continuous hs hg).locallyPathConnectedSpace
  exact ⟨isCompact_range f.continuous, isConnected_range f.continuous, inferInstance⟩

lemma moCompactObstruction (L : Set moX) (hL : IsCompact L)
    (hK : Set.range (moC 0) ⊆ L) (hc : ContractibleSpace L) : False := by
  classical
  have hall (n : ℕ) (z : Circle) : moC n z ∈ L := by
    induction n generalizing z with
    | zero => exact hK ⟨z, rfl⟩
    | succ n ih =>
      by_contra hn
      obtain ⟨r, hr⟩ := moPuncture n z
      let i : C(Circle, L) := ⟨fun w => ⟨moC n w, ih w⟩, (moC n).continuous.subtype_mk _⟩
      have hh (x : L) : (x : moX) ≠ moC (n + 1) z := by
        intro he
        exact hn (he ▸ x.property)
      let j : C(L, {x : moX // x ≠ moC (n + 1) z}) :=
        ⟨fun x => ⟨x, hh x⟩, continuous_subtype_val.subtype_mk _⟩
      exact moCircleRetraction i (r.comp j) (fun w => hr w (hh (i w))) hc
  obtain ⟨b, hb⟩ := hL.bddAbove_image moH_cont.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hh : moH (moC n 1) ≤ b := hb ⟨moC n 1, hall n 1, rfl⟩
  change (n : ℝ) + ((0 : I) : ℝ) ≤ b at hh
  simp at hh
  exact (not_lt_of_ge hh) hn

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362194.main) := by
  intro hm
  letI := moCircleLPC
  have hi : IsQuotientMap moI := by
    refine ⟨⟨?_⟩, fun t => ⟨(t : ℝ), moI_sub t⟩⟩
    ext S
    constructor
    · intro h
      first
      | exact h.preimage moI_cont
      | convert h.preimage (continuous_subtype_val : Continuous (fun t : I => (t : ℝ))) using 1
        ext t
        simp
    · intro h
      first
      | exact h.preimage moI_cont
      | convert h.preimage (continuous_subtype_val : Continuous (fun t : I => (t : ℝ))) using 1
        ext t
        simp
  letI : LocallyPathConnectedSpace I := hi.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace ℕ := by infer_instance
  letI : LocallyPathConnectedSpace moX := moQ_quot.locallyPathConnectedSpace
  letI := moContractible
  let e : ULift moX ≃ₜ moX := Homeomorph.ulift
  letI : ContractibleSpace (ULift moX) := e.contractibleSpace
  letI : LocallyPathConnectedSpace (ULift moX) :=
    (e.symm.isOpenMap.isQuotientMap e.symm.continuous e.symm.surjective).locallyPathConnectedSpace
  let f : C(Circle, ULift moX) := ⟨e.symm ∘ moC 0, e.symm.continuous.comp (moC 0).continuous⟩
  obtain ⟨L,hL,hK,hc⟩ := (hm (ULift moX)).2 inferInstance (Set.range f) (moCircleRangePeano f)
  let g : L ≃ₜ (e '' L) := e.image L
  letI : ContractibleSpace L := hc
  apply moCompactObstruction (e '' L) (hL.image e.continuous) _ g.symm.contractibleSpace
  rintro x ⟨z,rfl⟩
  exact ⟨f z, hK ⟨z,rfl⟩, e.apply_symm_apply _⟩
