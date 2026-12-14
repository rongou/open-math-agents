import OMAStatements.S_mo_75585

-- Credit: statement by @max-otc; first proof by @bufoproover (landed by @deetilya); this shorter version by @alan-phobos-claude.
open Finset
open Finset renaming mem_filter → mf, mem_erase → me, mem_sdiff → ms, mem_inter → mi,
  mem_insert → mn, mem_biUnion → mb, mem_powerset → mpw, mem_powersetCard → mc,
  mem_union → mu, mem_image → mg, card_le_card → cle, eq_of_subset_of_card_le → eqc,
  disjoint_left → dl, disjoint_right → dr, not_disjoint_iff → nd, erase_ssubset → ess,
  sum_le_sum → sls, sum_congr → scg

namespace G75585
abbrev S := Finset ℕ
abbrev Fam := Finset S
abbrev Fn := S → S
def cl (F : Fam) := (F.powerset.filter (fun G => G.Nonempty)).image (fun G => G.biUnion id)
def w (k t : ℕ) : ℚ := 1 / ((k+t).choose k : ℚ)

lemma pw (k t : ℕ) : 0 < w k t := by
  have := Nat.choose_pos (show k ≤ k+t by omega)
  unfold w
  positivity

lemma recw (k t : ℕ) : (t+1 : ℚ)*w k t = (k+t+1 : ℚ)*w k (t+1) := by
  have h := Nat.add_one_mul_choose_eq (t+k) t
  rw [Nat.choose_symm_add, show t+k+1 = t+1+k by omega, Nat.choose_symm_add] at h
  unfold w
  have h₁ := (Nat.choose_pos (show k ≤ k+t by omega)).ne'
  have h₂ := (Nat.choose_pos (show k ≤ k+(t+1) by omega)).ne'
  field_simp
  exact_mod_cast (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using h.symm :
    (t+1)*((k+(t+1)).choose k) = ((k+t).choose k)*(k+t+1))

lemma diff (k t : ℕ) : w k (t+1)-w k t = -(k : ℚ)*w k (t+1)/(t+1) := by
  have := recw k t
  field_simp
  linarith

lemma dw {k : ℕ} (hk : 0 < k) (t : ℕ) : w k (t+1)-w k t < 0 := by
  rw [diff]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast hk)) (pw ..)) (by positivity)

abbrev Conv (f : ℕ → ℚ) := Monotone (fun t => f (t+1)-f t)
lemma convw (k : ℕ) : Conv (w k) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases hk : k = 0
  · simp [hk,w]
  have h := dw (Nat.pos_of_ne_zero hk) (t+1)
  simp only [diff,Nat.cast_add,Nat.cast_one,mul_div_assoc]
  exact mul_le_mul_of_nonpos_left (div_le_div₀ (pw ..).le (by linarith) (by positivity)
    (by linarith : (t:ℚ)+1 ≤ t+1+1)) (neg_nonpos.mpr (Nat.cast_nonneg k))

lemma tan {f : ℕ → ℚ} (h : Conv f) (d t : ℕ) : f d + ((t:ℚ)-d)*(f (d+1)-f d) ≤ f t := by
  by_cases ht : d ≤ t
  · induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih => have hh := h ht; dsimp at hh; push_cast; linarith
  · have lower (s j : ℕ) (hj : s+j=d) : f d + ((s:ℚ)-d)*(f (d+1)-f d) ≤ f s := by
      induction j generalizing s with
      | zero => simp_all
      | succ j ih =>
        have hh := h (show s ≤ d by omega)
        have hi := ih (s+1) (by omega)
        dsimp at hh; push_cast at hi; linarith
    exact lower t (d-t) (by omega)

lemma st (I : Fam) (T : S → ℕ) {f : ℕ → ℚ} (h : Conv f) (d : ℕ) :
    (I.card : ℚ)*f d + ((∑ i ∈ I, (T i : ℚ))-I.card*d)*(f (d+1)-f d) ≤ ∑ i ∈ I, f (T i) := by
  simpa only [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] using
    sls (s := I) (fun i _ => tan h d (T i))

def v (k M t : ℕ) : ℚ := ∑ j ∈ range (M+1), (t.choose j : ℚ)*w k j

lemma convv (k M : ℕ) : Conv (v k M) := by
  have dv (t : ℕ) : v k M (t+1)-v k M t =
      ∑ j ∈ range (M+1), (if j = 0 then 0 else (t.choose (j-1) : ℚ)*w k j) := by
    rw [v,v,← sum_sub_distrib]
    apply scg rfl; intro j _
    cases j <;> simp [Nat.choose_succ_succ,add_mul]
  intro a b hab
  simp only [dv]
  apply sls; intro j _; split <;> first | rfl | exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose j.pred hab) (pw ..).le

lemma iv (k d : ℕ) : 0 < v k (d+1) (d+1)-v k (d+1) d := by
  apply sub_pos.mpr
  apply sum_lt_sum
  · intro j _; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_succ d j) (pw ..).le
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    apply mul_lt_mul_of_pos_right _ (pw ..); simp

abbrev tar (k n : ℕ) := (Icc k n).sum n.choose
lemma ident (k d : ℕ) : ((k+d).choose k : ℚ)*v k (d+1) d = tar k (k+d) := by
  unfold v tar
  rw [sum_range_succ]; simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,mul_sum,Nat.cast_sum]
  apply sum_bij' (fun i _ => k+i) (fun j _ => j-k)
  · intro i hi; simp only [mem_range] at hi; simp; omega
  · intro j hj; simp only [mem_Icc] at hj; simp; omega
  · intro i _; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro i hi
    have hh := Nat.choose_mul (n := k+d) (k := k+i) (s := k) (by omega : k ≤ k+i)
    simp only [Nat.add_sub_cancel_left] at hh
    have := Nat.choose_pos (show k ≤ k+i by omega)
    dsimp [w]; field_simp
    exact_mod_cast (by simpa [Nat.mul_comm] using hh.symm :
      (k+d).choose k * d.choose i = (k+i).choose k * (k+d).choose (k+i))

variable {F : Fam} {B : Fn} {k : ℕ} {V A C : S}
structure G (F : Fam) (B : Fn) (k : ℕ) (V : S) : Prop where
  a : ∀ {A}, A ∈ F → A ⊆ V
  b : ∀ {A}, A ∈ F → B A ⊆ V
  s : ∀ {A}, A ∈ F → A.card = k
  dis : ∀ {A}, A ∈ F → Disjoint A (B A)
  hit : ∀ {A}, A ∈ F → ∀ {C}, C ∈ F → A ≠ C → ∃ z ∈ A, z ∈ B C

def tot (F : Fam) (B : Fn) (k : ℕ) := ∑ A ∈ F, w k (B A).card
def cut (F : Fam) (x : ℕ) := F.filter (fun A => x ∉ A)
def del (B : Fn) (x : ℕ) (A : S) := (B A).erase x

section
variable (g : G F B k V)
include g

lemma gc (x : ℕ) : G (cut F x) (del B x) k (V.erase x) := by
  constructor
  · intro A h y hy
    obtain ⟨ha,hx⟩ := mf.mp h
    exact me.mpr ⟨fun e => hx (e ▸ hy), g.a ha hy⟩
  · intro A h y hy
    exact me.mpr ⟨(me.mp hy).1,g.b (mf.mp h).1 (me.mp hy).2⟩
  · intro A h; exact g.s (mf.mp h).1
  · intro A h; exact (g.dis (mf.mp h).1).mono_right (erase_subset ..)
  · intro A ha C hc hn
    obtain ⟨y,hy,h⟩ := g.hit (mf.mp ha).1 (mf.mp hc).1 hn
    exact ⟨y,hy,me.mpr ⟨fun e => (mf.mp ha).2 (e ▸ hy),h⟩⟩

lemma cuts (hb : ∀ A ∈ F, (B A).Nonempty) :
    ∑ x ∈ V, tot (cut F x) (del B x) k = V.card * tot F B k := by
  classical
  simp only [tot,cut,sum_filter,del]
  rw [sum_comm,mul_sum]
  apply scg rfl; intro A ha
  have hd := g.dis ha
  have hu := union_subset (g.a ha) (g.b ha)
  let f := fun x => if x ∉ A then w k ((B A).erase x).card else 0
  change ∑ x ∈ V, f x = _
  conv_lhs => arg 1; rw [← union_sdiff_of_subset hu]
  rw [sum_union disjoint_sdiff,sum_union hd]
  have hz : ∑ x ∈ A, f x = 0 := sum_eq_zero fun x hx => by simp [f,hx]
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (hb A ha).card_pos.ne'
  have hc (T : S) (q : ℚ) (h : ∀ x ∈ T, f x = q) : ∑ x ∈ T, f x = T.card*q := by
    rw [scg rfl (g := fun _ => q) h]; simp
  rw [hz,zero_add,hc (B A) (w k t) (fun x hx => by simp [f,dr.mp hd hx,card_erase_of_mem hx,ht]),
    hc (V \ (A ∪ B A)) (w k (t+1)) (fun x hx => by
      have hh := (ms.mp hx).2
      simp only [mu,not_or] at hh
      simp [f,hh.1,erase_eq_of_notMem hh.2,ht]),ht,Nat.cast_succ,recw]
  have hn := card_sdiff_add_card_eq_card hu
  rw [card_union_of_disjoint hd,g.s ha,ht] at hn
  have hn' : (((V \ (A ∪ B A)).card : ℚ)+(k+(t+1)) = V.card) := by exact_mod_cast hn
  linear_combination w k (t+1) * hn'

lemma boll : tot F B k ≤ 1 := by
  classical
  induction V using Finset.strongInduction generalizing F B with
  | H V ih =>
    by_cases hb : ∀ A ∈ F, (B A).Nonempty
    · by_cases hv : V.Nonempty
      · have hs := sls (s := V) (g := fun _ => (1:ℚ)) fun x hx => ih (V.erase x) (ess hx) (gc g x)
        rw [cuts g hb] at hs
        exact le_of_mul_le_mul_left (by simpa using hs : (V.card : ℚ)*tot F B k ≤ V.card*1) (by exact_mod_cast hv.card_pos)
      · have hf : F = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha => hv ((hb A ha).mono (g.b ha))
        simp [hf,tot]
    · push Not at hb
      obtain ⟨A,ha,h⟩ := hb
      have he : B A = ∅ := by simpa using h
      have hf : F = {A} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun C hc => by
        by_contra hn
        obtain ⟨z,_,hz⟩ := g.hit hc ha hn
        simpa [he] using hz⟩
      simp [hf,tot,he,w]

lemma sat (hb : ∀ A ∈ F, (B A).Nonempty) (he : tot F B k = 1) (x : ℕ) (hx : x ∈ V) :
    tot (cut F x) (del B x) k = 1 := by
  have hh := cuts g hb
  rw [he,mul_one] at hh
  by_contra hn
  have hs := sum_lt_sum (s := V) (g := fun _ => (1:ℚ)) (fun y _ => boll (gc g y))
    ⟨x,hx,lt_of_le_of_ne (boll (gc g x)) hn⟩
  simp [hh] at hs

lemma swp (he : tot F B k = 1) (ha : A ∈ F) {x b : ℕ} (hx : x ∈ A) (hb : b ∈ B A) :
    insert b (A.erase x) ∈ F := by
  classical
  induction V using Finset.strongInduction generalizing F B with
  | H V ih =>
    have hba := dr.mp (g.dis ha) hb
    have hn : ∀ C ∈ F, (B C).Nonempty := by
      intro C hc; by_cases h : C = A
      · exact h ▸ ⟨b,hb⟩
      · obtain ⟨z,_,hz⟩ := g.hit ha hc (Ne.symm h); exact ⟨z,hz⟩
    by_cases hs : V ⊆ insert b A
    · have h := sat g hn he x (g.a ha hx)
      have hh : (cut F x).Nonempty := by
        by_contra! h0
        simp [h0,tot] at h
      obtain ⟨C,hC⟩ := hh
      obtain ⟨hc,hxc⟩ := mf.mp hC
      have hsub : C ⊆ insert b (A.erase x) := by
        intro z hz
        rcases mn.mp (hs (g.a hc hz)) with h | h
        · exact mn.mpr (.inl h)
        · exact mn.mpr (.inr (me.mpr ⟨fun e => hxc (e ▸ hz),h⟩))
      have hcard : (insert b (A.erase x)).card = k := by
        rw [card_insert_of_notMem (fun h => hba (mem_of_mem_erase h)),card_erase_of_mem hx,← g.s ha]
        have := card_pos.mpr ⟨x,hx⟩; omega
      exact eqc hsub (by rw [hcard,g.s hc]) ▸ hc
    · obtain ⟨z,hz,hz'⟩ := not_subset.mp hs
      simp only [mn,not_or] at hz'
      have h := ih (V.erase z) (ess hz) (gc g z) (sat g hn he z hz)
        (show A ∈ cut F z from mf.mpr ⟨ha,hz'.2⟩)
        (show b ∈ del B z A from me.mpr ⟨Ne.symm hz'.1,hb⟩)
      exact (mf.mp h).1

lemma clique (he : tot F B k = 1) (ha : A ∈ F) : (A ∪ B A).powersetCard k ⊆ F := by
  classical
  intro C hC
  obtain ⟨hc,hkc⟩ := mc.mp hC
  generalize ht : (A \ C).card = t
  induction t using Nat.strong_induction_on generalizing A with
  | h t ih =>
    by_cases hs : A ⊆ C
    · have e := eqc hs (by rw [hkc,g.s ha]); simpa [←e] using ha
    obtain ⟨x,hx,hxc⟩ := not_subset.mp hs
    have hns : ¬ C ⊆ A := fun h => hs (eqc h (by rw [hkc,g.s ha])).ge
    obtain ⟨b,hb,hba⟩ := not_subset.mp hns
    let D := insert b (A.erase x)
    have hd : D ∈ F := swp g he ha hx ((mu.mp (hc hb)).resolve_left hba)
    have hsub : C ⊆ D ∪ B D := by
      intro y hy
      by_cases hyD : y ∈ D
      · exact mem_union_left _ hyD
      have hyx : y ≠ x := fun e => hxc (e ▸ hy)
      have hya : y ∉ A := fun h => hyD (mem_insert_of_mem (me.mpr ⟨hyx,h⟩))
      let E := insert y (A.erase x)
      have hyE : y ∈ E := mem_insert_self ..
      have hE := swp g he ha hx ((mu.mp (hc hy)).resolve_left hya)
      obtain ⟨z,hz,hz'⟩ := g.hit hE hd (fun e => hyD (e ▸ hyE))
      rcases mn.mp hz with e | h
      · exact mem_union_right _ (e ▸ hz')
      · exact ((dl.mp (g.dis hd)) (mem_insert_of_mem h) hz').elim
    have ed : D \ C = (A \ C).erase x := by
      ext y
      simp only [D,ms,mn,me]
      grind
    have hlt : (D \ C).card < t := by
      rw [←ht,ed]
      exact card_lt_card (ess (ms.mpr ⟨hx,hxc⟩))
    exact ih _ hlt hd (mc.mpr ⟨hsub,hkc⟩) hsub rfl
end

def P (F : Fam) (T : S) := ∀ x ∈ T, ∃ C ∈ F, x ∈ C ∧ C ∩ T ⊆ {x}

lemma mk (hs : ∀ A ∈ F, A.card = k) : ∃ B, G F B k (F.biUnion id) ∧ ∀ A ∈ F, P F (B A) := by
  classical
  let V := F.biUnion id
  have hv : ∀ A ∈ F, A ⊆ V := fun A ha x hx => mb.mpr ⟨A,ha,hx⟩
  have aux (A : S) (ha : A ∈ F) : ∃ T ⊆ V \ A, (∀ C ∈ F, C ≠ A → ¬ Disjoint C T) ∧ P F T := by
    let H := (V \ A).powerset.filter fun T => ∀ C ∈ F, C ≠ A → ¬Disjoint C T
    have hh : V \ A ∈ H := by
      apply mf.mpr; refine ⟨mpw.mpr Subset.rfl,?_⟩
      intro C hc hn hd
      apply hn; apply eqc _ (by rw [hs A ha,hs C hc])
      intro x hx; by_contra hxa
      exact dl.mp hd hx (ms.mpr ⟨hv _ hc hx,hxa⟩)
    obtain ⟨T,hT,hm⟩ := H.exists_min_image card ⟨_,hh⟩
    obtain ⟨ht,hc⟩ := mf.mp hT
    refine ⟨T,mpw.mp ht,hc,?_⟩
    intro x hx
    have hn : T.erase x ∉ H := fun h => (not_le_of_gt (card_lt_card (ess hx))) (hm _ h)
    have hh : ¬ ∀ C ∈ F, C ≠ A → ¬Disjoint C (T.erase x) :=
      fun h => hn (mf.mpr ⟨mpw.mpr ((erase_subset ..).trans (mpw.mp ht)),h⟩)
    push Not at hh
    obtain ⟨C,hC,hne,hd⟩ := hh
    obtain ⟨y,hy,hy'⟩ := nd.mp (hc C hC hne)
    have hu : C ∩ T ⊆ {x} := by
      intro z hz; apply mem_singleton.mpr; by_contra hn
      exact dl.mp hd (mi.mp hz).1 (me.mpr ⟨hn,(mi.mp hz).2⟩)
    exact ⟨C,hC,(mem_singleton.mp (hu (mi.mpr ⟨hy,hy'⟩))) ▸ hy,hu⟩
  choose! B ht hc hp using aux
  exact ⟨B,⟨fun {_} h => hv _ h,fun {_} h => (ht _ h).trans sdiff_subset,fun {_} h => hs _ h,
    fun {_} h => dl.mpr (fun x hx hx' => (ms.mp (ht _ h hx')).2 hx),
    fun {_} ha {_} hC hn => nd.mp (hc _ hC _ ha hn)⟩,hp⟩

lemma vle (k M : ℕ) (T : S) : v k M T.card ≤ ∑ J ∈ T.powerset, w k J.card := by
  classical
  have h (j : ℕ) : (T.card.choose j : ℚ)*w k j = ∑ J ∈ T.powerset with J.card = j, w k J.card := by
    rw [scg rfl (g := fun _ => w k j) (fun J hJ => by rw [(mf.mp hJ).2])]
    simp [← powersetCard_eq_filter]
  simp only [v,h]
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => (pw ..).le)

section
variable (g : G F B k V) (hp : ∀ A ∈ F, P F (B A))
include g hp

lemma traces (ha : A ∈ F) {J : S} (hj : J ⊆ B A) : ∃ U ∈ cl F, A ⊆ U ∧ U ∩ B A = J := by
  classical
  let H := F.filter fun C => C ∩ B A ⊆ J
  have ha' : A ∈ H := mf.mpr ⟨ha,by simp [disjoint_iff_inter_eq_empty.mp (g.dis ha)]⟩
  refine ⟨H.biUnion id,mg.mpr ⟨H,mf.mpr ⟨mpw.mpr (filter_subset ..),⟨A,ha'⟩⟩,rfl⟩,fun x hx => mb.mpr ⟨A,ha',hx⟩,?_⟩
  ext x; constructor
  · intro hx; obtain ⟨hx,hb⟩ := mi.mp hx
    obtain ⟨C,hc,hx⟩ := mb.mp hx
    exact (mf.mp hc).2 (mi.mpr ⟨hx,hb⟩)
  · intro hx; obtain ⟨C,hc,hxC,hsub⟩ := hp A ha x (hj hx)
    exact mi.mpr ⟨mb.mpr ⟨C,mf.mpr ⟨hc,hsub.trans (singleton_subset_iff.mpr hx)⟩,hxC⟩,hj hx⟩

lemma bound (M : ℕ) : (∑ A ∈ F, v k M (B A).card) ≤ (cl F).card := by
  classical
  let wt := fun (U A : S) => if A ⊆ U then w k (U ∩ B A).card else 0
  have hU (U : S) : (∑ A ∈ F, wt U A) ≤ 1 := by
    let H := F.filter fun A => A ⊆ U
    have gg : G H (fun A => U ∩ B A) k U := by
      refine ⟨fun {_} h => (mf.mp h).2,fun {_} _ => inter_subset_left,fun {_} h => g.s (mf.mp h).1,
        fun {_} h => (g.dis (mf.mp h).1).mono_right inter_subset_right,?_⟩
      intro A ha C hc hn
      obtain ⟨z,hz,hz'⟩ := g.hit (mf.mp ha).1 (mf.mp hc).1 hn
      exact ⟨z,hz,mi.mpr ⟨(mf.mp ha).2 hz,hz'⟩⟩
    simpa [wt,tot,H,sum_filter] using boll gg
  have hA (A : S) (ha : A ∈ F) : v k M (B A).card ≤ ∑ U ∈ cl F, wt U A := by
    apply (vle k M (B A)).trans
    have hh := fun J (hj : J ∈ (B A).powerset) => traces g hp ha (mpw.mp hj)
    choose! f hf hs ht using hh
    calc
      _ = ∑ J ∈ (B A).powerset, wt (f J) A := scg rfl fun J hj => by simp [wt,hs J hj,ht J hj]
      _ = ∑ U ∈ (B A).powerset.image f, wt U A := by
        symm; apply sum_image; intro i hi j hj e; rw [←ht i hi,e,ht j hj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
        (fun U _ _ => by dsimp [wt]; split <;> first | exact (pw ..).le | rfl)
  calc
    _ ≤ _ := sls hA
    _ = _ := sum_comm
    _ ≤ ∑ U ∈ cl F, (1:ℚ) := sls fun U _ => hU U
    _ = _ := by simp
end

lemma upper (T : S) (k : ℕ) : (cl (T.powersetCard k)).card ≤ tar k T.card := by
  have ht {t : S} (h : t ∈ cl (T.powersetCard k)) : t ⊆ T ∧ k ≤ t.card := by
    obtain ⟨H,hH,rfl⟩ := mg.mp h
    obtain ⟨hs,hn⟩ := mf.mp hH
    have hsub := mpw.mp hs
    obtain ⟨s,hs⟩ := hn
    have hin : s ⊆ H.biUnion id := fun x hx => mb.mpr ⟨s,hs,hx⟩
    exact ⟨fun x hx => by
      obtain ⟨u,hu,hx⟩ := mb.mp hx
      exact (mc.mp (hsub hu)).1 hx,
      (mc.mp (hsub hs)).2 ▸ cle hin⟩
  rw [card_eq_sum_card_fiberwise (f := card) (t := Icc k T.card) (fun t h => mem_Icc.mpr ⟨(ht h).2,cle (ht h).1⟩)]
  apply sls; intro j _
  rw [← card_powersetCard (s := T) (n := j)]
  exact cle fun t h => mc.mpr ⟨(ht (mf.mp h).1).1,(mf.mp h).2⟩
end G75585

open G75585
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_75585.main := by
  classical
  intro n k hk hkn F hF hs
  rw [show OMA.S_mo_75585.gen F = cl F by simp [OMA.S_mo_75585.gen,cl,sup_eq_biUnion]]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨B,g,hp⟩ := mk hs
  let D : ℚ := (∑ A ∈ F, ((B A).card : ℚ))-F.card*d
  have hw := st F (fun A => (B A).card) (convw k) d
  change F.card*w k d + D * _ ≤ tot F B k at hw
  have hn := Nat.choose_ne_zero (by omega : k ≤ k+d)
  have hu : (F.card : ℚ)*w k d = 1 := by simp [hF,w,hn]
  rw [hu] at hw
  have hbo := boll g
  have hD : 0 ≤ D := by by_contra! h; linarith [mul_pos_of_neg_of_neg h (dw hk d)]
  have hv := st F (fun A => (B A).card) (convv k (d+1)) d
  change (F.card : ℚ)*v k (d+1) d + D * _ ≤ _ at hv
  rw [hF,ident] at hv
  have hh := hv.trans (bound g hp (d+1))
  have hi := iv k d
  have low : tar k (k+d) ≤ (cl F).card := by
    exact_mod_cast (by linarith [mul_nonneg hD hi.le] : (tar k (k+d) : ℚ) ≤ (cl F).card)
  refine ⟨low,?_,?_⟩
  · intro he
    change (cl F).card = tar k (k+d) at he
    rw [he] at hh
    have hd : D = 0 := le_antisymm (by by_contra! h; linarith [mul_pos h hi]) hD
    have hsat : tot F B k = 1 := by rw [hd,zero_mul,add_zero] at hw; exact le_antisymm hbo hw
    obtain ⟨A,ha,hm⟩ := F.exists_max_image (fun A => (B A).card) (card_pos.mp (hF ▸ Nat.choose_pos (by omega)))
    have hmax : d ≤ (B A).card := by
      by_contra! hl
      have hlt := sum_lt_sum (s := F) (f := fun C => ((B C).card : ℚ)) (g := fun _ => (d:ℚ))
        (fun C hc => by exact_mod_cast (hm _ hc).trans hl.le) ⟨A,ha,by exact_mod_cast hl⟩
      simp only [sum_const,nsmul_eq_mul] at hlt
      dsimp [D] at hd; linarith
    have hc : k+d ≤ (A ∪ B A).card := by rw [card_union_of_disjoint (g.dis ha),hs A ha]; omega
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hc
    have hin : T.powersetCard k ⊆ F := fun C h => clique g hsat ha (powersetCard_mono ht h)
    exact ⟨T,hc,(eqc hin (by rw [card_powersetCard,hc,hF])).symm⟩
  · rintro ⟨T,hc,rfl⟩
    exact le_antisymm (by simpa [hc] using upper T k) low
