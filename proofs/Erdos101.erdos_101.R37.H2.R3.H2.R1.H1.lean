import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H2_R1

/-! Count marked triangles using the tripartite triangle removal lemma. -/
open Finset SimpleGraph TripartiteFromTriangles
open TripartiteFromTriangles.Graph

private lemma many {n : ℕ} (s : Finset (Fin n × Fin n × Fin n))
    [ExplicitDisjoint s] {ε : ℝ} (he : 0 < ε) (hd : ε * (n : ℝ)^2 < s.card)
    (hn : 2 / triangleRemovalBound (ε / 9) ≤ (n : ℝ)) :
    ∃ U : Finset (Fin n × Fin n × Fin n),
      triangleRemovalBound (ε / 9) / 2 * (n : ℝ)^3 ≤ U.card ∧
      ∀ t ∈ U, t ∉ s ∧ (∃ z, (t.1,t.2.1,z) ∈ s) ∧
        (∃ x, (x,t.2.1,t.2.2) ∈ s) ∧ (∃ y, (t.1,y,t.2.2) ∈ s) := by
  classical
  let K := univ.filter fun t : Fin n × Fin n × Fin n =>
    (∃ z, (t.1,t.2.1,z) ∈ s) ∧ (∃ x, (x,t.2.1,t.2.2) ∈ s) ∧ (∃ y, (t.1,y,t.2.2) ∈ s)
  have hfar : (graph s).FarFromTriangleFree (ε / 9) := by
    apply farFromTriangleFree
    push_cast
    simp only [Fintype.card_fin]
    convert hd.le using 1 <;> ring
  have hsub : (graph s).cliqueFinset 3 ⊆ K.map toTriangle := by
    intro q hq
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hq)
    obtain ⟨a,b,c,h,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    exact mem_map.mpr ⟨(a,b,c), mem_filter.mpr ⟨mem_univ _,
      in₀₁_iff.mp hab,in₁₂_iff.mp hbc,in₀₂_iff.mp hac⟩, h⟩
  have hk := hfar.le_card_cliqueFinset
  have hk' := card_le_card hsub
  rw [card_map] at hk'
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hk
  have hs : s.card ≤ n^2 := by
    let f (t : Fin n × Fin n × Fin n) := (t.1,t.2.1)
    have hi : Set.InjOn f (s : Set _) := by
      rintro ⟨a,b,c⟩ ht ⟨d,e,g⟩ hu h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [ExplicitDisjoint.inj₂ ht hu]
    simpa [sq] using (card_le_card_of_injOn f (fun _ _ => mem_univ _) hi :
      s.card ≤ (univ : Finset (Fin n × Fin n)).card)
  refine ⟨K \ s, ?_, fun t ht => ⟨(mem_sdiff.mp ht).2, (mem_filter.mp (mem_sdiff.mp ht).1).2⟩⟩
  have hcount : K.card ≤ (K \ s).card + s.card := by
    calc
      _ ≤ ((K \ s) ∪ s).card := card_le_card (by intro x hx; by_cases h : x ∈ s <;> simp [hx,h])
      _ ≤ _ := card_union_le _ _
  have hp : 0 < triangleRemovalBound (ε / 9) := triangleRemovalBound_pos (by positivity)
  have hn' := (div_le_iff₀ hp).mp hn
  have hbig := mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ))
  have hs' : (s.card : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hs
  have hc : (K.card : ℝ) ≤ ((K \ s).card : ℝ) + s.card := by exact_mod_cast hcount
  have hkc : (((graph s).cliqueFinset 3).card : ℝ) ≤ K.card := by exact_mod_cast hk'
  nlinarith [mul_nonneg hp.le (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3)]

private lemma meet {p q a b : ℝ × ℝ} (h : p.1 < q.1)
    (pa : p.1*a.1+p.2=a.2) (qa : q.1*a.1+q.2=a.2)
    (pb : p.1*b.1+p.2=b.2) (qb : q.1*b.1+q.2=b.2) : a = b := by
  have hz : (q.1-p.1)*(a.1-b.1)=0 := by nlinarith only [pa,qa,pb,qb]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.ne'))
  exact Prod.ext hx (by rw [← pa, ← pb, hx])

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1.H1 := by
  classical
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_ge (2 / triangleRemovalBound (ε / 9))
  refine ⟨triangleRemovalBound (ε / 9) / 2, by positivity, M, ?_⟩
  intro n hn F sizes slopes V hits hd
  choose L hL hI using fun (v : V) (i : Fin 4) => hits v v.property i
  let E (i : Fin 4) : (F i) ↪ Fin n :=
    (Fintype.equivFin (F i)).toEmbedding.trans (Fin.castLEEmb (by simpa using sizes i))
  let f (i : Fin 4) (v : V) := E i ⟨L v i,hL v i⟩
  have eqL {i : Fin 4} {a b : V} (h : f i a = f i b) : L a i = L b i :=
    congrArg Subtype.val ((E i).injective h)
  have unique {i j : Fin 4} (hij : i < j) {a b : V}
      (hi : f i a = f i b) (hj : f j a = f j b) : a = b := by
    apply Subtype.ext
    exact meet (slopes i j hij _ (hL a i) _ (hL a j)) (hI a i) (hI a j)
      (eqL hi ▸ hI b i) (eqL hj ▸ hI b j)
  let g (a : V) := (f 0 a,f 1 a,f 2 a)
  let s := univ.image g
  have mem {t} : t ∈ s ↔ ∃ a, g a = t := by simp [s]
  have coords {a : V} {x y z : Fin n} (h : g a = (x,y,z)) :
      f 0 a = x ∧ f 1 a = y ∧ f 2 a = z := by simpa [g] using h
  have : ExplicitDisjoint s := by
    constructor <;> intro _ _ _ _ ha hb <;>
      obtain ⟨u,hu⟩ := mem.mp ha <;> obtain ⟨v,hv⟩ := mem.mp hb <;>
      obtain ⟨h₀,h₁,h₂⟩ := coords hu <;> obtain ⟨k₀,k₁,k₂⟩ := coords hv
    · cases unique (by decide : (1 : Fin 4) < 2) (h₁.trans k₁.symm) (h₂.trans k₂.symm)
      exact h₀.symm.trans k₀
    · cases unique (by decide : (0 : Fin 4) < 2) (h₀.trans k₀.symm) (h₂.trans k₂.symm)
      exact h₁.symm.trans k₁
    · cases unique (by decide : (0 : Fin 4) < 1) (h₀.trans k₀.symm) (h₁.trans k₁.symm)
      exact h₂.symm.trans k₂
  have hcard : s.card = V.card := by
    rw [show s = univ.image g from rfl, card_image_of_injective]
    · simp
    · intro a b h
      exact unique (by decide : (0 : Fin 4) < 1) (congrArg Prod.fst h)
        (congrArg (fun t => t.2.1) h)
  obtain ⟨U,hU,hw⟩ := many s he (hcard ▸ hd) (hM.trans (by exact_mod_cast hn))
  have witness (t : U) : ∃ a b c : V, a ≠ b ∧
      f 0 a = t.val.1 ∧ f 1 a = t.val.2.1 ∧ f 1 b = t.val.2.1 ∧
      f 2 b = t.val.2.2 ∧ f 0 c = t.val.1 ∧ f 2 c = t.val.2.2 := by
    obtain ⟨hnm,⟨z,hz⟩,⟨x,hx⟩,⟨y,hy⟩⟩ := hw t t.property
    obtain ⟨a,ha⟩ := mem.mp hz
    obtain ⟨b,hb⟩ := mem.mp hx
    obtain ⟨c,hc⟩ := mem.mp hy
    refine ⟨a,b,c,?_,(coords ha).1,(coords ha).2.1,(coords hb).2.1,(coords hb).2.2,
      (coords hc).1,(coords hc).2.2⟩
    rintro rfl
    exact hnm (mem.mpr ⟨a,Prod.ext (coords ha).1 (Prod.ext (coords ha).2.1 (coords hb).2.2)⟩)
  choose a b c hab ha0 ha1 hb1 hb2 hc0 hc2 using witness
  let out (t : U) := (L (a t) 0,L (a t) 1,L (b t) 2)
  have same {i : Fin 4} {v w : V} (h : L v i = L w i) : f i v = f i w :=
    congrArg (E i) (Subtype.ext h)
  have inj : Function.Injective out := by
    intro u v h
    obtain ⟨h0,h1,h2⟩ : L (a u) 0 = L (a v) 0 ∧ L (a u) 1 = L (a v) 1 ∧ L (b u) 2 = L (b v) 2 := by simpa [out] using h
    exact Subtype.ext (Prod.ext ((ha0 u).symm.trans ((same h0).trans (ha0 v)))
      (Prod.ext ((ha1 u).symm.trans ((same h1).trans (ha1 v)))
        ((hb2 u).symm.trans ((same h2).trans (hb2 v)))))
  refine ⟨univ.image out, by simpa [card_image_of_injective _ inj] using hU, ?_⟩
  intro t ht
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  refine ⟨hL _ _,hL _ _,hL _ _,a u,(a u).property,b u,(b u).property,c u,(c u).property,
    fun h => hab u (Subtype.ext h),hI _ _,hI _ _,?_,hI _ _,?_,?_⟩
  · change (L (a u) 1).1 * _ + (L (a u) 1).2 = _
    rw [eqL ((ha1 u).trans (hb1 u).symm)]
    exact hI _ _
  · change (L (b u) 2).1 * _ + (L (b u) 2).2 = _
    rw [eqL ((hb2 u).trans (hc2 u).symm)]
    exact hI _ _
  · change (L (a u) 0).1 * _ + (L (a u) 0).2 = _
    rw [eqL ((ha0 u).trans (hc0 u).symm)]
    exact hI _ _
