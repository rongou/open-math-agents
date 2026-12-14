import OMAStatements.S_mo_139394
open OMA.S_mo_139394
open Set
open scoped ENNReal Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma oma_sal (K : PointedCone ℝ E) (h : K.toConvexCone.Salient) {z : E}
    (hz : z ∈ K) (hn : -z ∈ K) : z = 0 := by
  by_contra hnz
  exact h z hz hnz hn

lemma oma_smul (K : PointedCone ℝ E) {z : E} (hz : z ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ K := by
  exact K.smul_mem ht hz

lemma oma_bound (K : PointedCone ℝ E) (h : K.toConvexCone.Salient) {x y : E}
    (hy : y ∈ K) (hy0 : y ≠ 0) {a b : ℝ}
    (ha : x - a • y ∈ K) (hb : b • y - x ∈ K) : a ≤ b := by
  by_contra! hh
  have he : (b-a) • y = (x - a • y) + (b • y - x) := by module
  have hm : (b-a) • y ∈ K := he ▸ K.add_mem ha hb
  have ht := K.smul_mem (inv_nonneg.mpr (sub_nonneg.mpr hh.le)) hm
  rw [smul_smul, show (a-b)⁻¹ * (b-a) = -1 by
    field_simp [sub_ne_zero.mpr hh.ne]; ring, neg_one_smul] at ht
  exact hy0 (oma_sal K h hy ht)

lemma oma_metric (K : Set E) {x y : E} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hbox : box K x y a b)
    (hmin : ∀ t : ℝ, x - t • y ∈ K → t ≤ a)
    (hmax : ∀ t : ℝ, t • y - x ∈ K → b ≤ t) :
    hilbertDist K x y = ENNReal.ofReal (Real.log (b/a)) := by
  apply le_antisymm
  · apply sInf_le
    exact ⟨a,b,ha,hab,hbox,rfl⟩
  · apply le_sInf
    rintro r ⟨u,v,hu,huv,hv,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    apply Real.log_le_log (div_pos (ha.trans hab) ha)
    apply (div_le_div_iff₀ ha hu).2
    exact (mul_le_mul_of_nonneg_left (hmin u hv.1) (le_of_lt (ha.trans hab))).trans
      (mul_le_mul_of_nonneg_right (hmax v hv.2) ha.le)

lemma oma_exp {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.exp (ENNReal.ofReal (Real.log (b/a))).toReal = b/a := by
  rw [ENNReal.toReal_ofReal, Real.exp_log (div_pos (ha.trans hab) ha)]
  exact Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hab.le))

lemma oma_endpoints (K : PointedCone ℝ E) (h : K.toConvexCone.Salient)
    (hc : IsClosed (K : Set E)) {x y : E} (hy : y ∈ K)
    (hn : ¬ ∃ c : ℝ, x = c • y) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : box (K : Set E) x y a b) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ box (K : Set E) x y p q ∧
      (∀ t : ℝ, x - t • y ∈ K → t ≤ p) ∧ (∀ t : ℝ, t • y - x ∈ K → q ≤ t) := by
  have hy0 : y ≠ 0 := by
    intro hyz
    have hx : x ∈ K := by simpa [hyz] using hb.1
    have hnx : -x ∈ K := by simpa [hyz] using hb.2
    exact hn ⟨0, by simpa using oma_sal K h hx hnx⟩
  let A : Set ℝ := {t | x - t • y ∈ K}
  let B : Set ℝ := {t | t • y - x ∈ K}
  have hA : BddAbove A := ⟨b, fun t ht => oma_bound K h hy hy0 ht hb.2⟩
  have hB : BddBelow B := ⟨a, fun t ht => oma_bound K h hy hy0 hb.1 ht⟩
  have hAc : IsClosed A := hc.preimage (by fun_prop)
  have hBc : IsClosed B := hc.preimage (by fun_prop)
  have hp : sSup A ∈ A := hAc.csSup_mem ⟨a,hb.1⟩ hA
  have hq : sInf B ∈ B := hBc.csInf_mem ⟨b,hb.2⟩ hB
  refine ⟨sSup A, sInf B, ha.trans_le (le_csSup hA hb.1), ?_, ⟨hp,hq⟩,
    fun t ht => le_csSup hA ht, fun t ht => csInf_le hB ht⟩
  refine (oma_bound K h hy hy0 hp hq).lt_of_ne ?_
  intro he
  rw [← he] at hq
  have hneg : -(x - sSup A • y) ∈ K := by
    rw [neg_sub]
    exact hq
  exact hn ⟨_, sub_eq_zero.mp (oma_sal K h hp hneg)⟩

lemma oma_measured (K : PointedCone ℝ E) (h : K.toConvexCone.Salient)
    (hc : IsClosed (K : Set E)) {x y : E} (hy : y ∈ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    measuredBox (hilbertDist (K : Set E)) x y a b ↔ box (K : Set E) x y a b := by
  by_cases hn : ∃ c : ℝ, x = c • y
  · obtain ⟨c,rfl⟩ := hn
    by_cases hz : y = 0
    · subst y
      have hh : measuredBox (hilbertDist (K : Set E)) (c • (0 : E)) 0 a b :=
        Or.inl ⟨a, by simp, le_rfl, hab.le⟩
      exact ⟨fun _ => by simpa [box] using K.zero_mem, fun _ => hh⟩
    have hray : ∀ t : ℝ, t • y ∈ K → 0 ≤ t := by
      intro t ht
      have hh : (0 : ℝ) ≤ t :=
        oma_bound K h hy hz (x := (0 : E))
          (by simpa using K.zero_mem) (by simpa using ht)
      exact hh
    have hdist : hilbertDist (K : Set E) (c • y) y = ⊤ ∨
        Real.exp (hilbertDist (K : Set E) (c • y) y).toReal = 1 := by
      by_cases hp : 0 < c
      · right
        have hlim : Filter.Tendsto
            (fun t : ℝ => ENNReal.ofReal (Real.log ((c+t)/c))) (𝓝[>] 0) (𝓝 0) := by
          have ht : ContinuousAt (fun t : ℝ => ENNReal.ofReal (Real.log ((c+t)/c))) 0 := by
            refine ENNReal.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ?_) |>.comp ?_
            · simpa [hp.ne'] using (one_ne_zero : (1 : ℝ) ≠ 0)
            · fun_prop
          simpa [hp.ne'] using ht.tendsto.mono_left nhdsWithin_le_nhds
        have hzero : hilbertDist (K : Set E) (c • y) y = 0 := by
          apply le_antisymm _ bot_le
          apply ge_of_tendsto hlim
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          apply sInf_le
          refine ⟨c,c+t,hp,by linarith,?_,rfl⟩
          exact ⟨by simpa using K.zero_mem, by
            rw [add_smul, add_sub_cancel_left]
            exact K.smul_mem ht.le hy⟩
        simp [hzero]
      · left
        unfold hilbertDist
        apply top_unique
        apply le_sInf
        rintro r ⟨u,v,hu,huv,hbox,rfl⟩
        have hh := hray (c-u) (by simpa [sub_smul] using hbox.1)
        linarith
    constructor
    · rintro (⟨t,ht,hat,htb⟩ | ⟨hf,hs⟩)
      · rw [ht]
        exact ⟨by rw [← sub_smul]; exact K.smul_mem (sub_nonneg.mpr hat) hy,
          by rw [← sub_smul]; exact K.smul_mem (sub_nonneg.mpr htb) hy⟩
      · rcases hdist with ht | ht
        · exact (hf ht).elim
        · dsimp at hs
          rw [ht] at hs
          exact (not_lt_of_ge (Real.one_le_exp (ENNReal.toReal_nonneg)) hs.1).elim
    · intro hb
      exact Or.inl ⟨c,rfl,sub_nonneg.mp (hray _ (by simpa [sub_smul] using hb.1)),
        sub_nonneg.mp (hray _ (by simpa [sub_smul] using hb.2))⟩
  have recover : ∀ u v : ℝ, 0 < u → u < v → box (K : Set E) x y u v →
      ∃ p q : ℝ, box (K : Set E) x y p q ∧
        (∀ t : ℝ, x - t • y ∈ K → t ≤ p) ∧ (∀ t : ℝ, t • y - x ∈ K → q ≤ t) ∧
        hilbertDist (K : Set E) x y ≠ ⊤ ∧
        Real.exp (hilbertDist (K : Set E) (x+y) y).toReal <
          Real.exp (hilbertDist (K : Set E) x y).toReal ∧
        (Real.exp (hilbertDist (K : Set E) (x+y) y).toReal - 1) /
          (Real.exp (hilbertDist (K : Set E) x y).toReal -
            Real.exp (hilbertDist (K : Set E) (x+y) y).toReal) = p ∧
        Real.exp (hilbertDist (K : Set E) x y).toReal * p = q := by
    intro u v hu huv hb
    obtain ⟨p,q,hp,hpq,hbox,hlo,hhi⟩ := oma_endpoints K h hc hy hn hu huv hb
    have he₁ (t : ℝ) : x + y - (t+1) • y = x - t • y := by module
    have he₂ (t : ℝ) : (t+1) • y - (x+y) = t • y - x := by module
    have hs : box (K : Set E) (x+y) y (p+1) (q+1) :=
      ⟨by rw [he₁]; exact hbox.1, by rw [he₂]; exact hbox.2⟩
    have hpos : 0 < p+1 := by linarith
    have hlt : p+1 < q+1 := by linarith
    have hd := oma_metric _ hp hpq hbox hlo hhi
    have hd' := oma_metric _ hpos hlt hs (fun t ht => by
      have he := he₁ (t-1)
      rw [sub_add_cancel] at he
      rw [he] at ht
      linarith [hlo _ ht]) (fun t ht => by
      have he := he₂ (t-1)
      rw [sub_add_cancel] at he
      rw [he] at ht
      linarith [hhi _ ht])
    refine ⟨p,q,hbox,hlo,hhi,by rw [hd]; exact ENNReal.ofReal_ne_top, ?_⟩
    rw [hd, hd', oma_exp hp hpq, oma_exp hpos hlt]
    have hlt' : (q+1)/(p+1) < q/p := by
      apply (div_lt_div_iff₀ hpos hp).2
      nlinarith
    refine ⟨hlt', ?_, ?_⟩
    · apply (div_eq_iff (sub_ne_zero.mpr hlt'.ne')).2
      field_simp [hp.ne', hpos.ne']
      <;> ring
    · field_simp
  constructor
  · rintro (⟨c,hc',_,_⟩ | ⟨hf,hs⟩)
    · exact (hn ⟨c,hc'⟩).elim
    have hex : ∃ u v : ℝ, 0 < u ∧ u < v ∧ box (K : Set E) x y u v := by
      by_contra he
      apply hf
      apply top_unique
      apply le_sInf
      rintro r ⟨u,v,hu,huv,hb,rfl⟩
      exact (he ⟨u,v,hu,huv,hb⟩).elim
    obtain ⟨u,v,hu,huv,hb⟩ := hex
    obtain ⟨p,q,hpq,_,_,_,_,he₁,he₂⟩ := recover u v hu huv hb
    dsimp at hs
    rw [he₁, he₂] at hs
    exact ⟨by
      have he : x - a • y = (x - p • y) + (p-a) • y := by module
      rw [he]
      exact K.add_mem hpq.1 (K.smul_mem (sub_nonneg.mpr hs.2.1) hy), by
      have he : b • y - x = (q • y - x) + (b-q) • y := by module
      rw [he]
      exact K.add_mem hpq.2 (K.smul_mem (sub_nonneg.mpr hs.2.2) hy)⟩
  · intro hb
    obtain ⟨p,q,_,hlo,hhi,hf,hlt,he₁,he₂⟩ := recover a b ha hab hb
    refine Or.inr ⟨hf, hlt, ?_, ?_⟩
    · rw [he₁]
      exact hlo _ hb.1
    · rw [he₁,he₂]
      exact hhi _ hb.2

lemma oma_join {K L : Set E} {x₁ x₂ y₁ y₂ : E} {a b : ℝ}
    (h₁ : box K x₁ y₁ a b) (h₂ : box L x₂ y₂ a b) :
    box (mink K L) (x₁+x₂) (y₁+y₂) a b := by
  exact ⟨⟨_,h₁.1,_,h₂.1,by module⟩,⟨_,h₁.2,_,h₂.2,by module⟩⟩

lemma oma_splitvectors {x y u₁ u₂ v₁ v₂ : E} {a b : ℝ} (hab : a < b)
    (hu : u₁+u₂ = x-a • y) (hv : v₁+v₂ = b • y-x) :
    ∃ x₁ x₂ y₁ y₂ : E, x₁+x₂=x ∧ y₁+y₂=y ∧
      y₁=(b-a)⁻¹ • (u₁+v₁) ∧ y₂=(b-a)⁻¹ • (u₂+v₂) ∧
      x₁=a • y₁+u₁ ∧ x₂=a • y₂+u₂ ∧
      x₁-a • y₁=u₁ ∧ x₂-a • y₂=u₂ ∧ b • y₁-x₁=v₁ ∧ b • y₂-x₂=v₂ := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsum : (u₁+v₁)+(u₂+v₂) = (b-a) • y := by
    calc
      _ = (u₁+u₂)+(v₁+v₂) := by abel
      _ = _ := by rw [hu,hv]; module
  let y₁ := (b-a)⁻¹ • (u₁+v₁)
  let y₂ := (b-a)⁻¹ • (u₂+v₂)
  have hy : y₁+y₂=y := by
    dsimp [y₁,y₂]
    rw [← smul_add, hsum, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hh (u v : E) : b • ((b-a)⁻¹ • (u+v)) - (a • ((b-a)⁻¹ • (u+v))+u)=v := by
    let w := (b-a)⁻¹ • (u+v)
    change b • w - (a • w+u)=v
    calc
      _ = (b-a) • w - u := by module
      _ = _ := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hn, one_smul]; abel
  refine ⟨a • y₁+u₁,a • y₂+u₂,y₁,y₂,?_,hy,rfl,rfl,rfl,rfl,?_,?_,hh _ _,hh _ _⟩
  · calc
      _ = a • (y₁+y₂)+(u₁+u₂) := by module
      _ = _ := by rw [hy,hu]; abel
  · abel
  · abel

lemma oma_int_add (K : PointedCone ℝ E) {u v : E}
    (hu : u ∈ interior (K : Set E)) (hv : v ∈ K) :
    u+v ∈ interior (K : Set E) := by
  have hs : (fun w : E => w+v) '' interior (K : Set E) ⊆ (K : Set E) := by
    rintro z ⟨w,hw,rfl⟩
    exact K.add_mem (interior_subset hw) hv
  exact interior_maximal hs (isOpenMap_add_right v _ isOpen_interior) ⟨u,hu,rfl⟩

lemma oma_int_smul (K : PointedCone ℝ E) {u : E}
    (hu : u ∈ interior (K : Set E)) {t : ℝ} (ht : 0 < t) :
    t • u ∈ interior (K : Set E) := by
  have hs : (fun w : E => t • w) '' interior (K : Set E) ⊆ (K : Set E) := by
    rintro z ⟨w,hw,rfl⟩
    exact K.smul_mem ht.le (interior_subset hw)
  exact interior_maximal hs (isOpenMap_smul₀ ht.ne' _ isOpen_interior) ⟨u,hu,rfl⟩

lemma oma_int_decomp (K L : PointedCone ℝ E)
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    {y : E} (hy : y ∈ interior (mink (K : Set E) (L : Set E))) :
    y ∈ mink (interior (K : Set E)) (interior (L : Set E)) := by
  obtain ⟨u,hu⟩ := hK
  obtain ⟨v,hv⟩ := hL
  have ht : ContinuousAt (fun t : ℝ => y - t • (u+v)) 0 := by fun_prop
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, y - t • (u+v) ∈ mink (K : Set E) (L : Set E) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ht.preimage_mem_nhds
    simpa [mem_interior_iff_mem_nhds] using hy
  have he : ∃ t : ℝ, 0 < t ∧ y - t • (u+v) ∈ mink (K : Set E) (L : Set E) :=
    (hm.and self_mem_nhdsWithin).exists.imp (fun t ht => ⟨ht.2,ht.1⟩)
  obtain ⟨t,ht,p,hp,q,hq,heq⟩ := he
  refine ⟨t • u+p, oma_int_add K (oma_int_smul K hu ht) hp,
    t • v+q, oma_int_add L (oma_int_smul L hv ht) hq, ?_⟩
  calc
    _ = t • (u+v) + (p+q) := by module
    _ = _ := by rw [heq]; abel

lemma oma_int_measured (K : PointedCone ℝ E) (h : K.toConvexCone.Salient)
    (hc : IsClosed (K : Set E)) {d : E → E → ℝ≥0∞}
    (hd : ∀ u ∈ interior (K : Set E), ∀ v ∈ interior (K : Set E),
      d u v = hilbertDist (K : Set E) u v)
    {x y : E} (hx : x ∈ interior (K : Set E)) (hy : y ∈ interior (K : Set E))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    measuredBox d x y a b ↔ box (K : Set E) x y a b := by
  have he := oma_measured K h hc (interior_subset hy) ha hab (x := x)
  unfold measuredBox at *
  rw [hd x hx y hy, hd (x+y) (oma_int_add K hx (interior_subset hy)) y hy]
  exact he

lemma oma_int_widen (K L : PointedCone ℝ E) {x y : E} {a b t : ℝ} (ht : 0 < t)
    (hy : y ∈ mink (interior (K : Set E)) (interior (L : Set E)))
    (hb : box (mink (K : Set E) (L : Set E)) x y a b) :
    box (mink (interior (K : Set E)) (interior (L : Set E))) x y (a-t) (b+t) := by
  obtain ⟨y₁,hy₁,y₂,hy₂,hey⟩ := hy
  obtain ⟨u₁,hu₁,u₂,hu₂,heu⟩ := hb.1
  obtain ⟨v₁,hv₁,v₂,hv₂,hev⟩ := hb.2
  refine ⟨⟨_,oma_int_add K (oma_int_smul K hy₁ ht) hu₁,
    _,oma_int_add L (oma_int_smul L hy₂ ht) hu₂,?_⟩,
    ⟨_,oma_int_add K (oma_int_smul K hy₁ ht) hv₁,
    _,oma_int_add L (oma_int_smul L hy₂ ht) hv₂,?_⟩⟩
  · calc
      _ = t • (y₁+y₂) + (u₁+u₂) := by module
      _ = _ := by rw [hey,heu]; module
  · calc
      _ = t • (y₁+y₂) + (v₁+v₂) := by module
      _ = _ := by rw [hey,hev]; module

end

theorem OMA.solution : type_of% @OMA.S_mo_139394.main := by
  intro E _ _ _ K L hK hL hKc hLc x y hx hy
  constructor
  · apply le_antisymm
    · apply le_sInf
      rintro r ⟨a,b,ha,hab,hs,rfl⟩
      obtain ⟨x₁,x₂,y₁,y₂,hx',hy',_,_,hy₁,hy₂,hm₁,hm₂⟩ := hs
      have hb := oma_join ((oma_measured K hK hKc hy₁ ha hab).1 hm₁)
        ((oma_measured L hL hLc hy₂ ha hab).1 hm₂)
      rw [hx',hy'] at hb
      exact sInf_le ⟨a,b,ha,hab,hb,rfl⟩
    · apply le_sInf
      rintro r ⟨a,b,ha,hab,hb,rfl⟩
      obtain ⟨u₁,hu₁,u₂,hu₂,heu⟩ := hb.1
      obtain ⟨v₁,hv₁,v₂,hv₂,hev⟩ := hb.2
      obtain ⟨x₁,x₂,y₁,y₂,hx',hy',ey₁,ey₂,ex₁,ex₂,el₁,el₂,eh₁,eh₂⟩ :=
        oma_splitvectors hab heu hev
      have hiy₁ : y₁ ∈ K := ey₁ ▸ K.smul_mem (inv_nonneg.mpr (sub_nonneg.mpr hab.le)) (K.add_mem hu₁ hv₁)
      have hiy₂ : y₂ ∈ L := ey₂ ▸ L.smul_mem (inv_nonneg.mpr (sub_nonneg.mpr hab.le)) (L.add_mem hu₂ hv₂)
      have hix₁ : x₁ ∈ K := ex₁ ▸ K.add_mem (K.smul_mem ha.le hiy₁) hu₁
      have hix₂ : x₂ ∈ L := ex₂ ▸ L.add_mem (L.smul_mem ha.le hiy₂) hu₂
      apply sInf_le
      exact ⟨a,b,ha,hab,⟨x₁,x₂,y₁,y₂,hx',hy',hix₁,hix₂,hiy₁,hiy₂,
        (oma_measured K hK hKc hiy₁ ha hab).2 ⟨el₁ ▸ hu₁,eh₁ ▸ hv₁⟩,
        (oma_measured L hL hLc hiy₂ ha hab).2 ⟨el₂ ▸ hu₂,eh₂ ▸ hv₂⟩⟩,rfl⟩
  · intro hKi hLi hyi d₁ d₂ hd₁ hd₂
    apply le_antisymm
    · apply le_sInf
      rintro r ⟨a,b,ha,hab,hs,rfl⟩
      obtain ⟨x₁,x₂,y₁,y₂,hx',hy',hx₁,hx₂,hy₁,hy₂,hm₁,hm₂⟩ := hs
      have hb := oma_join ((oma_int_measured K hK hKc hd₁ hx₁ hy₁ ha hab).1 hm₁)
        ((oma_int_measured L hL hLc hd₂ hx₂ hy₂ ha hab).1 hm₂)
      rw [hx',hy'] at hb
      exact sInf_le ⟨a,b,ha,hab,hb,rfl⟩
    · apply le_sInf
      rintro r ⟨a,b,ha,hab,hb,rfl⟩
      have hlim : Filter.Tendsto
          (fun t : ℝ => ENNReal.ofReal (Real.log ((b+t)/(a-t)))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (Real.log (b/a)))) := by
        have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal (Real.log ((b+t)/(a-t)))) 0 := by
          refine ENNReal.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ?_) |>.comp ?_
          · simpa using (div_ne_zero (ha.trans hab).ne' ha.ne')
          · have hn : a - (0 : ℝ) ≠ 0 := by simpa using ha.ne'
            fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hlim
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < a :=
        (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) hta
      have hap : 0 < a-t := sub_pos.mpr hta
      have habp : a-t < b+t := by linarith
      have hw := oma_int_widen K L ht (oma_int_decomp K L hKi hLi hyi) hb
      obtain ⟨u₁,hu₁,u₂,hu₂,heu⟩ := hw.1
      obtain ⟨v₁,hv₁,v₂,hv₂,hev⟩ := hw.2
      obtain ⟨x₁,x₂,y₁,y₂,hx',hy',ey₁,ey₂,ex₁,ex₂,el₁,el₂,eh₁,eh₂⟩ :=
        oma_splitvectors habp heu hev
      have hs : 0 < ((b+t)-(a-t))⁻¹ := inv_pos.mpr (sub_pos.mpr habp)
      have hiy₁ : y₁ ∈ interior (K : Set E) :=
        ey₁ ▸ oma_int_smul K (oma_int_add K hu₁ (interior_subset hv₁)) hs
      have hiy₂ : y₂ ∈ interior (L : Set E) :=
        ey₂ ▸ oma_int_smul L (oma_int_add L hu₂ (interior_subset hv₂)) hs
      have hix₁ : x₁ ∈ interior (K : Set E) :=
        ex₁ ▸ oma_int_add K (oma_int_smul K hiy₁ hap) (interior_subset hu₁)
      have hix₂ : x₂ ∈ interior (L : Set E) :=
        ex₂ ▸ oma_int_add L (oma_int_smul L hiy₂ hap) (interior_subset hu₂)
      apply sInf_le
      exact ⟨a-t,b+t,hap,habp,⟨x₁,x₂,y₁,y₂,hx',hy',hix₁,hix₂,hiy₁,hiy₂,
        (oma_int_measured K hK hKc hd₁ hix₁ hiy₁ hap habp).2
          ⟨el₁ ▸ interior_subset hu₁,eh₁ ▸ interior_subset hv₁⟩,
        (oma_int_measured L hL hLc hd₂ hix₂ hiy₂ hap habp).2
          ⟨el₂ ▸ interior_subset hu₂,eh₂ ▸ interior_subset hv₂⟩⟩,rfl⟩
