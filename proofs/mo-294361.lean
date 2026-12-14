import OMAStatements.S_mo_294361

namespace OMA.S_mo_294361_helper

open OMA.S_mo_294361
open scoped BigOperators

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {F : BoundedFiltration k V}

lemma fil_antitone (F : BoundedFiltration k V) {m n : ℤ} (h : m ≤ n) : F.fil n ≤ F.fil m := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : F.fil (m + (d + 1 : ℕ)) ≤ F.fil (m + d) := by
      rw [Nat.cast_succ, ← add_assoc]; exact F.anti _
    exact le_trans h1 ih

lemma proj_eq_zero_of_mem (S : Splitting F) {n m : ℤ} {x : V} (hx : x ∈ F.fil n) (hm : m < n) :
    S.proj m x = 0 := (S.mem_fil_iff n x).1 hx m hm

lemma proj_proj (S : Splitting F) (m n : ℤ) (x : V) :
    S.proj m (S.proj n x) = if m = n then S.proj m x else 0 := by
  have h := LinearMap.congr_fun (S.ortho m n) x
  split_ifs at h ⊢ <;> simpa using h

lemma proj_proj_self (S : Splitting F) (m : ℤ) (x : V) : S.proj m (S.proj m x) = S.proj m x := by
  simp [proj_proj]

lemma proj_mem_fil (S : Splitting F) (m : ℤ) (x : V) : S.proj m x ∈ F.fil m := by
  rw [S.mem_fil_iff]
  intro j hj
  rw [proj_proj, if_neg (ne_of_lt hj)]

lemma sub_proj_mem (S : Splitting F) {n : ℤ} {x : V} (hx : x ∈ F.fil n) :
    x - S.proj n x ∈ F.fil (n + 1) := by
  rw [S.mem_fil_iff]
  intro m hm
  rw [map_sub, proj_proj]
  rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hm) with hm' | rfl
  · rw [if_neg (ne_of_lt hm'), proj_eq_zero_of_mem S hx hm', sub_zero]
  · rw [if_pos rfl, sub_self]

lemma sum_proj (S : Splitting F) (x : V) : ∑ m ∈ Finset.Ico F.lo F.hi, S.proj m x = x := by
  have h := LinearMap.congr_fun S.sum_eq_one x
  simpa [LinearMap.sum_apply] using h

lemma proj_out (S : Splitting F) {m : ℤ} (hm : m ∉ Finset.Ico F.lo F.hi) : S.proj m = 0 := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
  exact S.support m hm

lemma ext_proj (S : Splitting F) {x y : V} (h : ∀ m, S.proj m x = S.proj m y) : x = y := by
  rw [← sum_proj S x, ← sum_proj S y]
  exact Finset.sum_congr rfl fun m _ => h m

lemma sum_proj_pick (S : Splitting F) (n : ℤ) (a : ℤ → V) :
    ∑ m ∈ Finset.Ico F.lo F.hi, S.proj n (S.proj m (a m)) = S.proj n (a n) := by
  by_cases hn : n ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single n]
    · rw [proj_proj_self]
    · intro b _ hb; rw [proj_proj, if_neg (Ne.symm hb)]
    · intro h; exact absurd hn h
  · simp [proj_out S hn]

def Pres (F : BoundedFiltration k V) (g : V →ₗ[k] V) : Prop :=
  ∀ n x, x ∈ F.fil n → g x ∈ F.fil n

def gr (S T : Splitting F) (g : V →ₗ[k] V) : V →ₗ[k] V :=
  ∑ m ∈ Finset.Ico F.lo F.hi, (T.proj m).comp (g.comp (S.proj m))

lemma gr_apply (S T : Splitting F) (g : V →ₗ[k] V) (x : V) :
    gr S T g x = ∑ m ∈ Finset.Ico F.lo F.hi, T.proj m (g (S.proj m x)) := by
  simp [gr, LinearMap.sum_apply]

lemma proj_gr (S T : Splitting F) (g : V →ₗ[k] V) (n : ℤ) (x : V) :
    T.proj n (gr S T g x) = T.proj n (g (S.proj n x)) := by
  rw [gr_apply, map_sum]; exact sum_proj_pick T n (fun m => g (S.proj m x))

lemma gr_proj (S T : Splitting F) (g : V →ₗ[k] V) (n : ℤ) (x : V) :
    gr S T g (S.proj n x) = T.proj n (g (S.proj n x)) := by
  rw [gr_apply]
  by_cases hn : n ∈ Finset.Ico F.lo F.hi
  · rw [Finset.sum_eq_single n]
    · rw [proj_proj_self]
    · intro b _ hb; rw [proj_proj, if_neg hb, map_zero, map_zero]
    · intro h; exact absurd hn h
  · simp [proj_out S hn]

lemma key (S T : Splitting F) {g : V →ₗ[k] V} (hg : Pres F g) {m : ℤ} {x : V}
    (hx : x ∈ F.fil m) : T.proj m (g (S.proj m x)) = T.proj m (g x) := by
  have h := proj_eq_zero_of_mem T (hg _ _ (sub_proj_mem S hx)) (lt_add_one m)
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

lemma gr_sub_mem (S T : Splitting F) {g : V →ₗ[k] V} (hg : Pres F g) {n : ℤ} {x : V}
    (hx : x ∈ F.fil n) : gr S T g x - g x ∈ F.fil (n + 1) := by
  rw [T.mem_fil_iff]
  intro j hj
  rw [map_sub, proj_gr, key S T hg (fil_antitone F (Int.lt_add_one_iff.1 hj) hx), sub_self]

lemma gr_pres (S T : Splitting F) {g : V →ₗ[k] V} (hg : Pres F g) : Pres F (gr S T g) := by
  intro n x hx
  have h1 := fil_antitone F (le_of_lt (lt_add_one n)) (gr_sub_mem S T hg hx)
  have h2 := hg n x hx
  simpa using add_mem h1 h2

lemma gr_comp (R S T : Splitting F) {g h : V →ₗ[k] V} (hg : Pres F g) (hh : Pres F h) :
    (gr S T g).comp (gr R S h) = gr R T (g.comp h) := by
  ext x
  apply ext_proj T
  intro m
  rw [LinearMap.comp_apply, proj_gr, proj_gr, proj_gr, LinearMap.comp_apply]
  exact key S T hg (hh _ _ (proj_mem_fil R m x))

lemma gr_id (S : Splitting F) : gr S S LinearMap.id = LinearMap.id := by
  ext x
  apply ext_proj S
  intro m
  rw [proj_gr, LinearMap.id_apply, proj_proj_self, LinearMap.id_apply]

lemma pres_id : Pres F LinearMap.id := fun _ _ h => h

lemma pres_of_parab {g : V ≃ₗ[k] V} (h : InParabolic F g) : Pres F g.toLinearMap :=
  fun n x hx => (h n x).2 hx

lemma pres_symm_of_parab {g : V ≃ₗ[k] V} (h : InParabolic F g) : Pres F g.symm.toLinearMap :=
  fun n x hx => (h n _).1 (by simpa using hx)

lemma parab_of_pres {g : V ≃ₗ[k] V} (h1 : Pres F g.toLinearMap) (h2 : Pres F g.symm.toLinearMap) :
    InParabolic F g := by
  intro n x
  constructor
  · intro h; simpa using h2 n _ h
  · intro h; exact h1 n x h

lemma levi_apply {S : Splitting F} {g : V ≃ₗ[k] V} (h : InLevi S g) (m : ℤ) (x : V) :
    S.proj m (g x) = g (S.proj m x) := by
  simpa using (LinearMap.congr_fun (h m) x).symm

lemma levi_of_apply {S : Splitting F} {g : V ≃ₗ[k] V}
    (h : ∀ m x, g (S.proj m x) = S.proj m (g x)) : InLevi S g := by
  intro m; ext x; exact h m x

lemma levi_mul {S : Splitting F} {g h : V ≃ₗ[k] V} (hg : InLevi S g) (hh : InLevi S h) :
    InLevi S (g * h) :=
  levi_of_apply (fun m x => by simp [levi_apply hg, levi_apply hh])

lemma levi_symm {S : Splitting F} {g : V ≃ₗ[k] V} (h : InLevi S g) : InLevi S g.symm := by
  intro m
  ext x
  apply g.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← levi_apply h, LinearEquiv.apply_symm_apply]

lemma levi_pres {S : Splitting F} {g : V ≃ₗ[k] V} (h : InLevi S g) : Pres F g.toLinearMap := by
  intro n x hx
  rw [S.mem_fil_iff] at hx ⊢
  intro m hm
  simp [levi_apply h, hx m hm]

lemma levi_parab {S : Splitting F} {g : V ≃ₗ[k] V} (h : InLevi S g) : InParabolic F g :=
  parab_of_pres (levi_pres h) (levi_pres (levi_symm h))

lemma levi_unip_eq_one {S : Splitting F} {g : V ≃ₗ[k] V} (hl : InLevi S g)
    (hu : InUnipotent F g) : g = 1 := by
  have key : ∀ y, g y = y := by
    intro y
    apply ext_proj S
    intro m
    have h := proj_eq_zero_of_mem S (hu.2 m _ (proj_mem_fil S m y)) (lt_add_one m)
    rw [map_sub, levi_apply hl, proj_proj_self, sub_eq_zero] at h
    rw [levi_apply hl, h]
  ext y
  simpa using key y

lemma unip_mul {g h : V ≃ₗ[k] V} (hg : InUnipotent F g) (hh : InUnipotent F h) :
    InUnipotent F (g * h) := by
  refine ⟨fun n x => ?_, fun n x hx => ?_⟩
  · rw [LinearEquiv.mul_apply, hg.1, hh.1]
  · rw [LinearEquiv.mul_apply]
    have := add_mem (hg.2 n _ ((hh.1 n x).2 hx)) (hh.2 n x hx)
    simpa using this

lemma parab_mul {g h : V ≃ₗ[k] V} (hg : InParabolic F g) (hh : InParabolic F h) :
    InParabolic F (g * h) := by
  intro n x; rw [LinearEquiv.mul_apply, hg, hh]

lemma parab_inv {g : V ≃ₗ[k] V} (hg : InParabolic F g) : InParabolic F g⁻¹ := by
  intro n x
  rw [← hg n (g⁻¹ x)]; simp

lemma unip_inv {g : V ≃ₗ[k] V} (hg : InUnipotent F g) : InUnipotent F g⁻¹ := by
  refine ⟨parab_inv hg.1, fun n x hx => ?_⟩
  have h := hg.2 n (g⁻¹ x) ((parab_inv hg.1 n x).2 hx)
  have h2 := neg_mem h
  simpa using h2

lemma unip_conj {p u : V ≃ₗ[k] V} (hp : InParabolic F p) (hu : InUnipotent F u) :
    InUnipotent F (p * u * p⁻¹) :=
  ⟨parab_mul (parab_mul hp hu.1) (parab_inv hp), fun n x hx => by
    have h := hu.2 n (p⁻¹ x) ((parab_inv hp n x).2 hx)
    have h2 := (hp _ _).2 h
    simpa using h2⟩

lemma unip_nil {u : V ≃ₗ[k] V} (hu : InUnipotent F u) :
    (u.toLinearMap - LinearMap.id) ^ (F.hi - F.lo).toNat = 0 := by
  have h : ∀ j : ℕ, ∀ x, ((u.toLinearMap - LinearMap.id : V →ₗ[k] V) ^ j) x ∈ F.fil (F.lo + j) := by
    intro j
    induction j with
    | zero => intro x; simp [F.exhaustive]
    | succ j ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
      simpa using hu.2 _ _ (ih x)
  ext x
  have := h (F.hi - F.lo).toNat x
  rw [show F.lo + ((F.hi - F.lo).toNat : ℤ) = F.hi by have := F.lo_le_hi; omega,
    F.separated] at this
  simpa using this

lemma cochar_apply (S : Splitting F) (t : kˣ) (x : V) :
    cocharacterMap S t x = ∑ m ∈ Finset.Ico F.lo F.hi, ((t ^ m : kˣ) : k) • S.proj m x := by
  simp [cocharacterMap, LinearMap.sum_apply]

lemma proj_cochar (S : Splitting F) (t : kˣ) (m : ℤ) (x : V) :
    S.proj m (cocharacterMap S t x) = ((t ^ m : kˣ) : k) • S.proj m x := by
  rw [cochar_apply, map_sum]
  have := sum_proj_pick S m (fun n => ((t ^ n : kˣ) : k) • x)
  simp only [map_smul] at this ⊢
  exact this

lemma cochar_proj (S : Splitting F) (t : kˣ) (m : ℤ) (x : V) :
    cocharacterMap S t (S.proj m x) = ((t ^ m : kˣ) : k) • S.proj m x := by
  apply ext_proj S
  intro n
  rw [proj_cochar, map_smul, proj_proj]
  split_ifs with h
  · subst h; rfl
  · simp

lemma cochar_one (S : Splitting F) (x : V) : cocharacterMap S 1 x = x := by
  simp [cochar_apply, sum_proj]

lemma cochar_mul (S : Splitting F) (s t : kˣ) (x : V) :
    cocharacterMap S (s * t) x = cocharacterMap S s (cocharacterMap S t x) := by
  apply ext_proj S
  intro m
  rw [proj_cochar, proj_cochar, proj_cochar, smul_smul, mul_zpow, Units.val_mul]

def lamE (S : Splitting F) (t : kˣ) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (cocharacterMap S t) (cocharacterMap S t⁻¹)
    (by ext x; simp [← cochar_mul, cochar_one])
    (by ext x; simp [← cochar_mul, cochar_one])

def lam (S : Splitting F) : kˣ →* (V ≃ₗ[k] V) where
  toFun := lamE S
  map_one' := by ext x; exact cochar_one S x
  map_mul' s t := by ext x; exact cochar_mul S s t x

lemma part1 (k V W : Type) [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (FV : BoundedFiltration k V) (FW : BoundedFiltration k W) (f : V →ₗ[k] W)
    (hf : ∀ n : ℤ, (FV.fil n).map f ≤ FW.fil n) :
    ((∀ n : ℤ, (FV.fil n).map f = LinearMap.range f ⊓ FW.fil n) ↔
        (∀ (n : ℤ) (v : V), v ∈ FV.fil n → f v ∈ FW.fil (n + 1) →
          ∃ z : V, f z = 0 ∧ z ∈ FV.fil n ∧ v - z ∈ FV.fil (n + 1))) := by
  constructor
  · intro hs n v hv hfv
    have hm : f v ∈ (FV.fil (n + 1)).map f := by
      rw [hs]; exact ⟨⟨v, rfl⟩, hfv⟩
    obtain ⟨w, hw, hfw⟩ := hm
    refine ⟨v - w, by simp [hfw], sub_mem hv (fil_antitone FV (le_of_lt (lt_add_one n)) hw), ?_⟩
    simpa using hw
  · intro hg n
    apply le_antisymm (le_inf (LinearMap.map_le_range) (hf n))
    rintro y ⟨⟨x, rfl⟩, hy⟩
    by_cases hn : n ≤ FV.lo
    · exact ⟨x, fil_antitone FV hn (FV.exhaustive ▸ Submodule.mem_top), rfl⟩
    · have hj : ∀ j : ℕ, FV.lo + j ≤ n → ∃ x', f x' = f x ∧ x' ∈ FV.fil (FV.lo + j) := by
        intro j
        induction j with
        | zero => intro _; exact ⟨x, rfl, by simp [FV.exhaustive]⟩
        | succ j ih =>
          intro hjn
          obtain ⟨x', hx'1, hx'2⟩ := ih (by push_cast at hjn; omega)
          have hfx : f x' ∈ FW.fil (FV.lo + j + 1) := by
            rw [hx'1]; exact fil_antitone FW (by push_cast at hjn; omega) hy
          obtain ⟨z, hz1, _, hz3⟩ := hg _ x' hx'2 hfx
          refine ⟨x' - z, by simp [hz1, hx'1], ?_⟩
          rw [Nat.cast_succ, ← add_assoc]; exact hz3
      obtain ⟨x', h1, h2⟩ := hj (n - FV.lo).toNat (by omega)
      rw [show FV.lo + ((n - FV.lo).toNat : ℤ) = n by omega] at h2
      exact ⟨x', h2, h1⟩

end OMA.S_mo_294361_helper

open OMA.S_mo_294361 OMA.S_mo_294361_helper in
theorem OMA.solution : type_of% @OMA.S_mo_294361.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro k V _ _ _ F S
    refine ⟨lam S, fun t => rfl, fun t m v => cochar_proj S t m v, fun t => ?_, fun g t hg => ?_⟩
    · apply levi_of_apply
      intro m x
      show cocharacterMap S t (S.proj m x) = S.proj m (cocharacterMap S t x)
      rw [cochar_proj, proj_cochar]
    · ext x
      show g (cocharacterMap S t x) = cocharacterMap S t (g x)
      apply ext_proj S
      intro m
      rw [levi_apply hg, proj_cochar, proj_cochar, map_smul, levi_apply hg]
  · intro k V _ _ _ F S
    refine ⟨fun n x => Iff.rfl, fun g h => parab_mul, fun g => parab_inv,
      ⟨fun n x => Iff.rfl, fun n x hx => ?_⟩, fun g h => unip_mul, fun g => unip_inv,
      fun p u => unip_conj, fun u => unip_nil, levi_of_apply (fun m x => rfl),
      fun g h => levi_mul, fun g hg => levi_symm hg, fun g hg => levi_parab hg, ?_⟩
    · rw [show (1 : V ≃ₗ[k] V) x = x from rfl, sub_self]; exact zero_mem _
    intro p hp
    have hpp := pres_of_parab hp
    have hps := pres_symm_of_parab hp
    let l : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (gr S S p.toLinearMap) (gr S S p.symm.toLinearMap)
      (by
        rw [gr_comp S S S hpp hps]
        have : p.toLinearMap.comp p.symm.toLinearMap = LinearMap.id := by ext; simp
        rw [this, gr_id])
      (by
        rw [gr_comp S S S hps hpp]
        have : p.symm.toLinearMap.comp p.toLinearMap = LinearMap.id := by ext; simp
        rw [this, gr_id])
    have hl : InLevi S l := levi_of_apply (fun m x => by
      show gr S S p.toLinearMap (S.proj m x) = S.proj m (gr S S p.toLinearMap x)
      rw [gr_proj, proj_gr])
    have hlp := levi_parab hl
    have hu : InUnipotent F (l⁻¹ * p) := by
      refine ⟨parab_mul (parab_inv hlp) hp, fun n x hx => ?_⟩
      have h1 := gr_sub_mem S S hpp hx
      have h2 : p x - l x ∈ F.fil (n + 1) := by
        show p x - gr S S p.toLinearMap x ∈ F.fil (n + 1)
        have := neg_mem h1
        simpa using this
      have h3 := (parab_inv hlp (n + 1) (p x - l x)).2 h2
      simpa using h3
    refine ⟨(l, l⁻¹ * p), ⟨hl, hu, by simp⟩, ?_⟩
    rintro ⟨l', u'⟩ ⟨hl', hu', hp'⟩
    dsimp only at hl' hu' hp'
    have he : l⁻¹ * l' = (l⁻¹ * p) * u'⁻¹ := by
      rw [hp']; simp [mul_assoc]
    have h1 : l⁻¹ * l' = 1 := by
      apply levi_unip_eq_one (S := S)
      · exact levi_mul (levi_symm hl) hl'
      · rw [he]; exact unip_mul hu (unip_inv hu')
    have h2 : l = l' := inv_mul_eq_one.mp h1
    refine Prod.ext h2.symm ?_
    show u' = l⁻¹ * p
    rw [hp', ← h2]
    simp
  · intro k V _ _ _ F S S'
    let u : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (gr S S' LinearMap.id) (gr S' S LinearMap.id)
      (by rw [gr_comp S' S S' pres_id pres_id, LinearMap.id_comp, gr_id])
      (by rw [gr_comp S S' S pres_id pres_id, LinearMap.id_comp, gr_id])
    have hI : ∀ m x, u (S.proj m x) = S'.proj m (u x) := by
      intro m x
      show gr S S' LinearMap.id (S.proj m x) = S'.proj m (gr S S' LinearMap.id x)
      rw [gr_proj, proj_gr]
    have hIs : ∀ m y, u.symm (S'.proj m y) = S.proj m (u.symm y) := by
      intro m y
      apply u.injective
      rw [hI, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hu : InUnipotent F u := by
      refine ⟨parab_of_pres (gr_pres S S' pres_id) (gr_pres S' S pres_id), fun n x hx => ?_⟩
      exact gr_sub_mem S S' pres_id hx
    refine ⟨u, ⟨hu, fun m => by ext x; exact hI m x, fun t => ?_⟩, ?_⟩
    · ext x
      apply ext_proj S'
      intro m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [proj_cochar, ← hI, proj_cochar, map_smul, hI, LinearEquiv.apply_symm_apply]
    · rintro v ⟨hv, hvI, _⟩
      have hvI' : ∀ m x, v (S.proj m x) = S'.proj m (v x) := fun m x => by
        simpa using LinearMap.congr_fun (hvI m) x
      have h1 : u⁻¹ * v = 1 := by
        apply levi_unip_eq_one (S := S)
        · apply levi_of_apply
          intro m x
          simp only [LinearEquiv.mul_apply, LinearEquiv.coe_inv]
          rw [hvI', hIs]
        · exact unip_mul (unip_inv hu) hv
      exact (inv_mul_eq_one.mp h1).symm
