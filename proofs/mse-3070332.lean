import OMAStatements.S_mse_3070332

namespace Gap
open DihedralGroup
abbrev D := DihedralGroup 8
abbrev B := ZMod 2
def parity : D → B
  | .r i | .sr i => i.val
lemma pmul : ∀ x y : D, parity (x*y) = parity x + parity y := by decide
lemma pinv : ∀ x : D, parity x⁻¹ = parity x := by decide

def sig (b : B) : D := if b = 0 then 1 else r 4
lemma sigadd : ∀ x y : B, sig (x+y) = sig x * sig y := by decide
lemma siginj : Function.Injective sig := by decide
lemma sigcen : ∀ (x : D) (b : B), x * sig b * x⁻¹ = sig b := by decide
lemma siginv : ∀ b : B, (sig b)⁻¹ = sig b := by decide
lemma dbl : ∀ b : B, b+b=0 := by decide

def mark (x y : D) : B := if (x*y)^2 = 1 then 0 else 1
lemma calc4 : ∀ x y : D, parity x = parity y → (x*y)^2 = sig (mark x y) := by decide
lemma marksym : ∀ x y : D, parity x = parity y → mark x y = mark y x := by decide

structure E (A : Type*) where
  f : A → D
  t : A
  h : ∀ i j, parity (f i) = parity (f j)
variable {A : Type*}
lemma ee {x y : E A} (hf : ∀ i, x.f i = y.f i) (ht : x.t = y.t) : x=y := by
  cases x; cases y; congr; exact funext hf
variable [AddCommGroup A]
instance : Group (E A) where
  one := ⟨fun _ => 1, 0, by simp⟩
  mul x y := ⟨fun i => x.f i * y.f (i+x.t), x.t+y.t, by
    intro i j; simp only [pmul]; rw [x.h i j, y.h (i+x.t) (j+x.t)]⟩
  inv x := ⟨fun i => (x.f (i-x.t))⁻¹,-x.t, fun _ _ => (pinv _).trans ((x.h _ _).trans (pinv _).symm)⟩
  mul_assoc x y z := ee (by intro i; change (x.f i*y.f (i+x.t))*z.f (i+(x.t+y.t))=x.f i*(y.f (i+x.t)*z.f ((i+x.t)+y.t)); rw [mul_assoc, add_assoc]) (add_assoc ..)
  one_mul x := ee (by intro i; change 1 * x.f (i+0) = _; simp) (zero_add _)
  mul_one x := ee (by intro i; change x.f i * 1 = _; simp) (add_zero _)
  inv_mul_cancel x := ee (by intro i; change (x.f (i-x.t))⁻¹*x.f (i+ -x.t)=1; simp [sub_eq_add_neg]) (neg_add_cancel _)
instance [Finite A] : Finite (E A) := Finite.of_injective (fun x : E A => (x.f,x.t)) (by
  intro x y h; cases Prod.mk.inj h; apply ee <;> simp_all)
lemma sqt (x : E A) : (x^2).t=x.t+x.t := by rw [pow_two]; rfl
lemma sqf (x : E A) (i : A) : (x^2).f i=x.f i*x.f (i+x.t) := by rw [pow_two]; rfl
variable [Fintype A]
def K (A : Type*) [AddCommGroup A] [Fintype A] : Subgroup (E A) where
  carrier := {x | x.t=0 ∧ ∃ b : A → B, (∑ i, b i) = 0 ∧ ∀ i, x.f i = sig (b i)}
  one_mem' := ⟨rfl,fun _ => 0,by simp,fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨hx,b,hb,fb⟩ ⟨hy,c,hc,fc⟩
    exact ⟨show x.t+y.t=0 by simp [hx,hy], fun i => b i+c i, by simp [Finset.sum_add_distrib,hb,hc], fun i => show x.f i * y.f (i+x.t) = _ by simp [hx,fb,fc,sigadd]⟩
  inv_mem' := by
    rintro x ⟨hx,b,hb,fb⟩
    exact ⟨show -x.t = 0 by simp [hx],b,hb,fun i => show (x.f (i-x.t))⁻¹ = _ by simp [hx,fb,siginv]⟩
instance : (K A).Normal where
  conj_mem := by
    rintro x ⟨hx,b,hb,fb⟩ g
    refine ⟨show g.t+x.t+ -g.t=0 by simp [hx],fun i => b (i+g.t), ?_,?_⟩
    · exact (Equiv.sum_comp (Equiv.addRight g.t) b).trans hb
    · intro i
      change g.f i * x.f (i+g.t) * (g.f ((i+(g.t+x.t))-g.t))⁻¹ = _
      simp [hx,fb,sigcen]
lemma good (dd : ∀ i : A, i+i=0) (x : E A) (hx : x.t ≠ 0) : x^4 ∈ K A := by
  rw [show 4=2*2 by decide,pow_mul]
  let b := fun i => mark (x.f i) (x.f (i+x.t))
  have swap (i : A) : b (i+x.t) = b i := by simp only [b,add_assoc,dd,add_zero]; exact marksym _ _ (x.h ..)
  refine ⟨by simp [sqt,dd],b,?_,?_⟩
  · apply Finset.sum_involution (fun i _ => i+x.t)
    · intro i hi; rw [swap,dbl]
    · intro i hi _ hh; exact hx (by simpa using hh)
    · simp
    · intro i hi; simp [add_assoc,dd]
  · intro i; simp only [sqf,sqt,dd,add_zero]; rw [← pow_two]; exact calc4 _ _ (x.h ..)
lemma failing : ∃ x : E A, x^4 ∉ K A := by
  classical
  let f : A → D := fun i => if i=0 then r 1 else sr 1
  have pf (i : A) : parity (f i) = 1 := by dsimp [f]; split <;> decide
  let x : E A := ⟨f,0,fun i j => (pf i).trans (pf j).symm⟩
  refine ⟨x,?_⟩
  rintro ⟨_,b,hb,fb⟩
  have hb' (i : A) : b i = (if i=0 then 1 else 0) := by
    apply siginj
    rw [← fb,show 4=2*2 by decide,pow_mul,sqf,sqf,sqf,sqt]
    change (f i * f (i+0)) * (f (i+(0+0))*f (i+(0+0)+0)) = _
    simp only [add_zero,f]; split <;> decide
  simp [hb'] at hb

abbrev word : FreeGroup (Fin 1) := (FreeGroup.of 0)^4
lemma wval {G : Type*} [Group G] (a : Fin 1 → G) : FreeGroup.lift a word = (a 0)^4 := by simp [word]
lemma gap_bound {G : Type} {H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] (p : G →* H) (hs : Function.Surjective p)
    (hgood : ∀ g, p g ≠ 1 → g^4=1) (ε : ℝ) (hε : 1 < ε * Fintype.card H) :
    1-ε < OMA.S_mse_3070332.lawProb word G := by
  classical
  let k := Fintype.card p.ker
  have hk : 0 < k := Fintype.card_pos
  have hindex : p.ker.index = Nat.card H := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hs).toEquiv
  have htotal : k * Fintype.card H = Fintype.card G := by
    simpa [hindex, Nat.card_eq_fintype_card,k] using p.ker.card_mul_index
  let s := Finset.univ.filter (fun a : Fin 1 → G => FreeGroup.lift a word = 1)
  let t := Finset.univ.filter (fun a : Fin 1 → G => ¬ FreeGroup.lift a word = 1)
  have htotal' : s.card + t.card = Fintype.card G := by
    simpa [s,t,Fintype.card_fun] using (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a : Fin 1 → G => FreeGroup.lift a word = 1))
  have hbad : t.card ≤ k := by
    rw [← Fintype.card_coe]; apply Fintype.card_le_of_injective (fun a : t => (⟨a.val 0, by
      by_contra hn
      have := hgood (a.val 0) hn
      exact (Finset.mem_filter.mp a.property).2 (by simpa only [wval] using this)⟩ : p.ker))
    intro a b eq
    apply Subtype.ext; funext i; fin_cases i; exact congrArg Subtype.val eq
  have hcard : Nat.card {a : Fin 1 → G // FreeGroup.lift a word = 1} = s.card := by
    rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact { toFun := fun a => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.2⟩⟩
            invFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  unfold OMA.S_mse_3070332.lawProb
  rw [hcard, pow_one, lt_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := G))]
  have hsize : (k : ℝ) * Fintype.card H = Fintype.card G := by exact_mod_cast htotal
  have hsum : (s.card : ℝ) + t.card = Fintype.card G := by exact_mod_cast htotal'
  have hb' : (t.card : ℝ) ≤ k := by exact_mod_cast hbad
  have hpos : (0:ℝ)<k := by exact_mod_cast hk
  nlinarith [mul_lt_mul_of_pos_left hε hpos, congrArg (fun v : ℝ => ε * v) hsize]

def shiftHom : E A →* Multiplicative A where
  toFun x := Multiplicative.ofAdd x.t
  map_one' := rfl
  map_mul' _ _ := rfl

def qshift : E A ⧸ K A →* Multiplicative A := QuotientGroup.lift _ shiftHom (fun _ hx => hx.1)
lemma qsurj : Function.Surjective (qshift (A := A)) := by
  intro y; exact ⟨QuotientGroup.mk' _ (⟨fun _ => 1,y.toAdd,fun _ _ => rfl⟩ : E A),rfl⟩
lemma qgood (dd : ∀ i : A, i+i=0) (g : E A ⧸ K A) : qshift g ≠ 1 → g^4=1 := by
  induction g using QuotientGroup.induction_on with
  | _ x =>
    intro hx
    change (QuotientGroup.mk' (K A) x)^4 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (good dd x hx)

lemma finish (ε : ℝ) (hε : 0 < ε) (h : ∀ (G : Type) [Group G] [Fintype G],
    OMA.S_mse_3070332.SatisfiesLaw word G ↔ 1 - ε < OMA.S_mse_3070332.lawProb word G) : False := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  let V := Fin k → B
  let G := E V ⧸ K V
  let _ : Fintype G := Fintype.ofFinite G
  have dd (v : V) : v+v=0 := by funext i; exact dbl _
  have hc : Fintype.card (Multiplicative V) = 2^k := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative V ≃ V)]
    simp [V,B]
  have hk' : 1 < ε * (Fintype.card (Multiplicative V) : ℝ) := by
    rw [mul_comm, ← div_lt_iff₀ hε]; apply hk.trans_le
    exact_mod_cast (show k ≤ Fintype.card (Multiplicative V) by rw [hc]; exact Nat.lt_two_pow_self.le)
  have hg := (h G).2 (gap_bound qshift qsurj (qgood dd) ε hk')
  obtain ⟨x,hx⟩ := failing (A := V)
  apply hx
  apply (QuotientGroup.eq_one_iff _).1
  change QuotientGroup.mk' (K V) (x^4) = 1
  rw [map_pow]; exact (wval (fun _ => QuotientGroup.mk' (K V) x)).symm.trans (hg _)
end Gap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3070332.main) := by
  intro h
  obtain ⟨ε,hε,hG⟩ := h 1 Gap.word
  exact Gap.finish ε hε hG