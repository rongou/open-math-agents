import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos425.erdos_425.parts.ii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos425.erdos_425.parts.ii.R1.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is by @MBimrose)
-- H1 is word for word the hypothesis H1 of reduction Erdos425.erdos_425.parts.ii.R4, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos425.erdos_425.parts.ii.R4.H1.lean (author @MBimrose)
section
namespace Erdos425.AuditoriaTernas
open Finset
abbrev Rep := ℕ × ℕ × ℕ
def Valida (A : Finset ℕ) (h : ℚ) (r : Rep) : Prop :=
  r.1 ∈ A ∧ r.2.1 ∈ A ∧ r.2.2 ∈ A ∧ r.1 < r.2.1 ∧
    r.2.2 ≠ r.1 ∧ r.2.2 ≠ r.2.1 ∧ (r.1 : ℚ) * r.2.1 = h * r.2.2
theorem unica_color {A : Finset ℕ} (hA : RProductsDistinct 3 A) {h : ℚ}
    {r s : Rep} (hr : Valida A h r) (hs : Valida A h s) (rojo : ℕ → Prop)
    (hrc : rojo r.1 ∧ rojo r.2.1 ∧ ¬rojo r.2.2)
    (hsc : rojo s.1 ∧ rojo s.2.1 ∧ ¬rojo s.2.2) : r = s := by
  rcases r with ⟨a,c,b⟩
  rcases s with ⟨e,g,d⟩
  rcases hr with ⟨ha,hc,hb,hac,hba,hbc,hprod⟩
  rcases hs with ⟨he,hg,hd,heg,hde,hdg,hprod'⟩
  change a < c at hac
  change e < g at heg
  change (a : ℚ)*c = h*b at hprod
  change (e : ℚ)*g = h*d at hprod'
  change rojo a ∧ rojo c ∧ ¬rojo b at hrc
  change rojo e ∧ rojo g ∧ ¬rojo d at hsc
  have hda : d ≠ a := fun h => hsc.2.2 (h ▸ hrc.1)
  have hdc : d ≠ c := fun h => hsc.2.2 (h ▸ hrc.2.1)
  have hbe : b ≠ e := fun h => hrc.2.2 (h ▸ hsc.1)
  have hbg : b ≠ g := fun h => hrc.2.2 (h ▸ hsc.2.1)
  have cruz : d*(a*c) = b*(e*g) := by
    have eq : (d : ℚ)*((a : ℚ)*c) = b*((e : ℚ)*g) := by rw [hprod,hprod']; ring
    exact_mod_cast eq
  have eq : insert d ({a,c} : Finset ℕ) = insert b {e,g} := hA
    (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hd (And.intro ha hc))
    (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hb (And.intro he hg))
    (by simp [hda,hdc,hac.ne]) (by simp [hbe,hbg,heg.ne])
    (by simpa [hda,hdc,hac.ne,hbe,hbg,heg.ne] using cruz)
  have db : d=b := by
    have mem : d ∈ insert b ({e,g} : Finset ℕ) := eq ▸ mem_insert_self _ _
    simpa [hde,hdg] using mem
  subst d
  have pair := congrArg (fun Z : Finset ℕ => Z.erase b) eq
  simp [hda,hdc,hbe,hbg] at pair
  have ae : a ∈ ({e,g} : Finset ℕ) := pair ▸ mem_insert_self _ _
  have ce : c ∈ ({e,g} : Finset ℕ) := pair ▸ (by simp)
  simp only [mem_insert,mem_singleton] at ae ce
  obtain ⟨rfl,rfl⟩ : a=e ∧ c=g := by omega
  rfl
noncomputable def peso (y n : ℕ) : ℚ :=
  (1/2 : ℚ)^((n.primeFactors.filter (· ≤ y)).card)
theorem peso_primo {p y m : ℕ} (hp : p.Prime) (hle : p ≤ y) (hm : m ≠ 0)
    (hnd : ¬p ∣ m) : peso y m = 2 * peso y (p*m) := by
  unfold peso
  have hno : p ∉ m.primeFactors := fun h => hnd (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul hp.ne_zero hm,hp.primeFactors]
  simp [filter_insert,hle,hno,pow_succ]
  ring
theorem traslado_inyectivo {p : ℕ} : Set.InjOn (fun x : ℕ => x/p) {x | p ∣ x} := by
  intro a ha b hb he
  calc
    a = a/p*p := (Nat.div_mul_cancel ha).symm
    _ = b/p*p := congrArg (·*p) he
    _ = b := Nat.div_mul_cancel hb
def Reparto (m P S x v : ℕ) : Prop := x*v=m ∧ P ∣ x ∧ x ∣ P*S
theorem traslado_suave_derecha {p x v m P S : ℕ} (h : Reparto m P S x v)
    (hx : p ∣ x) (hc : Nat.Coprime P p) : Reparto m P S (x/p) (p*v) := by
  rcases h with ⟨eq,base,lim⟩
  refine ⟨by rwa [← Nat.mul_assoc,Nat.div_mul_cancel hx],?_,?_⟩
  · apply hc.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' hx]
  · exact (Nat.div_dvd_of_dvd hx).trans lim
theorem traslado_suave_izquierda {p x v m P S : ℕ} (h : Reparto m P S x v)
    (hv : p ∣ v) (hp : p ∣ S) (hc : Nat.Coprime p x) :
    Reparto m P S (p*x) (v/p) := by
  rcases h with ⟨eq,base,lim⟩
  refine ⟨?_,base.trans (dvd_mul_left x p),hc.mul_dvd_of_dvd_of_dvd (hp.trans (dvd_mul_left S P)) lim⟩
  calc
    (p*x)*(v/p) = x*((v/p)*p) := by ring
    _ = m := by rwa [Nat.div_mul_cancel hv]
def suave (y m : ℕ) : ℕ := (m.primeFactors.filter (· ≤ y)).prod id
def Grupo (A : Set ℕ) (P : ℕ → ℕ) (y x v : ℕ) : Prop :=
  ∃ m ∈ A, Reparto m (P m) (suave y m) x v
theorem grupo_derecha {p x v y : ℕ} {A : Set ℕ} {P : ℕ → ℕ}
    (primos : ∀ m ∈ A, (P m).Prime ∧ y < P m)
    (arista : Grupo A P y x v) (hp : p.Prime) (hy : p ≤ y) (hx : p ∣ x) :
    Grupo A P y (x/p) (p*v) := by
  rcases arista with ⟨m,hm,h⟩
  have noDivide : ¬p ∣ P m := fun d =>
    ((lt_of_le_of_lt hy (primos m hm).2).ne) ((Nat.prime_dvd_prime_iff_eq hp (primos m hm).1).mp d)
  exact ⟨m,hm,traslado_suave_derecha h hx (hp.coprime_iff_not_dvd.mpr noDivide).symm⟩
theorem grupo_izquierda {p x v y : ℕ} {A : Set ℕ} {P : ℕ → ℕ}
    (libres : ∀ m ∈ A, Squarefree m) (arista : Grupo A P y x v)
    (hp : p.Prime) (hy : p ≤ y) (hv : p ∣ v) : Grupo A P y (p*x) (v/p) := by
  rcases arista with ⟨m,hm,h⟩
  have dvdm : p ∣ m := by rw [← h.1]; exact hv.trans (dvd_mul_left v x)
  have mem : p ∈ m.primeFactors.filter (· ≤ y) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvdm,(libres m hm).ne_zero⟩,hy⟩
  have dvdS : p ∣ suave y m := dvd_prod_of_mem id mem
  have sq : Squarefree (x*v) := by rw [h.1]; exact libres m hm
  have ndiv : ¬p ∣ x := fun hx => hp.ne_one (Nat.isUnit_iff.mp (sq p (mul_dvd_mul hx hv)))
  exact ⟨m,hm,traslado_suave_izquierda h hv dvdS (hp.coprime_iff_not_dvd.mpr ndiv)⟩
theorem peso_trasladado {p x y : ℕ} (hp : p.Prime) (hy : p ≤ y) (hx : p ∣ x)
    (hx₀ : x/p ≠ 0) (hlibre : ¬p ∣ x/p) : peso y (x/p) = 2*peso y x := by
  simpa [Nat.mul_div_cancel' hx] using peso_primo hp hy hx₀ hlibre
theorem peso_libre_de_cuadrados {p x y : ℕ} (hp : p.Prime) (hy : p ≤ y)
    (hx : p ∣ x) (sq : Squarefree x) : peso y (x/p) = 2*peso y x := by
  have eq : p*(x/p)=x := Nat.mul_div_cancel' hx
  have sq' : Squarefree (p*(x/p)) := by rw [eq]; exact sq
  apply peso_trasladado hp hy hx sq'.of_mul_right.ne_zero
  exact fun h => hp.ne_one (Nat.isUnit_iff.mp (sq' p (Nat.mul_dvd_mul_left p h)))
theorem masa_traslado {p y : ℕ} (hp : p.Prime) (hy : p ≤ y) (brazos destino : Finset ℕ)
    (divide : ∀ x ∈ brazos, p ∣ x) (libres : ∀ x ∈ brazos, Squarefree x)
    (imagen : ∀ x ∈ brazos, x/p ∈ destino) :
    2*(∑ x ∈ brazos, peso y x) ≤ ∑ x ∈ destino, peso y x := calc
  _ = ∑ x ∈ brazos, peso y (x/p) := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => (peso_libre_de_cuadrados hp hy (divide x hx) (libres x hx)).symm
  _ = ∑ t ∈ brazos.image (·/p), peso y t := by
    rw [sum_image]
    exact fun a ha b hb eq => traslado_inyectivo (divide a ha) (divide b hb) eq
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg
    (by intro t ht; obtain ⟨z,hz,rfl⟩ := mem_image.mp ht; exact imagen z hz)
    (fun i _ _ => by unfold peso; positivity)
theorem probabilidad_traslado {A A' M γ f v p H : ℝ}
    (hA : 0 < A) (hv : 0 < v) (hp : 0 < p) (hH : 0 < H)
    (hM : 2*M ≤ A') (bajo : (γ*f/v)/H ≤ A)
    (alto : A' ≤ H*(γ*(f/2)/(p*v))) : M/A ≤ H^2/(4*p) := by
  apply (div_le_div_iff₀ hA (by positivity)).mpr
  calc
    M*(4*p) = (2*M)*(2*p) := by ring
    _ ≤ (H*(γ*(f/2)/(p*v)))*(2*p) :=
      mul_le_mul_of_nonneg_right (hM.trans alto) (by positivity)
    _ = H*(γ*f/v) := by field_simp
    _ ≤ H*(A*H) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mp bajo) hH.le
    _ = H^2*A := by ring
theorem presupuesto {X : ℕ → ℝ} (J : ℕ)
    (positivo : ∀ i ≤ J, 0 < X i)
    (mitad : ∀ i < J, 2*X (i+1) ≤ X i) :
    ∑ i ∈ range J, (1/X i) ≤ 1/X J - 1/X 0 := by
  induction J with
  | zero => simp
  | succ j ih =>
    have h₁ := positivo j (by omega)
    have h₂ := positivo (j+1) (by omega)
    have paso : 1/X j ≤ 1/X (j+1) - 1/X j := by
      have : 2/X j ≤ 1/X (j+1) := (div_le_div_iff₀ h₁ h₂).mpr (by simpa using mitad j (by omega))
      rw [show (2 : ℝ) = 1+1 by norm_num,add_div] at this
      linarith
    rw [sum_range_succ]
    linarith [ih (fun i hi => positivo i (by omega)) (fun i hi => mitad i (by omega))]
theorem terminacion {X : ℕ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (baja : ∀ i, T ≤ X i → X (i+1) ≤ X i - 1) : ∃ J, X J < T := by
  by_contra! h
  have bound (i : ℕ) : X i + i ≤ X 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [baja i (h i)]
  obtain ⟨i,hi⟩ := exists_nat_gt (X 0)
  linarith [bound i,h i]
end Erdos425.AuditoriaTernas
end
section
namespace Erdos425.AuditoriaTernas.MediaEuler
open Finset
theorem log_sobre_e {t : ℝ} (ht : 0<t) : Real.log t ≤ t/Real.exp 1 := by
  have p := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
  rw [Real.log_div ht.ne' (Real.exp_pos _).ne',Real.log_exp] at p
  linarith
theorem log_hasta_raiz {x : ℝ} (hx : 0<x) : Real.log x≤Real.sqrt x := by
  have h := (le_div_iff₀ (Real.exp_pos 1)).mp (log_sobre_e (Real.sqrt_pos.mpr hx))
  have dos : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    _ = Real.log (Real.sqrt x)*2 := by rw [Real.log_sqrt hx.le]; ring
    _ ≤ _ := by
      by_cases hs : 0≤Real.log (Real.sqrt x)
      · exact (mul_le_mul_of_nonneg_left dos hs).trans h
      · linarith [Real.sqrt_nonneg x]
theorem corte {U n : ℝ} (hU : 0<U) (hn : 0<n) :
    (n^2≤U → Real.log U≤U/n) ∧ (U≤n^2 → Real.log U≤2*Real.log n) := by
  constructor
  · intro h
    have ns : n≤Real.sqrt U := by nlinarith [Real.sq_sqrt hU.le,Real.sqrt_nonneg U]
    apply (le_div_iff₀ hn).mpr
    calc
      _ ≤ Real.sqrt U*n := mul_le_mul_of_nonneg_right (log_hasta_raiz hU) hn.le
      _ ≤ Real.sqrt U*Real.sqrt U := mul_le_mul_of_nonneg_left ns (Real.sqrt_nonneg U)
      _ = U := Real.mul_self_sqrt hU.le
  · intro h
    simpa [Real.log_pow] using Real.log_le_log hU h
theorem media_general (S : Finset ℕ) (F : ℕ → ℝ) {U K : ℝ}
    (hU : 1<U) (pos : ∀ n ∈ S, 0<n) (nn : ∀ n ∈ S, 0≤F n)
    (logaritmica : (∑ n ∈ S, F n * Real.log n) ≤ K*U*(∑ n ∈ S, F n/n)) :
    (∑ n ∈ S, F n) ≤ (K+1/Real.exp 1)*U/Real.log U*(∑ n ∈ S, F n/n) := by
  have h0 : 0<U := by linarith
  have hlog := Real.log_pos hU
  have termino (n) (hn : n ∈ S) :
      Real.log U*F n ≤ F n*Real.log n+(U/Real.exp 1)*(F n/n) := by
    have p : (0:ℝ)<n := by exact_mod_cast pos n hn
    have h := log_sobre_e (div_pos h0 p)
    rw [Real.log_div h0.ne' p.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h (nn n hn)
    calc
      _ = F n*Real.log n + (Real.log U-Real.log n)*F n := by ring
      _ ≤ F n*Real.log n+(U/n/Real.exp 1)*F n := add_le_add (le_refl _) h'
      _ = _ := by ring
  have sumas := sum_le_sum termino
  rw [←mul_sum,sum_add_distrib,←mul_sum] at sumas
  calc
    _ ≤ ((K+1/Real.exp 1)*U*(∑ n ∈ S,F n/n))/Real.log U := by
      apply (le_div_iff₀ hlog).mpr
      calc
        _ = Real.log U*(∑ n ∈ S,F n) := mul_comm _ _
        _ ≤ _ := sumas.trans (add_le_add logaritmica (le_refl _))
        _ = _ := by ring
    _ = _ := by ring
theorem log_por_primos (m : ℕ) (hm : m≠0) :
    Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*Real.log p := by
  have fac : (∏ p ∈ m.primeFactors, p^m.factorization p)=m := Nat.prod_factorization_pow_eq_self hm
  calc
    _ = Real.log (∏ p ∈ m.primeFactors, (p:ℝ)^m.factorization p) := by
      congr 1
      exact_mod_cast fac.symm
    _ = _ := by
      rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))]
      simp only [Real.log_pow]
theorem identidad_primaria (F : ℕ → ℝ) (mul : ∀ a b : ℕ, Nat.Coprime a b → F (a*b)=F a*F b)
    (m : ℕ) (hm : m≠0) :
    F m*Real.log m = ∑ p ∈ m.primeFactors,
      F (m/p^m.factorization p)*F (p^m.factorization p)*(m.factorization p:ℝ)*Real.log p := by
  rw [log_por_primos m hm,mul_sum]
  apply sum_congr rfl
  intro p hp
  have cp : Nat.Coprime (p^m.factorization p) (m/p^m.factorization p) :=
    (Nat.coprime_ordCompl (Nat.mem_primeFactors.mp hp).1 hm).pow_left _
  have fact := mul _ _ cp
  rw [Nat.ordProj_mul_ordCompl_eq_self m p] at fact
  rw [fact]
  ring
end Erdos425.AuditoriaTernas.MediaEuler
end
section
namespace Erdos425.AuditoriaTernas.AbsorcionEtapa
open Finset
def umbral (C : ℝ) : ℝ := max (205^4) (404*205^2*C)
private theorem raiz_cuarta {X : ℝ} (grande : (205:ℝ)^4 ≤ X) :
    ∃ u : ℝ, 205 ≤ u ∧ u^4=X ∧ Real.log X ≤ u := by
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) grande
  let u := Real.exp (Real.log X/4)
  have u0 : 0 < u := Real.exp_pos _
  have u4 : u^4=X := by
    dsimp [u]
    rw [←Real.exp_nat_mul]
    convert Real.exp_log hx using 2
    push_cast
    ring
  have ug : 205 ≤ u := by
    by_contra! h
    have hp : u^4 < (205:ℝ)^4 := by gcongr
    linarith
  have rt : (Real.sqrt u)^2=u := Real.sq_sqrt u0.le
  have r4 : 4 ≤ Real.sqrt u := by nlinarith [Real.sqrt_nonneg u]
  have dif := mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr r4)
  have lu := MediaEuler.log_hasta_raiz u0
  have lx : Real.log X=4*Real.log u := by rw [←u4,Real.log_pow]; norm_num
  exact ⟨u,ug,u4,by nlinarith⟩
theorem controles {C X : ℝ} (hC : 0 ≤ C) (escala : umbral C ≤ X) :
    2 ≤ 205*Real.log X ∧ 2*(205*Real.log X) ≤ X ∧
    2*C*(1+(⌈200*Real.log X⌉₊:ℝ))*(205*Real.log X)^2 ≤ X^2 ∧
    (⌈200*Real.log X⌉₊:ℝ)*(X^100)^2/(4*X^205) ≤ 1/X := by
  obtain ⟨u,ug,u4,lu⟩ := raiz_cuarta ((le_max_left _ _).trans escala)
  have cX : 404*205^2*C ≤ X := (le_max_right _ _).trans escala
  have u1 : 1 ≤ u := by linarith
  have u0 : 0 ≤ u := by linarith
  have x2 : 2 ≤ X := (show (2:ℝ) ≤ 205^4 by norm_num).trans ((le_max_left _ _).trans escala)
  have hx : 0 < X := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hlog
  have hi : X⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) x2
  have y2 : 2 ≤ 205*Real.log X := by linarith
  have k := Nat.ceil_lt_add_one (show 0 ≤ 200*Real.log X by linarith)
  have ku : 1+(⌈200*Real.log X⌉₊:ℝ) ≤ 202*u := by linarith
  have y0 : 0 ≤ 205*Real.log X := by linarith
  have yu : 205*Real.log X ≤ 205*u := by linarith
  have uX : u ≤ X := by rw [←u4]; simpa using pow_le_pow_right₀ u1 (by decide : 1 ≤ 4)
  have u3X : u^3 ≤ X := by rw [←u4]; exact pow_le_pow_right₀ u1 (by decide : 3 ≤ 4)
  refine ⟨y2, ?_, ?_, ?_⟩
  · have h1 : 205*u ≤ u^2 := by nlinarith [mul_nonneg u0 (sub_nonneg.mpr ug)]
    have h2 : 2 ≤ u^2 := by nlinarith [sq_nonneg (u-2)]
    calc
      _ ≤ 2*u^2 := by linarith
      _ ≤ u^2*u^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = X := by rw [←u4]; ring
  · calc
      _ ≤ 2*C*(202*u)*(205*u)^2 := by
        gcongr
      _ = (404*205^2*C)*u^3 := by ring
      _ ≤ X*X := mul_le_mul cX u3X (by positivity) hx.le
      _ = X^2 := by ring
  · have kX : (⌈200*Real.log X⌉₊:ℝ) ≤ 4*X^4 := by
      have h1 : 202*u ≤ u^2 := by nlinarith [mul_nonneg u0 (show 0≤u-202 by linarith)]
      have h2 : u^2 ≤ X := by rw [←u4]; exact pow_le_pow_right₀ u1 (by decide : 2 ≤ 4)
      have h3 : X ≤ X^4 := by simpa using pow_le_pow_right₀ (by linarith : 1≤X) (by decide : 1 ≤ 4)
      linarith
    apply (div_le_div_iff₀ (by positivity) hx).mpr
    calc
      _ = (⌈200*Real.log X⌉₊:ℝ)*X^201 := by ring
      _ ≤ (4*X^4)*X^201 := mul_le_mul_of_nonneg_right kX (by positivity)
      _ = _ := by ring
theorem masa {M X C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C) (h : umbral C ≤ X) :
    C*(1+(⌈200*Real.log X⌉₊:ℝ))*(M/X^2+M/X^5) ≤ M/(205*Real.log X)^2 := by
  obtain ⟨hy,_,pres,_⟩ := controles hc h
  have x1 : 1 ≤ X := (show (1:ℝ) ≤ 205^4 by norm_num).trans ((le_max_left _ _).trans h)
  have hx : 0 < X := by linarith
  have h5 : M/X^5 ≤ M/X^2 := div_le_div_of_nonneg_left hm (by positivity)
    (pow_le_pow_right₀ x1 (by decide : 2 ≤ 5))
  calc
    _ ≤ C*(1+(⌈200*Real.log X⌉₊:ℝ))*(M/X^2+M/X^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h5 _) (by positivity)
    _ = M*(2*C*(1+(⌈200*Real.log X⌉₊:ℝ)))/X^2 := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos (by linarith))).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left pres hm
theorem cuenta_primos {m : ℕ} (hm : 0 < m) (S : Finset ℕ) (sub : S ⊆ m.primeFactors)
    {Z : ℝ} (hz : 0<Z) (alto : ∀ p∈S, Z≤p) :
    (S.card:ℝ)*Real.log Z ≤ Real.log m := by
  have pos (p) (hp : p∈S) : 0 < p := (Nat.mem_primeFactors.mp (sub hp)).1.pos
  have pr : 0 < ∏ p∈S,p := prod_pos (fun p hp => pos p hp)
  have dvd := (prod_dvd_prod_of_subset S m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
  have le : (∏ p∈S,p) ≤ m := Nat.le_of_dvd hm dvd
  calc
    _ = ∑ _p∈S, Real.log Z := by simp
    _ ≤ ∑ p∈S, Real.log p := sum_le_sum (fun p hp => Real.log_le_log hz (alto p hp))
    _ = Real.log ((∏ p∈S,p : ℕ):ℝ) := by
      push_cast
      rw [Real.log_prod (fun p hp => by exact_mod_cast (pos p hp).ne')]
    _ ≤ _ := Real.log_le_log (by exact_mod_cast pr) (by exact_mod_cast le)
theorem momento_inicial {m : ℕ} (hm : 0 < m) {X L K E : ℝ} (hx : 0 < X) (hl : 0 < L)
    (tamano : Real.log m≤L) (hk : 2*L≤K)
    (listas : E ≤ ((m.primeFactors.filter (⌊Real.exp X⌋₊ < ·)).card:ℝ)/K) :
    E≤1/(2*X) := by
  let S := m.primeFactors.filter (⌊Real.exp X⌋₊ < ·)
  have a := cuenta_primos hm S (filter_subset _ _) (Real.exp_pos X)
    (fun p hp => (Nat.lt_of_floor_lt (mem_filter.mp hp).2).le)
  rw [Real.log_exp] at a
  apply listas.trans
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  change (S.card:ℝ)*(2*X) ≤ 1*K
  linarith
end Erdos425.AuditoriaTernas.AbsorcionEtapa
end
section
namespace Erdos425.AuditoriaTernas.Amortiguacion
open Finset
theorem recta (s : ℕ) : 8 - (s : ℝ) ≤ 128 * (1 / 2 : ℝ)^s := by
  by_cases hs : s < 8
  · interval_cases s <;> norm_num
  · have h : (8 : ℝ) ≤ s := by exact_mod_cast (by omega : 8 ≤ s)
    exact (sub_nonpos.mpr h).trans (by positivity)
theorem presupuesto {α : Type*} (D T : Finset α) (w : α → ℝ) (s : α → ℕ)
    (sub : D ⊆ T) (hw : ∀ x ∈ T, 0 ≤ w x)
    (distintas : 5 * (∑ x ∈ T, w x) ≤ 8 * ∑ x ∈ D, w x)
    (momento : (∑ x ∈ T, w x * (s x : ℝ)) ≤ 4 * ∑ x ∈ T, w x) :
    (∑ x ∈ T, w x) ≤ 128 * ∑ x ∈ D, w x * (1 / 2 : ℝ)^(s x) := by
  have gasto : (∑ x ∈ D, w x * (s x : ℝ)) ≤ ∑ x ∈ T, w x * (s x : ℝ) :=
    sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => mul_nonneg (hw x hx) (by positivity))
  have lineal : (∑ x ∈ D, (8*w x - w x*(s x : ℝ))) ≤
      ∑ x ∈ D, 128*(w x*(1 / 2 : ℝ)^(s x)) := by
    apply sum_le_sum
    intro x hx
    nlinarith only [mul_le_mul_of_nonneg_left (recta (s x)) (hw x (sub hx))]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at lineal
  linarith
theorem cancelar_fibra (m s y t : ℕ) (caminos : m ≤ 2^(s+y)) (hy : y ≤ t) :
    (m : ℝ) / (2 : ℝ)^s / (2 : ℝ)^t ≤ 1 / (2 : ℝ)^(t-y) := by
  have hm : (m : ℝ) ≤ (2 : ℝ)^s * (2 : ℝ)^y := by
    rw [← pow_add]
    exact_mod_cast caminos
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((2 : ℝ)^s * 2^y) * 2^(t-y) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, show y+(t-y)=t by omega, one_mul]
theorem coincidencia_banda (N u v x w : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hcop : Nat.Coprime u v) (banda : N < 2*(u*v))
    (tope : x*v ≤ N) (eq : x*v = u*w) : x = u ∧ w = v := by
  have du : u ∣ x*v := ⟨w, eq⟩
  have dv : v ∣ x*v := ⟨x, Nat.mul_comm _ _⟩
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd du dv
  have bpos : 0 < u*v := Nat.mul_pos hu hv
  have mpos : 0 < x*v := Nat.mul_pos hx hv
  have hk1 : k = 1 := by
    by_contra hn
    have hk0 : k ≠ 0 := by rintro rfl; simp_all
    have hk2 : 2 ≤ k := by omega
    have contra := Nat.mul_le_mul_left (u*v) hk2
    omega
  rw [hk1, Nat.mul_one] at hk
  constructor
  · exact Nat.eq_of_mul_eq_mul_right hv hk
  · exact Nat.eq_of_mul_eq_mul_left hu (eq.symm.trans hk)
theorem masa_sin_retrocesos {A B a b : ℝ} (hA : 8 ≤ A) (hB : 8 ≤ B)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    49*(A*B) ≤ 64*((A-a)*(B-b)) := by
  have p : 7*A ≤ 8*(A-a) := by linarith
  have q : 7*B ≤ 8*(B-b) := by linarith
  nlinarith only [mul_le_mul p q (by linarith : 0 ≤ 7*B) (by linarith : 0 ≤ 8*(A-a))]
theorem quitar_maximo {α : Type*} [DecidableEq α] (T : Finset α)
    (z : α) (hz : z ∈ T) (w s : α → ℝ)
    (hw : ∀ x ∈ T, 0 ≤ w x) (maximo : ∀ x ∈ T, s x ≤ s z) :
    (∑ x ∈ T.erase z, w x*s x) * (∑ x ∈ T, w x) ≤
      (∑ x ∈ T, w x*s x) * (∑ x ∈ T.erase z, w x) := by
  have h : (∑ x ∈ T.erase z, w x*s x) ≤ (∑ x ∈ T.erase z, w x) * s z := by
    rw [sum_mul]
    apply sum_le_sum
    intro x hx
    have ht := mem_of_mem_erase hx
    exact mul_le_mul_of_nonneg_left (maximo x ht) (hw x ht)
  have p := sum_erase_add T w hz
  have q := sum_erase_add T (fun x => w x*s x) hz
  rw [← p, ← q]
  nlinarith only [mul_nonneg (hw z hz) (sub_nonneg.mpr h)]
theorem momento_producto {α β : Type*} (U : Finset α) (V : Finset β)
    (f S : α → ℝ) (g T : β → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, f x*g y*(S x+T y)) =
      (∑ x ∈ U, f x*S x)*(∑ y ∈ V, g y) +
      (∑ x ∈ U, f x)*(∑ y ∈ V, g y*T y) := by
  have h (x : α) : (∑ y ∈ V, f x*g y*(S x+T y)) =
      f x*S x*(∑ y ∈ V, g y) + f x*(∑ y ∈ V, g y*T y) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_mul, sum_mul]
theorem condicionar_dos_brazos {L M l m U V u v : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (izq : u*L ≤ U*l) (der : v*M ≤ V*m)
    (original : U*M + L*V ≤ 4*(L*M)) : u*m + l*v ≤ 4*(l*m) := by
  have comparacion : (u*m+l*v)*(L*M) ≤ 4*(l*m)*(L*M) := by
    calc
      _ = (u*L)*(m*M) + (v*M)*(l*L) := by ring
      _ ≤ (U*l)*(m*M) + (V*m)*(l*L) :=
        add_le_add (mul_le_mul_of_nonneg_right izq (mul_nonneg hm hM.le))
                   (mul_le_mul_of_nonneg_right der (mul_nonneg hl hL.le))
      _ = (U*M+L*V)*(l*m) := by ring
      _ ≤ (4*(L*M))*(l*m) := mul_le_mul_of_nonneg_right original (mul_nonneg hl hm)
      _ = _ := by ring
  exact le_of_not_gt (fun contra =>
    (not_lt_of_ge comparacion) (mul_lt_mul_of_pos_right contra (mul_pos hL hM)))
theorem recta_condicional (s : ℕ) : 6 - (s : ℝ) ≤ 32 * (1 / 2 : ℝ)^s := by
  by_cases hs : s < 6
  · interval_cases s <;> norm_num
  · have h : (6 : ℝ) ≤ s := by exact_mod_cast (by omega : 6 ≤ s)
    exact (sub_nonpos.mpr h).trans (by positivity)
theorem presupuesto_estructural {α : Type*} (D : Finset α) (w : α → ℝ) (s : α → ℕ)
    (M : ℝ) (hw : ∀ x ∈ D, 0 ≤ w x)
    (distintas : 49*M ≤ 64*∑ x ∈ D, w x)
    (momento : (∑ x ∈ D, w x*(s x : ℝ)) ≤ 4*∑ x ∈ D, w x) :
    49*M ≤ 1024*∑ x ∈ D, w x*(1/2 : ℝ)^(s x) := by
  have c : (∑ x ∈ D, (6*w x - w x*(s x : ℝ))) ≤
      ∑ x ∈ D, 32*(w x*(1/2 : ℝ)^(s x)) := by
    apply sum_le_sum
    intro x hx
    nlinarith only [mul_le_mul_of_nonneg_left (recta_condicional (s x)) (hw x hx)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at c
  linarith
theorem central_dos_vecindarios {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (u : α) (v : β) (hu : u ∈ U) (hv : v ∈ V)
    (f : α → ℝ) (g : β → ℝ) (s : α → ℕ) (t : β → ℕ)
    (hf : ∀ x ∈ U, 0 ≤ f x) (hg : ∀ y ∈ V, 0 ≤ g y)
    (fu : f u ≤ 1) (gv : g v ≤ 1)
    (gradoU : 8 ≤ ∑ x ∈ U, f x) (gradoV : 8 ≤ ∑ y ∈ V, g y)
    (maxU : ∀ x ∈ U, s x ≤ s u) (maxV : ∀ y ∈ V, t y ≤ t v)
    (esperanza : (∑ x ∈ U, ∑ y ∈ V, f x*g y*((s x : ℝ)+(t y : ℝ))) ≤
      4*((∑ x ∈ U, f x)*(∑ y ∈ V, g y))) :
    49*((∑ x ∈ U, f x)*(∑ y ∈ V, g y)) ≤
      1024*∑ x ∈ U.erase u, ∑ y ∈ V.erase v, f x*g y*(1/2 : ℝ)^(s x+t y) := by
  let I := U.erase u
  let J := V.erase v
  have hi : ∀ x ∈ I, 0 ≤ f x := fun x hx => hf x (mem_of_mem_erase hx)
  have hj : ∀ y ∈ J, 0 ≤ g y := fun y hy => hg y (mem_of_mem_erase hy)
  have restU : (∑ x ∈ U, f x) - f u = ∑ x ∈ I, f x := by
    have h := sum_erase_add U f hu
    dsimp [I]
    linarith
  have restV : (∑ y ∈ V, g y) - g v = ∑ y ∈ J, g y := by
    have h := sum_erase_add V g hv
    dsimp [J]
    linarith
  have carga := masa_sin_retrocesos gradoU gradoV fu gv
  rw [restU, restV] at carga
  have recU := quitar_maximo U u hu f (fun x => (s x : ℝ)) hf
    (fun x hx => by exact_mod_cast maxU x hx)
  have recV := quitar_maximo V v hv g (fun y => (t y : ℝ)) hg
    (fun y hy => by exact_mod_cast maxV y hy)
  rw [momento_producto] at esperanza
  have cond := condicionar_dos_brazos (by linarith : 0 < ∑ x ∈ U, f x)
    (by linarith : 0 < ∑ y ∈ V, g y) (sum_nonneg hi) (sum_nonneg hj)
    recU recV esperanza
  have m : (∑ z ∈ I ×ˢ J, f z.1 * g z.2) =
      (∑ x ∈ I, f x)*(∑ y ∈ J, g y) := by
    rw [sum_product, sum_mul]
    simp only [mul_sum]
  have cond' : (∑ z ∈ I ×ˢ J, (f z.1*g z.2)*((s z.1+t z.2 : ℕ) : ℝ)) ≤
      4*∑ z ∈ I ×ˢ J, f z.1*g z.2 := by
    rw [m, sum_product]
    simp only [Nat.cast_add]
    rw [momento_producto]
    exact cond
  have fin := presupuesto_estructural (I ×ˢ J) (fun z => f z.1*g z.2)
    (fun z => s z.1+t z.2) ((∑ x ∈ U, f x)*(∑ y ∈ V, g y))
    (fun z hz => mul_nonneg (hi _ (mem_product.mp hz).1) (hj _ (mem_product.mp hz).2))
    (by rw [m]; exact carga) cond'
  rw [sum_product] at fin
  exact fin
theorem grupo {α β γ : Type*} (C : Finset α) (H : Finset β) (R : β → Finset γ)
    (grado masa : α → ℝ) (fila : γ → ℝ) (B : β → ℝ)
    (central : ∀ e ∈ C, grado e ≤ 128 * masa e)
    (particion : (∑ e ∈ C, masa e) ≤ ∑ h ∈ H, ∑ r ∈ R h, fila r)
    (cuatro : ∀ h ∈ H, (R h).card ≤ 4)
    (cota : ∀ h ∈ H, ∀ r ∈ R h, fila r ≤ B h) (hb : ∀ h ∈ H, 0 ≤ B h) :
    (∑ e ∈ C, grado e) ≤ 512 * ∑ h ∈ H, B h := by
  have local_h (h : β) (hh : h ∈ H) : (∑ r ∈ R h, fila r) ≤ 4 * B h := by
    calc
      _ ≤ ∑ _r ∈ R h, B h := sum_le_sum (cota h hh)
      _ = ((R h).card : ℝ) * B h := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cuatro h hh) (hb h hh)
  have hc := sum_le_sum central
  have hr := sum_le_sum local_h
  rw [← mul_sum] at hc hr
  linarith
end Erdos425.AuditoriaTernas.Amortiguacion
end
section
namespace Erdos425.AuditoriaTernas.PesoCociente
open Finset
def Omega (Y n : ℕ) : ℕ := ∑ p ∈ range (Y+1), n.factorization p
def comunes (a b c : ℕ) := Nat.gcd a (Nat.gcd b c)
def hasta (Y n : ℕ) := n.primeFactors.filter (· ≤ Y)
def mayores (Y n : ℕ) := n.primeFactors.filter (Y < ·)
def chicos (Y a b c : ℕ) := (hasta Y (comunes a b c)).card
def grandes (Y a b c : ℕ) := (mayores Y (comunes a b c)).card
theorem suma_soporte (Y n : ℕ) :
    Omega Y n = ∑ p ∈ hasta Y n, n.factorization p := by
  symm
  apply sum_subset
  · intro p hp
    exact mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  · intro p hp fuera
    by_contra h
    exact fuera (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,
      by have := mem_range.mp hp; omega⟩)
theorem distintos_le_Omega (Y n : ℕ) : (hasta Y n).card ≤ Omega Y n := by
  rw [suma_soporte, show (hasta Y n).card = ∑ _p ∈ hasta Y n, (1:ℕ) by simp]
  apply sum_le_sum
  intro p hp
  have hn : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (mem_filter.mp hp).1
  omega
theorem Omega_libre (Y n : ℕ) (sq : Squarefree n) :
    Omega Y n = (hasta Y n).card := by
  apply le_antisymm _ (distintos_le_Omega _ _)
  rw [suma_soporte, show (hasta Y n).card = ∑ _p ∈ hasta Y n, (1:ℕ) by simp]
  exact sum_le_sum (fun p _ => sq.natFactorization_le_one p)
theorem Omega_producto {x w : ℕ} (Y : ℕ) (hx : x ≠ 0) (hw : w ≠ 0) :
    Omega Y (x*w) = Omega Y x + Omega Y w := by
  simp [Omega, Nat.factorization_mul hx hw, sum_add_distrib]
theorem Omega_mono {Y y : ℕ} (h : Y ≤ y) (n : ℕ) : Omega Y n ≤ Omega y n := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_range.mpr (by have := mem_range.mp hp; omega)
  · intro _ _ _
    omega
theorem peso_extremos (y x w : ℕ) (sx : Squarefree x) (sw : Squarefree w) :
    peso y x * peso y w = (1/2 : ℚ)^(Omega y (x*w)) := by
  rw [Omega_producto y sx.ne_zero sw.ne_zero, Omega_libre y x sx, Omega_libre y w sw,
    pow_add]
  rfl
private theorem comun_dvd_h {a b c h p : ℕ}
    (sa : Squarefree a) (sb : Squarefree b) (sc : Squarefree c)
    (hh : h ≠ 0) (etiquetas : a*c = h*b) (hp : p.Prime)
    (pa : p ∣ a) (pc : p ∣ c) : p ∣ h := by
  have eq := congrArg (fun z : ℕ => z.factorization p) etiquetas
  simp only [Nat.factorization_mul sa.ne_zero sc.ne_zero, Nat.factorization_mul hh sb.ne_zero,
    Finsupp.add_apply] at eq
  have ha := hp.factorization_pos_of_dvd sa.ne_zero pa
  have hc := hp.factorization_pos_of_dvd sc.ne_zero pc
  have hb := sb.natFactorization_le_one p
  exact Nat.dvd_of_factorization_pos (by omega)
theorem chicos_le_Omega {Y a b c h : ℕ}
    (sa : Squarefree a) (sb : Squarefree b) (sc : Squarefree c)
    (hh : h ≠ 0) (etiquetas : a*c=h*b) : chicos Y a b c ≤ Omega Y h := by
  apply le_trans (card_le_card (t := hasta Y h) ?_) (distintos_le_Omega Y h)
  intro p hp
  obtain ⟨pm, py⟩ := mem_filter.mp hp
  obtain ⟨pr, pd, _⟩ := Nat.mem_primeFactors.mp pm
  change p ∣ Nat.gcd a (Nat.gcd b c) at pd
  have ps := Nat.dvd_gcd_iff.mp pd
  have ps' := Nat.dvd_gcd_iff.mp ps.2
  exact mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hh).mpr
    ⟨pr, comun_dvd_h sa sb sc hh etiquetas pr ps.1 ps'.2⟩, py⟩
theorem cota_fila {α : Type*} (F : Finset α) (x w : α → ℕ) {Y y a b c h : ℕ}
    (cortes : Y ≤ y) (sa : Squarefree a) (sb : Squarefree b) (sc : Squarefree c)
    (hh : h ≠ 0) (etiquetas : a*c=h*b) (extremos : ∀ z ∈ F, x z*w z=h)
    (sx : ∀ z ∈ F, Squarefree (x z)) (sw : ∀ z ∈ F, Squarefree (w z))
    (cardinal : F.card ≤ 2^(grandes Y a b c + chicos Y a b c)) :
    (∑ z ∈ F, (peso y (x z) : ℝ)*(peso y (w z) : ℝ)*(1/2 : ℝ)^(grandes Y a b c)) ≤
      (1/2 : ℝ)^(Omega y h - Omega Y h) := by
  have peso_h (z : α) (hz : z ∈ F) :
      (peso y (x z) : ℝ)*(peso y (w z) : ℝ) = (1/2 : ℝ)^(Omega y h) := by
    have hq := peso_extremos y (x z) (w z) (sx z hz) (sw z hz)
    rw [extremos z hz] at hq
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
  have e := chicos_le_Omega (Y := Y) sa sb sc hh etiquetas
  have hc : F.card ≤ 2^(grandes Y a b c+Omega Y h) :=
    cardinal.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left e _))
  have bound := Amortiguacion.cancelar_fibra F.card (grandes Y a b c) (Omega Y h) (Omega y h)
    hc (Omega_mono cortes h)
  calc
    _ = ∑ _z ∈ F, (1/2 : ℝ)^(Omega y h)*(1/2 : ℝ)^(grandes Y a b c) := by
      exact sum_congr rfl fun z hz => by rw [peso_h z hz]
    _ = (F.card:ℝ)/2^(grandes Y a b c)/2^(Omega y h) := by
      simp [div_eq_mul_inv, inv_pow]; ring
    _ ≤ _ := by simpa [one_div, inv_pow] using bound
private theorem mem_mayores_gcd (Y a b p : ℕ) (ha : a ≠ 0) :
    p ∈ mayores Y (Nat.gcd a b) ↔ p.Prime ∧ p ∣ a ∧ p ∣ b ∧ Y < p := by
  have ng := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  simp only [mayores, mem_filter, Nat.mem_primeFactors_of_ne_zero ng, Nat.dvd_gcd_iff]
  tauto
theorem grandes_camino (Y x v u w : ℕ) (hx : x ≠ 0) (hv : v ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (cop : Nat.Coprime u v) :
    grandes Y (x*v) (u*v) (u*w) =
      (mayores Y (Nat.gcd x u)).card + (mayores Y (Nat.gcd v w)).card := by
  have incompat {p : ℕ} (hp : p.Prime) (pu : p ∣ u) (pv : p ∣ v) : False := by
    have h := Nat.dvd_gcd pu pv
    rw [show Nat.gcd u v = 1 from cop] at h
    exact hp.not_dvd_one h
  have sep : Disjoint (mayores Y (Nat.gcd x u)) (mayores Y (Nat.gcd v w)) := by
    apply disjoint_left.mpr
    intro p px pv
    have h₁ := (mem_mayores_gcd Y x u p hx).mp px
    have h₂ := (mem_mayores_gcd Y v w p hv).mp pv
    exact incompat h₁.1 h₁.2.2.1 h₂.2.1
  have eq : mayores Y (comunes (x*v) (u*v) (u*w)) =
      mayores Y (Nat.gcd x u) ∪ mayores Y (Nat.gcd v w) := by
    ext p
    rw [comunes, mem_mayores_gcd _ _ _ _ (Nat.mul_ne_zero hx hv),
      mem_union, mem_mayores_gcd _ _ _ _ hx, mem_mayores_gcd _ _ _ _ hv,
      Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hp, pa, ⟨pb, pc⟩, py⟩
      rcases hp.dvd_mul.mp pb with pu | pv
      · rcases hp.dvd_mul.mp pa with px | pv
        · exact Or.inl ⟨hp,px,pu,py⟩
        · exact (incompat hp pu pv).elim
      · rcases hp.dvd_mul.mp pc with pu | pw
        · exact (incompat hp pu pv).elim
        · exact Or.inr ⟨hp,pv,pw,py⟩
    · rintro (⟨hp,px,pu,py⟩ | ⟨hp,pv,pw,py⟩)
      · exact ⟨hp,dvd_mul_of_dvd_left px _,⟨dvd_mul_of_dvd_left pu _,
          dvd_mul_of_dvd_left pu _⟩,py⟩
      · exact ⟨hp,dvd_mul_of_dvd_right pv _,⟨dvd_mul_of_dvd_right pv _,
          dvd_mul_of_dvd_right pw _⟩,py⟩
  rw [grandes, eq, card_union_of_disjoint sep]
theorem maximo_brazo (Y x u : ℕ) (hx : x ≠ 0) (hu : u ≠ 0) :
    (mayores Y (Nat.gcd x u)).card ≤ (mayores Y (Nat.gcd u u)).card := by
  apply card_le_card
  intro p hp
  have m := (mem_mayores_gcd Y x u p hx).mp hp
  exact (mem_mayores_gcd Y u u p hu).mpr ⟨m.1,m.2.2.1,m.2.2.1,m.2.2.2⟩
end Erdos425.AuditoriaTernas.PesoCociente
end
section
namespace Erdos425.AuditoriaTernas
open Finset
theorem cobrar_fibras {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (r : α → β) (w : β → ℝ) (k : ℕ)
    (imagen : ∀ x ∈ S, r x ∈ T) (positiva : ∀ y ∈ T, 0 ≤ w y)
    (fibras : ∀ y ∈ T, (S.filter (fun x => r x = y)).card ≤ k) :
    ∑ x ∈ S, w (r x) ≤ (k:ℝ) * ∑ y ∈ T, w y := by
  rw [← sum_fiberwise_of_maps_to' imagen w, mul_sum]
  apply sum_le_sum
  intro y hy
  simpa only [sum_const, nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right (show ((S.filter (fun x => r x = y)).card : ℝ) ≤ k
      by exact_mod_cast fibras y hy) (positiva y hy)
end Erdos425.AuditoriaTernas
end
section
namespace Erdos425.AuditoriaTernas.PreimagenesEtapa
open Finset PesoCociente
abbrev Arista := ℕ × ℕ
def etiqueta (e : Arista) := e.1 * e.2
def franja (Z Y m : ℕ) := (hasta Y m).filter (Z < ·)
noncomputable def masa (y : ℕ) (e : Arista) : ℝ :=
  (peso y e.1 : ℝ) * (peso y e.2 : ℝ)
def Traslado (p : ℕ) (e t : Arista) : Prop :=
  ∃ a b : ℕ, (e = (p*a,b) ∧ t = (a,p*b)) ∨ (e = (a,p*b) ∧ t = (p*a,b))
theorem desde_izquierda {p u v : ℕ} (d : p ∣ u) :
    Traslado p (u,v) (u/p,p*v) :=
  ⟨u/p,v,Or.inl ⟨Prod.ext (Nat.mul_div_cancel' d).symm rfl,rfl⟩⟩
theorem desde_derecha {p u v : ℕ} (d : p ∣ v) :
    Traslado p (u,v) (p*u,v/p) :=
  ⟨u,v/p,Or.inr ⟨Prod.ext rfl (Nat.mul_div_cancel' d).symm,rfl⟩⟩
theorem etiqueta_igual {p : ℕ} {e t : Arista} (h : Traslado p e t) :
    etiqueta e = etiqueta t := by
  rcases h with ⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp [etiqueta,Nat.mul_assoc,Nat.mul_left_comm]
def origen (p : ℕ) (t : Arista) : Arista :=
  if p ∣ t.1 then (t.1/p,p*t.2) else (p*t.1,t.2/p)
theorem recuperar {p : ℕ} {e t : Arista} (libre : Squarefree (etiqueta e))
    (primo : p.Prime) (h : Traslado p e t) : origen p t = e := by
  rcases h with ⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · have sq : Squarefree (p*a) := libre.of_mul_left
    have no : ¬p ∣ a := fun d =>
      primo.ne_one (Nat.isUnit_iff.mp (sq p (Nat.mul_dvd_mul_left p d)))
    simp [origen,no,Nat.mul_div_cancel_left _ primo.pos]
  · simp [origen,Nat.mul_div_cancel_left _ primo.pos]
theorem masa_etiqueta (y : ℕ) {e : Arista} (h : Squarefree (etiqueta e)) :
    masa y e = (1/2 : ℝ)^(Omega y (etiqueta e)) := by
  have hq := peso_extremos y e.1 e.2 h.of_mul_left h.of_mul_right
  have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
  push_cast at hr
  exact hr
private theorem masa_nn (y : ℕ) (e : Arista) : 0 ≤ masa y e := by
  unfold masa peso
  positivity
def Toca (Z Y : ℕ) (T : Finset Arista) (e : Arista) : Prop :=
  ∃ t ∈ T, ∃ p ∈ franja Z Y (etiqueta e), Traslado p e t
noncomputable def marcas (G T : Finset Arista) (Z Y : ℕ) : Finset Arista := by
  classical exact G.filter (Toca Z Y T)
theorem masa_preimagenes (G T : Finset Arista) (Z Y y k : ℕ)
    (libre : ∀ e ∈ G, Squarefree (etiqueta e))
    (corte : ∀ e ∈ G, (hasta Y (etiqueta e)).card ≤ k) :
    ∑ e ∈ marcas G T Z Y, masa y e ≤ (k:ℝ) * ∑ t ∈ T, masa y t := by
  classical
  let S := marcas G T Z Y
  let r : Arista → Arista := fun e => if h : Toca Z Y T e then h.choose else (0,0)
  have datos {e : Arista} (he : e ∈ S) : e ∈ G ∧ Toca Z Y T e := mem_filter.mp he
  have mapa {e : Arista} (he : e ∈ S) :
      r e ∈ T ∧ ∃ p ∈ franja Z Y (etiqueta e), Traslado p e (r e) := by
    have h := (datos he).2
    simpa only [r,dif_pos h] using h.choose_spec
  have peso_igual {e : Arista} (he : e ∈ S) : masa y e = masa y (r e) := by
    obtain ⟨p,_,mov⟩ := (mapa he).2
    have sq := libre e (datos he).1
    have igual := etiqueta_igual mov
    have sq' : Squarefree (etiqueta (r e)) := igual ▸ sq
    rw [masa_etiqueta y sq,masa_etiqueta y sq',igual]
  change (∑ e ∈ S, masa y e) ≤ _
  rw [sum_congr rfl (fun e he => peso_igual he)]
  apply cobrar_fibras S T r (masa y) k (fun e he => (mapa he).1) (fun t _ => masa_nn y t)
  intro t ht
  let F := S.filter (fun e => r e = t)
  change F.card ≤ k
  by_cases hn : F.Nonempty
  · obtain ⟨e₀,he₀⟩ := hn
    obtain ⟨hs₀,eq₀⟩ := mem_filter.mp he₀
    obtain ⟨q,_,mov₀⟩ := (mapa hs₀).2
    have misma : etiqueta e₀ = etiqueta t := by simpa only [eq₀] using etiqueta_igual mov₀
    have sub : F ⊆ (franja Z Y (etiqueta t)).image (fun p => origen p t) := by
      intro e he
      obtain ⟨hs,eq⟩ := mem_filter.mp he
      obtain ⟨p,hp,mov⟩ := (mapa hs).2
      rw [eq] at mov
      have et := etiqueta_igual mov
      have primo := (Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      exact mem_image.mpr ⟨p,et ▸ hp,recuperar (libre e (datos hs).1) primo mov⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ (franja Z Y (etiqueta t)).card := card_image_le
      _ ≤ (hasta Y (etiqueta t)).card := card_le_card (filter_subset _ _)
      _ ≤ k := misma ▸ corte e₀ (datos hs₀).1
  · simp [not_nonempty_iff_eq_empty.mp hn]
theorem coste_union (G T B : Finset Arista) (Z Y y k : ℕ)
    (libre : ∀ e ∈ G, Squarefree (etiqueta e))
    (corte : ∀ e ∈ G, (hasta Y (etiqueta e)).card ≤ k) (destinos : T ⊆ B) :
    ∑ e ∈ B ∪ marcas G T Z Y, masa y e ≤ (1+(k:ℝ)) * ∑ e ∈ B, masa y e := by
  let S := marcas G T Z Y
  have nonneg : 0 ≤ ∑ e ∈ B ∩ S, masa y e := sum_nonneg fun e _ => masa_nn y e
  have masa_sub : (∑ e ∈ T, masa y e) ≤ ∑ e ∈ B, masa y e :=
    sum_le_sum_of_subset_of_nonneg destinos (fun e _ _ => masa_nn y e)
  calc
    _ ≤ (∑ e ∈ B, masa y e) + ∑ e ∈ S, masa y e :=
      (le_add_of_nonneg_right nonneg).trans_eq sum_union_inter
    _ ≤ (∑ e ∈ B, masa y e) + k * ∑ e ∈ B, masa y e :=
      add_le_add_right ((masa_preimagenes G T Z Y y k libre corte).trans
        (mul_le_mul_of_nonneg_left masa_sub (by positivity))) _
    _ = _ := by ring
end Erdos425.AuditoriaTernas.PreimagenesEtapa
end
section
namespace Erdos425.AuditoriaTernas.MarcasGrupos
open Finset PreimagenesEtapa
variable {ι : Type*}
structure Seleccion (ι : Type*) where
  directas : ι → Finset Arista
  candidatas : ι → Finset Arista
  altas : ι → Finset Arista
noncomputable def masaTotal (I : Finset ι) (y : ι → ℕ) (F : ι → Finset Arista) : ℝ :=
  ∑ g ∈ I, ∑ e ∈ F g, masa (y g) e
structure Valida (I : Finset ι) (P : ι → Finset Arista) (S : Seleccion ι) (Y k : ℕ) : Prop where
  libres : ∀ g ∈ I, ∀ e ∈ S.candidatas g, Squarefree (etiqueta e)
  corte : ∀ g ∈ I, ∀ e ∈ S.candidatas g, (PesoCociente.hasta Y (etiqueta e)).card ≤ k
  destinos : ∀ g ∈ I, S.altas g ⊆ P g ∪ S.directas g
end Erdos425.AuditoriaTernas.MarcasGrupos
end
section
namespace Erdos425.AuditoriaTernas.CosteDirecto
open Finset PreimagenesEtapa MarcasGrupos
theorem ahorro_altos {X W M C : ℝ} (hx : 1≤X) (hw : 0≤W) (hm : 0<M) (hc : 0≤C)
    (total : W≤C*M*X^(1/6:ℝ)) :
    X^(1/6:ℝ)*(W/(X^100*M))^(1/6:ℝ) ≤ C^(1/6:ℝ)*X^(-593/36:ℝ) := by
  have xp : 0<X := by linarith
  have h : W/(X^100*M) ≤ C*X^((1/6:ℝ)-100) := by
    calc
      _ ≤ (C*M*X^(1/6:ℝ))/(X^100*M) :=
        div_le_div_of_nonneg_right total (by positivity)
      _ = _ := by
        rw [Real.rpow_sub xp]
        norm_num only [Real.rpow_ofNat]
        field_simp
  calc
    _ ≤ X^(1/6:ℝ)*(C*X^((1/6:ℝ)-100))^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h (by norm_num)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hc (Real.rpow_nonneg xp.le _),←Real.rpow_mul xp.le,mul_left_comm,
        ←Real.rpow_add xp]
      norm_num
theorem cola_abundantes {X : ℝ} (hx : 1≤X) :
    (2:ℝ)^(-(⌈200*Real.log X⌉₊:ℝ)/2) ≤ X^(-68:ℝ) := by
  have xp : 0<X := by linarith
  have l2 : (17/25:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h0 : 0 ≤ Real.log 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (200*Real.log X)) h0
  have h2 := mul_le_mul_of_nonneg_right l2 (Real.log_nonneg hx)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos xp,Real.exp_le_exp]
  linarith
theorem ahorro_abundantes {X : ℝ} (hx : 1≤X) :
    X^(1/6:ℝ)*((2:ℝ)^(-(⌈200*Real.log X⌉₊:ℝ)/2)*X^(1/4:ℝ))^(1/6:ℝ) ≤
    X^(-89/8:ℝ) := by
  have xp : 0<X := by linarith
  calc
    _ ≤ X^(1/6:ℝ)*(X^(-68:ℝ)*X^(1/4:ℝ))^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (cola_abundantes hx) (by positivity)) (by norm_num)) (by positivity)
    _ = _ := by
      rw [←Real.rpow_add xp,←Real.rpow_mul xp.le,←Real.rpow_add xp]
      norm_num
variable {ι : Type*}
structure Clases (ι : Type*) where
  bajas : ι → Finset Arista
  altas : ι → Finset Arista
  abundantes : ι → Finset Arista
structure Estimaciones (I : Finset ι) (y : ι → ℕ) (R : Clases ι) (M X W B H P : ℝ) : Prop where
  bajas : masaTotal I y R.bajas ≤ B*(M/X^100)
  altas : masaTotal I y R.altas ≤ H*M*(X^(1/6:ℝ)*(W/(X^100*M))^(1/6:ℝ))
  abundantes : masaTotal I y R.abundantes ≤ P*M*(X^(1/6:ℝ)*
    ((2:ℝ)^(-(⌈200*Real.log X⌉₊:ℝ)/2)*X^(1/4:ℝ))^(1/6:ℝ))
noncomputable def constante (C B H P : ℝ) : ℝ := B+H*C^(1/6:ℝ)+P
end Erdos425.AuditoriaTernas.CosteDirecto
end
section
namespace Erdos425.AuditoriaTernas
open Finset
private def Incide (r s : Rep) : Prop := r.2.2 = s.1 ∨ r.2.2 = s.2.1
private theorem conflicto {A : Finset ℕ} {h : ℚ} {r s : Rep}
    (ha : RProductsDistinct 3 A) (hr : Valida A h r) (hs : Valida A h s) (hne : r ≠ s) :
    Incide r s ∨ Incide s r := by
  by_contra! neg
  apply hne
  apply unica_color ha hr hs (fun z => z ≠ r.2.2 ∧ z ≠ s.2.2)
  · rcases hr with ⟨_,_,_,_,h₁,h₂,_⟩
    unfold Incide at neg
    exact ⟨⟨Ne.symm h₁, fun e => neg.2 (Or.inl e.symm)⟩,
      ⟨Ne.symm h₂, fun e => neg.2 (Or.inr e.symm)⟩, fun e => e.1 rfl⟩
  · rcases hs with ⟨_,_,_,_,h₁,h₂,_⟩
    unfold Incide at neg
    exact ⟨⟨fun e => neg.1 (Or.inl e.symm), Ne.symm h₁⟩,
      ⟨fun e => neg.1 (Or.inr e.symm), Ne.symm h₂⟩, fun e => e.2 rfl⟩
private theorem otro_factor {A : Finset ℕ} {h : ℕ} {r s : Rep}
    (hs : Valida A (h:ℚ) s) (i : Incide r s) :
    ∃ z ∈ A, z ≠ s.2.2 ∧ r.2.2 * z = h * s.2.2 := by
  obtain ⟨ha,hc,_,_,hba,hbc,eq⟩ := hs
  have eq' : s.1*s.2.1=h*s.2.2 := by exact_mod_cast eq
  rcases i with i | i
  · exact ⟨_,hc,Ne.symm hbc,i ▸ eq'⟩
  · exact ⟨_,ha,Ne.symm hba,i ▸ (mul_comm s.2.1 s.1 ▸ eq')⟩
private theorem val_fila {a c h b : ℕ} (sa : Squarefree a) (sc : Squarefree c)
    (sb : Squarefree b) (hh : h ≠ 0) (eq : a*c=h*b) (p : ℕ) :
    a.factorization p + c.factorization p = h.factorization p + b.factorization p := by
  have v := congrArg (fun z : ℕ => z.factorization p) eq
  simpa [Nat.factorization_mul sa.ne_zero sc.ne_zero, Nat.factorization_mul hh sb.ne_zero] using v
private theorem transitivo {A : Finset ℕ} {h : ℕ} {r s t : Rep}
    (sq : ∀ x ∈ A, Squarefree x) (hh : h ≠ 0)
    (hr : Valida A (h:ℚ) r) (hs : Valida A (h:ℚ) s) (ht : Valida A (h:ℚ) t)
    (i : Incide r s) (j : Incide r t) (k : Incide s t) : False := by
  obtain ⟨z,hz,hne,e₁⟩ := otro_factor hs i
  have nd : r.2.2 ≠ s.2.2 := by
    rcases i with i | i
    · exact i ▸ Ne.symm hs.2.2.2.2.1
    · exact i ▸ Ne.symm hs.2.2.2.2.2.1
  have e₂ : r.2.2*s.2.2=h*t.2.2 := by
    have eq : t.1*t.2.1=h*t.2.2 := by exact_mod_cast ht.2.2.2.2.2.2
    rcases j with j | j <;> rcases k with k | k
    · exact False.elim (nd (j.trans k.symm))
    · rwa [j,k]
    · rwa [j,k,mul_comm]
    · exact False.elim (nd (j.trans k.symm))
  have sr := sq _ hr.2.2.1
  have ss := sq _ hs.2.2.1
  have st := sq _ ht.2.2.1
  have sz := sq _ hz
  apply hne
  apply Nat.eq_of_factorization_eq sz.ne_zero ss.ne_zero
  intro p
  have v₁ := val_fila sr sz ss hh e₁ p
  have v₂ := val_fila sr ss st hh e₂ p
  have v₃ := sz.natFactorization_le_one p
  have v₄ := st.natFactorization_le_one p
  omega
private theorem ciclo {A : Finset ℕ} {h : ℕ} {r s t : Rep}
    (sq : ∀ x ∈ A, Squarefree x) (hh : h ≠ 0)
    (hr : Valida A (h:ℚ) r) (hs : Valida A (h:ℚ) s) (ht : Valida A (h:ℚ) t)
    (i : Incide r s) (j : Incide s t) (k : Incide t r) : False := by
  obtain ⟨x,hx,_,e₁⟩ := otro_factor hs i
  obtain ⟨y,hy,_,e₂⟩ := otro_factor ht j
  obtain ⟨z,hz,_,e₃⟩ := otro_factor hr k
  have sr := sq _ hr.2.2.1
  have ss := sq _ hs.2.2.1
  have st := sq _ ht.2.2.1
  have sx := sq _ hx
  have sy := sq _ hy
  have sz := sq _ hz
  have same : r.2.2 = s.2.2 := by
    apply Nat.eq_of_factorization_eq sr.ne_zero ss.ne_zero
    intro p
    have v₁ := val_fila sr sx ss hh e₁ p
    have v₂ := val_fila ss sy st hh e₂ p
    have v₃ := val_fila st sz sr hh e₃ p
    have bx := sx.natFactorization_le_one p
    have by' := sy.natFactorization_le_one p
    have bz := sz.natFactorization_le_one p
    omega
  rcases i with i | i
  · exact hs.2.2.2.2.1 (same.symm.trans i)
  · exact hs.2.2.2.2.2.1 (same.symm.trans i)
theorem dos_representaciones {A : Finset ℕ} (ha : RProductsDistinct 3 A)
    (sq : ∀ x ∈ A, Squarefree x) {h : ℕ} (hh : h ≠ 0)
    (R : Finset Rep) (validas : ∀ r ∈ R, Valida A (h:ℚ) r) : R.card ≤ 2 := by
  by_contra! hcard
  obtain ⟨r,s,t,mr,ms,mt,rs,rt,st⟩ := two_lt_card_iff.mp hcard
  obtain hr := validas r mr
  obtain hs := validas s ms
  obtain ht := validas t mt
  rcases conflicto ha hr hs rs with i | i <;>
    rcases conflicto ha hr ht rt with j | j <;>
    rcases conflicto ha hs ht st with k | k
  · exact transitivo sq hh hr hs ht i j k
  · exact transitivo sq hh hr ht hs j i k
  · exact ciclo sq hh hr hs ht i k j
  · exact transitivo sq hh ht hr hs j k i
  · exact transitivo sq hh hs hr ht i k j
  · exact ciclo sq hh hs hr ht i j k
  · exact transitivo sq hh hs ht hr k i j
  · exact transitivo sq hh ht hs hr k j i
end Erdos425.AuditoriaTernas
end
section
namespace Erdos425.AuditoriaTernas.Particion
open Finset
structure Paso where
  x : ℕ
  v : ℕ
  u : ℕ
  w : ℕ
  deriving DecidableEq
def fila (z : Paso) : Rep := (z.x*z.v, z.u*z.w, z.u*z.v)
def cociente (z : Paso) : ℕ := z.x*z.w
theorem identidad (z : Paso) : (fila z).1*(fila z).2.1=cociente z*(fila z).2.2 := by
  unfold fila cociente
  dsimp
  ring
def inversa (r : Rep) : Rep := (r.2.1,r.1,r.2.2)
private def normal (r : Rep) : Rep := if r.1 < r.2.1 then r else inversa r
private theorem vuelta (r : Rep) : inversa (inversa r)=r := rfl
theorem orientadas {A : Finset ℕ} (ha : RProductsDistinct 3 A)
    (sq : ∀ n ∈ A, Squarefree n) {h : ℕ} (hh : h ≠ 0)
    (R : Finset Rep) (val : ∀ r ∈ R, Valida A (h:ℚ) (normal r)) : R.card ≤ 4 := by
  let T := R.image normal
  have ht : T.card ≤ 2 := dos_representaciones ha sq hh T (by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact val z hz)
  have subi : R ⊆ T ∪ T.image inversa := by
    intro r hr
    have hn : normal r ∈ T := mem_image_of_mem _ hr
    by_cases ord : r.1 < r.2.1
    · exact mem_union_left _ (by simpa [normal,ord] using hn)
    · exact mem_union_right _ (mem_image.mpr ⟨normal r,hn,by simp [normal,ord,vuelta]⟩)
  calc
    R.card ≤ (T ∪ T.image inversa).card := card_le_card subi
    _ ≤ T.card+(T.image inversa).card := card_union_le ..
    _ ≤ 4 := by have hi := card_image_le (f:=inversa) (s:=T); omega
def etiquetas (A : Finset ℕ) (z : Paso) : Prop :=
  (fila z).1 ∈ A ∧ (fila z).2.1 ∈ A ∧ (fila z).2.2 ∈ A ∧
  (fila z).1 ≠ (fila z).2.1 ∧ (fila z).2.2 ≠ (fila z).1 ∧ (fila z).2.2 ≠ (fila z).2.1
private theorem valida_paso {A : Finset ℕ} {z : Paso} (hz : etiquetas A z) :
    Valida A (cociente z : ℚ) (normal (fila z)) := by
  obtain ⟨ha,hc,hb,hac,hba,hbc⟩ := hz
  have eq : ((fila z).1:ℚ)*(fila z).2.1=(cociente z:ℚ)*(fila z).2.2 := by
    exact_mod_cast identidad z
  by_cases ord : (fila z).1 < (fila z).2.1
  · simp only [normal,if_pos ord]
    exact ⟨ha,hc,hb,ord,hba,hbc,eq⟩
  · simp only [normal,if_neg ord]
    exact ⟨hc,ha,hb,lt_of_le_of_ne (le_of_not_gt ord) hac.symm,hbc,hba,
      (mul_comm _ _).trans eq⟩
theorem tope_cociente (z : Paso) (N : ℕ)
    (a : (fila z).1 ≤ N) (c : (fila z).2.1 ≤ N)
    (b : N < 2*(fila z).2.2) : cociente z ≤ 2*N := by
  by_contra! neg
  have h₁ := Nat.mul_le_mul a c
  rw [identidad] at h₁
  have hb : 0 < (fila z).2.2 := by omega
  have h₂ := Nat.mul_lt_mul_of_pos_right neg hb
  have h₃ := Nat.mul_le_mul_left N (Nat.le_of_lt b)
  nlinarith
theorem sumar_por_cociente {A : Finset ℕ} (ha : RProductsDistinct 3 A)
    (sq : ∀ n ∈ A, Squarefree n) (P : Finset Paso) (N : ℕ)
    (g : Paso → ℝ) (B : ℕ → ℝ) (nn : ∀ h, 0 ≤ B h)
    (et : ∀ z ∈ P, etiquetas A z)
    (banda : ∀ z ∈ P, (fila z).1 ≤ N ∧ (fila z).2.1 ≤ N ∧ N < 2*(fila z).2.2)
    (fibra : ∀ h ∈ Icc 1 (2*N), ∀ r ∈ ((P.filter (fun z => cociente z=h)).image fila),
      (∑ z ∈ (P.filter (fun z => cociente z=h)).filter (fun z => fila z=r), g z) ≤ B h) :
    ∑ z ∈ P, g z ≤ 4 * ∑ h ∈ Icc 1 (2*N), B h := by
  have mapa (z : Paso) (hz : z ∈ P) : cociente z ∈ Icc 1 (2*N) := by
    obtain ⟨a,c,b⟩ := banda z hz
    have hx : 0 < cociente z := by
      have hprod := mul_ne_zero (sq _ (et z hz).1).ne_zero
        (sq _ (et z hz).2.1).ne_zero
      rw [identidad] at hprod
      exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
    exact mem_Icc.mpr ⟨hx,tope_cociente z N a c b⟩
  rw [← sum_fiberwise_of_maps_to (g:=cociente) mapa, mul_sum]
  apply sum_le_sum
  intro h hh
  let S := P.filter (fun z => cociente z=h)
  let R := S.image fila
  have small : R.card ≤ 4 := by
    apply orientadas ha sq (Nat.ne_of_gt (mem_Icc.mp hh).1) R
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨hp,eq⟩ := mem_filter.mp hz
    exact eq ▸ valida_paso (et z hp)
  calc
    (∑ z ∈ S, g z) = ∑ r ∈ R, ∑ z ∈ S.filter (fun z => fila z=r), g z :=
      (sum_fiberwise_of_maps_to (g:=fila) (fun z hz => mem_image_of_mem fila hz) g).symm
    _ ≤ ∑ _r ∈ R, B h := sum_le_sum (fun r hr => fibra h hh r hr)
    _ = (R.card:ℝ)*B h := by simp
    _ ≤ 4*B h := mul_le_mul_of_nonneg_right (by exact_mod_cast small) (nn h)
end Erdos425.AuditoriaTernas.Particion
end
section
namespace Erdos425.AuditoriaTernas.Fibras
open Finset
def codigo (a b c u : ℕ) : Finset ℕ :=
  u.primeFactors ∩ ((a.gcd b).gcd c).primeFactors
def repartos (a b c : ℕ) : Finset (ℕ × ℕ) :=
  b.divisorsAntidiagonal.filter (fun e => e.2 ∣ a ∧ e.1 ∣ c)
private theorem pertenece {a b c u v : ℕ} (hb : b ≠ 0) :
    (u,v) ∈ repartos a b c ↔ u*v=b ∧ v ∣ a ∧ u ∣ c := by
  simp [repartos,Nat.mem_divisorsAntidiagonal,hb]
theorem factores_de_u {a b c u v : ℕ} (hb : b ≠ 0) (eq : u*v=b)
    (va : v ∣ a) (uc : u ∣ c) :
    u.primeFactors=(b.primeFactors.filter (fun p => ¬p ∣ a)) ∪ codigo a b c u := by
  have ub : u ∣ b := eq ▸ dvd_mul_right u v
  have gn : (a.gcd b).gcd c ≠ 0 := Nat.gcd_ne_zero_left (Nat.gcd_ne_zero_right hb)
  have un : u ≠ 0 := left_ne_zero_of_mul (eq.trans_ne hb)
  ext p
  constructor
  · intro hu
    obtain ⟨hp,du,_⟩ := Nat.mem_primeFactors.mp hu
    have db := du.trans ub
    by_cases da : p ∣ a
    · exact mem_union_right _ (mem_inter.mpr ⟨hu,Nat.mem_primeFactors.mpr
        ⟨hp,Nat.dvd_gcd (Nat.dvd_gcd da db) (du.trans uc),gn⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,db,hb⟩,da⟩)
  · intro h
    rcases mem_union.mp h with h | h
    · rcases mem_filter.mp h with ⟨pb,da⟩
      obtain ⟨hp,db,_⟩ := Nat.mem_primeFactors.mp pb
      rw [←eq] at db
      exact Nat.mem_primeFactors.mpr ⟨hp,(hp.dvd_mul.mp db).resolve_right (fun dv => da (dv.trans va)),un⟩
    · exact (mem_inter.mp h).1
theorem inyectivo_repartos {a b c : ℕ} (hb : Squarefree b) :
    Set.InjOn (fun q : ℕ × ℕ => codigo a b c q.1) (repartos a b c) := by
  rintro ⟨u,v⟩ hv ⟨u',v'⟩ hv' code
  obtain ⟨eq,va,uc⟩ := (pertenece hb.ne_zero).mp hv
  obtain ⟨eq',va',uc'⟩ := (pertenece hb.ne_zero).mp hv'
  have ps : u.primeFactors=u'.primeFactors := by
    rw [factores_de_u hb.ne_zero eq va uc,factores_de_u hb.ne_zero eq' va' uc']
    rw [show codigo a b c u=codigo a b c u' from code]
  have sq : Squarefree (u*v) := eq ▸ hb
  have sq' : Squarefree (u'*v') := eq' ▸ hb
  have uu : u=u' := by
    rw [←Nat.prod_primeFactors_of_squarefree sq.of_mul_left,
      ←Nat.prod_primeFactors_of_squarefree sq'.of_mul_left,ps]
  subst u'
  have vv := mul_left_cancel₀ sq.of_mul_left.ne_zero (eq.trans eq'.symm)
  exact Prod.ext rfl vv
theorem cota_repartos {a b c : ℕ} (hb : Squarefree b) :
    (repartos a b c).card ≤ 2^((a.gcd b).gcd c).primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun q : ℕ × ℕ => codigo a b c q.1) _ (inyectivo_repartos hb)
  exact fun q _ => mem_powerset.mpr inter_subset_right
theorem reconstruir_brazos {a b c x v u w : ℕ} (hb : b ≠ 0)
    (ea : x*v=a) (eb : u*v=b) (ec : u*w=c) : x=a/v ∧ w=c/u := by
  have un := left_ne_zero_of_mul (eb.trans_ne hb)
  have vn := right_ne_zero_of_mul (eb.trans_ne hb)
  rw [←ea,←ec]
  simp [Nat.pos_of_ne_zero un,Nat.pos_of_ne_zero vn]
theorem caminos_etiquetas_fijas {I : Type*} (P : Finset I) (x v u w : I → ℕ)
    {a b c : ℕ} (hb : Squarefree b) (etA : ∀ i ∈ P, x i*v i=a)
    (etB : ∀ i ∈ P, u i*v i=b) (etC : ∀ i ∈ P, u i*w i=c)
    (ext : ∀ i ∈ P, ∀ j ∈ P, x i=x j → v i=v j → u i=u j → w i=w j → i=j) :
    P.card ≤ 2^((a.gcd b).gcd c).primeFactors.card := by
  apply le_trans _ (cota_repartos hb)
  apply card_le_card_of_injOn (fun i => (u i,v i))
  · intro i hi
    apply (pertenece hb.ne_zero).mpr
    exact ⟨etB i hi,etA i hi ▸ dvd_mul_left _ _,etC i hi ▸ dvd_mul_right _ _⟩
  · intro i hi j hj h
    obtain ⟨uij,vij⟩ := Prod.mk.inj h
    have qi := reconstruir_brazos hb.ne_zero (etA i hi) (etB i hi) (etC i hi)
    have qj := reconstruir_brazos hb.ne_zero (etA j hj) (etB j hj) (etC j hj)
    exact ext i hi j hj (by rw [qi.1,qj.1,vij]) vij uij (by rw [qi.2,qj.2,uij])
end Erdos425.AuditoriaTernas.Fibras
end
section
namespace Erdos425.AuditoriaTernas.GrafoBanda
open Finset
open Particion (Paso)
open PesoCociente (grandes mayores)
def U (E : Finset (ℕ × ℕ)) (v : ℕ) : Finset ℕ :=
  (E.filter (fun e => e.2=v)).image Prod.fst
def V (E : Finset (ℕ × ℕ)) (u : ℕ) : Finset ℕ :=
  (E.filter (fun e => e.1=u)).image Prod.snd
@[simp] theorem mem_U {E : Finset (ℕ × ℕ)} {x v : ℕ} : x ∈ U E v ↔ (x,v) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨y,w⟩,hs,hx⟩ := mem_image.mp h
    obtain ⟨hE,hv⟩ := mem_filter.mp hs
    simpa only [←hx,←hv] using hE
  · exact fun h => mem_image.mpr ⟨(x,v),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
@[simp] theorem mem_V {E : Finset (ℕ × ℕ)} {u w : ℕ} : w ∈ V E u ↔ (u,w) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨y,z⟩,hs,hw⟩ := mem_image.mp h
    obtain ⟨hE,hu⟩ := mem_filter.mp hs
    simpa only [←hw,←hu] using hE
  · exact fun h => mem_image.mpr ⟨(u,w),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
private def paso (e q : ℕ × ℕ) : Paso := ⟨q.1,e.2,e.1,q.2⟩
private def desde (E : Finset (ℕ × ℕ)) (e : ℕ × ℕ) : Finset Paso :=
  (((U E e.2).erase e.1) ×ˢ ((V E e.1).erase e.2)).image (paso e)
def caminos (E C : Finset (ℕ × ℕ)) := C.biUnion (desde E)
private theorem pertenece_desde {E e} {z : Paso} (h : z ∈ desde E e) :
    (z.u,z.v)=e ∧ (z.x,z.v)∈E ∧ (z.u,z.w)∈E ∧ z.x≠z.u ∧ z.w≠z.v := by
  obtain ⟨⟨x,w⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hw⟩ := mem_product.mp hm
  exact ⟨by cases e; rfl,mem_U.mp (mem_of_mem_erase hx),mem_V.mp (mem_of_mem_erase hw),
    (mem_erase.mp hx).1,(mem_erase.mp hw).1⟩
private theorem por_centrales (E C : Finset (ℕ × ℕ)) (f : Paso → ℝ) :
    ∑ z ∈ caminos E C, f z =
      ∑ e ∈ C, ∑ x ∈ (U E e.2).erase e.1, ∑ w ∈ (V E e.1).erase e.2, f ⟨x,e.2,e.1,w⟩ := by
  rw [caminos,sum_biUnion]
  · apply sum_congr rfl
    intro e he
    rw [desde,sum_image]
    · rw [sum_product]
      rfl
    · intro q _ q' _ h
      exact Prod.ext (congrArg Paso.x h) (congrArg Paso.w h)
  · intro i _ j _ hij
    exact disjoint_left.mpr fun z hi hj => hij ((pertenece_desde hi).1.symm.trans (pertenece_desde hj).1)
noncomputable def gradoU (E : Finset (ℕ × ℕ)) (y v : ℕ) : ℝ :=
  ∑ x ∈ U E v, (peso y x : ℝ)
noncomputable def gradoV (E : Finset (ℕ × ℕ)) (y u : ℕ) : ℝ :=
  ∑ w ∈ V E u, (peso y w : ℝ)
noncomputable def masa (Y y : ℕ) (z : Paso) : ℝ :=
  (peso y z.x : ℝ)*(peso y z.w : ℝ)*(1/2:ℝ)^grandes Y (z.x*z.v) (z.u*z.v) (z.u*z.w)
noncomputable def momento (E : Finset (ℕ × ℕ)) (Y y : ℕ) (e : ℕ × ℕ) : ℝ :=
  ∑ x ∈ U E e.2, ∑ w ∈ V E e.1,
    (peso y x : ℝ)*(peso y w : ℝ)*(grandes Y (x*e.2) (e.1*e.2) (e.1*w) : ℝ)
private theorem peso_no_negativo (y x : ℕ) : (0:ℝ) ≤ peso y x := by
  exact_mod_cast (show (0:ℚ) ≤ peso y x by unfold peso; positivity)
private theorem peso_hasta_uno (y x : ℕ) : (peso y x : ℝ) ≤ 1 := by
  have hi : peso y x ≤ 1 := by
    unfold peso
    apply pow_le_one₀ <;> norm_num
  exact_mod_cast hi
theorem propiedades {A : Finset ℕ} {E C : Finset (ℕ × ℕ)} {N : ℕ} (sub : C ⊆ E)
    (et : ∀ e ∈ E, e.1*e.2∈A) (sq : ∀ a ∈ A, Squarefree a)
    (banda : ∀ e ∈ E, N<2*(e.1*e.2) ∧ e.1*e.2≤N) {z : Paso} (hz : z∈caminos E C) :
    Particion.etiquetas A z ∧ ((Particion.fila z).1≤N ∧ (Particion.fila z).2.1≤N ∧ N<2*(Particion.fila z).2.2) := by
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  obtain ⟨rfl,xv,uw,xu,wv⟩ := pertenece_desde hz
  have uv := sub he
  have sb := sq _ (et _ uv)
  have sx := sq _ (et _ xv)
  have h₁ := banda _ xv
  have h₂ := banda _ uv
  have h₃ := banda _ uw
  have u0 := sb.of_mul_left.ne_zero
  have v0 := sb.of_mul_right.ne_zero
  have x0 := sx.of_mul_left.ne_zero
  have sep : z.x*z.v ≠ z.u*z.w := by
    intro eq
    exact xu (Amortiguacion.coincidencia_banda N z.u z.v z.x z.w (Nat.pos_of_ne_zero u0)
      (Nat.pos_of_ne_zero v0) (Nat.pos_of_ne_zero x0) (Nat.coprime_of_squarefree_mul sb) h₂.1 h₁.2 eq).1
  exact ⟨⟨et _ xv,et _ uw,et _ uv,sep,
    fun h => xu (mul_right_cancel₀ v0 h).symm,fun h => wv (mul_left_cancel₀ u0 h).symm⟩,
    h₁.2,h₃.2,h₂.1⟩
private theorem por_arista {A : Finset ℕ} {E : Finset (ℕ × ℕ)} (Y y : ℕ) (e : ℕ × ℕ)
    (he : e ∈ E) (et : ∀ q ∈ E, q.1*q.2∈A) (sq : ∀ a ∈ A, Squarefree a)
    (gu : 8 ≤ gradoU E y e.2) (gv : 8 ≤ gradoV E y e.1)
    (avg : momento E Y y e ≤ 4*(gradoU E y e.2*gradoV E y e.1)) :
    49*(gradoU E y e.2*gradoV E y e.1) ≤
      1024*∑ x ∈ (U E e.2).erase e.1, ∑ w ∈ (V E e.1).erase e.2, masa Y y ⟨x,e.2,e.1,w⟩ := by
  obtain ⟨u,v⟩ := e
  have sb := sq _ (et _ he)
  have un := sb.of_mul_left.ne_zero
  have vn := sb.of_mul_right.ne_zero
  let s := fun x : ℕ => (mayores Y (Nat.gcd x u)).card
  let t := fun w : ℕ => (mayores Y (Nat.gcd v w)).card
  have xn (x) (hx : x ∈ U E v) : x ≠ 0 := (sq _ (et _ (mem_U.mp hx))).of_mul_left.ne_zero
  have wn (w) (hw : w ∈ V E u) : w ≠ 0 := (sq _ (et _ (mem_V.mp hw))).of_mul_right.ne_zero
  have cnt (x) (hx : x ∈ U E v) (w) (hw : w ∈ V E u) :
      grandes Y (x*v) (u*v) (u*w) = s x+t w :=
    PesoCociente.grandes_camino _ _ _ _ _ (xn x hx) vn un (wn w hw) (Nat.coprime_of_squarefree_mul sb)
  have hmax (w) (hw : w ∈ V E u) : t w ≤ t v := by
    simpa only [t,Nat.gcd_comm v w] using PesoCociente.maximo_brazo Y w v (wn w hw) vn
  have eqmom : momento E Y y (u,v) =
      ∑ x ∈ U E v, ∑ w ∈ V E u, (peso y x : ℝ)*(peso y w : ℝ)*((s x:ℝ)+(t w:ℝ)) := by
    unfold momento
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro w hw
    simp only [cnt x hx w hw,Nat.cast_add]
  rw [eqmom] at avg
  have r := Amortiguacion.central_dos_vecindarios (U E v) (V E u) u v (mem_U.mpr he) (mem_V.mpr he)
    (fun x => (peso y x : ℝ)) (fun w => (peso y w : ℝ)) s t
    (fun x _ => peso_no_negativo y x) (fun w _ => peso_no_negativo y w)
    (peso_hasta_uno y u) (peso_hasta_uno y v) gu gv
    (fun x hx => PesoCociente.maximo_brazo Y x u (xn x hx) un) hmax avg
  convert r using 1
  congr 1
  apply congrArg (fun q : ℝ => 1024*q)
  apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro w hw
  simp only [masa,cnt x (mem_of_mem_erase hx) w (mem_of_mem_erase hw)]
theorem existen_caminos {A : Finset ℕ} (E C : Finset (ℕ × ℕ)) (N Y y : ℕ)
    (sub : C ⊆ E) (et : ∀ e ∈ E, e.1*e.2∈A) (sq : ∀ a ∈ A, Squarefree a)
    (banda : ∀ e ∈ E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (gu : ∀ e ∈ C, 8 ≤ gradoU E y e.2) (gv : ∀ e ∈ C, 8 ≤ gradoV E y e.1)
    (avg : ∀ e ∈ C, momento E Y y e ≤ 4*(gradoU E y e.2*gradoV E y e.1)) :
    ∃ P : Finset Paso, (∀ z ∈ P, Particion.etiquetas A z) ∧
      (∀ z ∈ P, (Particion.fila z).1≤N ∧ (Particion.fila z).2.1≤N ∧ N<2*(Particion.fila z).2.2) ∧
      49*(∑ e ∈ C, gradoU E y e.2*gradoV E y e.1) ≤ 1024*∑ z ∈ P, masa Y y z := by
  refine ⟨caminos E C,fun z hz => (propiedades sub et sq banda hz).1,
    fun z hz => (propiedades sub et sq banda hz).2,?_⟩
  rw [por_centrales,mul_sum,mul_sum]
  exact sum_le_sum fun e he => por_arista Y y e (sub he) et sq (gu e he) (gv e he) (avg e he)
end Erdos425.AuditoriaTernas.GrafoBanda
end
section
namespace Erdos425.AuditoriaTernas.Caminos
open Finset
private theorem amgm {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : d^3=x*y*z) : 3*d ≤ x+y+z := by
  apply (show Odd 3 by decide).pow_le_pow.mp
  have h₁ := mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*(x+y)+z by linarith)
  have h₂ := mul_nonneg hz (sq_nonneg (x-y))
  nlinarith only [h₁,h₂,hd]
private theorem triple {ι : Type*} (s : Finset ι) (f g h : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i*g j*h k) =
    (∑ i ∈ s, f i)*(∑ j ∈ s, g j)*(∑ k ∈ s, h k) := by
  have dob : (∑ i ∈ s, ∑ j ∈ s, f i*g j) = (∑ i ∈ s, f i)*(∑ j ∈ s, g j) := by
    rw [sum_mul]
    simp only [mul_sum]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (f i*g j)*(∑ k ∈ s, h k) := by simp only [mul_sum]
    _ = (∑ i ∈ s, ∑ j ∈ s, f i*g j)*(∑ k ∈ s, h k) := by simp only [sum_mul]
    _ = _ := by rw [dob]
theorem holder_cubico {ι : Type*} (s : Finset ι) (m A B C : ι → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hm : ∀ i ∈ s, (m i)^3=A i*B i*C i) :
    (∑ i ∈ s, m i)^3 ≤ (∑ i ∈ s, A i)*(∑ i ∈ s, B i)*(∑ i ∈ s, C i) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3*(m i*m j*m k)) ≤
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
        (A i*B j*C k + C i*A j*B k + B i*C j*A k) := by
    apply sum_le_sum; intro i hi
    apply sum_le_sum; intro j hj
    apply sum_le_sum; intro k hk
    apply amgm (mul_nonneg (mul_nonneg (hA i hi) (hB j hj)) (hC k hk))
      (mul_nonneg (mul_nonneg (hC i hi) (hA j hj)) (hB k hk))
      (mul_nonneg (mul_nonneg (hB i hi) (hC j hj)) (hA k hk))
    rw [mul_pow,mul_pow,hm i hi,hm j hj,hm k hk]
    ring
  have esc : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3*(m i*m j*m k)) =
      3*(∑ i ∈ s, m i)^3 := by
    calc
      _ = 3*(∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, m i*m j*m k) := by simp only [mul_sum]
      _ = _ := by rw [triple]; ring
  rw [esc] at h
  simp only [sum_add_distrib,triple] at h
  nlinarith only [h]
theorem suma_fibras {ε V : Type*} [DecidableEq V] (E C : Finset ε) (sub : C ⊆ E)
    (p : ε → V) (brazo : ε → ℝ) (m D : V → ℝ) (hb : ∀ e ∈ E, 0 ≤ brazo e)
    (hm : ∀ v ∈ C.image p, 0 ≤ m v) (hd : ∀ v ∈ C.image p, 0 < D v)
    (completo : ∀ v ∈ C.image p, (∑ e ∈ E.filter (fun e => p e=v), brazo e) ≤ D v) :
    ∑ e ∈ C, brazo e*(m (p e)/D (p e)) ≤ ∑ v ∈ C.image p, m v := by
  rw [← sum_fiberwise_of_maps_to (t:=C.image p) (g:=p) (fun e he => mem_image_of_mem p he)]
  apply sum_le_sum
  intro v hv
  calc
    _ = ∑ e ∈ C.filter (fun e => p e=v), brazo e*(m v/D v) := by
      apply sum_congr rfl; intro e he; rw [(mem_filter.mp he).2]
    _ = (∑ e ∈ C.filter (fun e => p e=v), brazo e)*(m v/D v) := (sum_mul ..).symm
    _ ≤ D v*(m v/D v) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (hm v hv) (hd v hv).le)
      apply le_trans _ (completo v hv)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
      exact fun e he _ => hb e (mem_filter.mp he).1
    _ = m v := by field_simp [(hd v hv).ne']
theorem holder_aristas {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E C : Finset (α × β)) (sub : C ⊆ E)
    (f u B : α → ℝ) (g v A : β → ℝ) {N P : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y) (hN : 0 ≤ N)
    (hA : ∀ y ∈ C.image Prod.snd, 0 < A y) (hB : ∀ x ∈ C.image Prod.fst, 0 < B x)
    (degA : ∀ y ∈ C.image Prod.snd, (∑ e ∈ E.filter (fun e => e.2=y), f e.1) ≤ A y)
    (degB : ∀ x ∈ C.image Prod.fst, (∑ e ∈ E.filter (fun e => e.1=x), g e.2) ≤ B x)
    (banda : ∀ e ∈ C, u e.1*v e.2 ≤ N) (caminos : ∑ e ∈ C, A e.2*B e.1 ≤ 2*P) :
    (∑ e ∈ C, f e.1*g e.2)^3 ≤ (2*P)*(∑ y ∈ C.image Prod.snd, (g y)^2/v y)*
                                  (N*(∑ x ∈ C.image Prod.fst, (f x)^2/u x)) := by
  let F := fun e : α × β => A e.2*B e.1
  let G := fun e : α × β => f e.1*((g e.2)^2/v e.2/A e.2)
  let J := fun e : α × β => v e.2*(f e.1)^2*g e.2/B e.1
  have hF (e) (he : e ∈ C) : 0 ≤ F e :=
    mul_nonneg (hA _ (mem_image_of_mem Prod.snd he)).le (hB _ (mem_image_of_mem Prod.fst he)).le
  have hG (e) (he : e ∈ C) : 0 ≤ G e :=
    mul_nonneg (hf _) (div_nonneg (div_nonneg (sq_nonneg _) (hv _).le)
      (hA _ (mem_image_of_mem Prod.snd he)).le)
  have hJ (e) (he : e ∈ C) : 0 ≤ J e :=
    div_nonneg (mul_nonneg (mul_nonneg (hv _).le (sq_nonneg _)) (hg _))
      (hB _ (mem_image_of_mem Prod.fst he)).le
  have producto (e) (he : e ∈ C) : (f e.1*g e.2)^3=F e*G e*J e := by
    dsimp [F,G,J]
    field_simp [(hA _ (mem_image_of_mem Prod.snd he)).ne',
      (hB _ (mem_image_of_mem Prod.fst he)).ne', (hv _).ne']
  have segundo : (∑ e ∈ C, G e) ≤ ∑ y ∈ C.image Prod.snd, (g y)^2/v y :=
    suma_fibras E C sub Prod.snd (fun e => f e.1) (fun y => (g y)^2/v y) A
      (fun e _ => hf _) (fun y _ => div_nonneg (sq_nonneg _) (hv y).le) hA degA
  have otro := suma_fibras E C sub Prod.fst (fun e => g e.2) (fun x => (f x)^2/u x) B
    (fun e _ => hg _) (fun x _ => div_nonneg (sq_nonneg _) (hu x).le) hB degB
  have tercero : (∑ e ∈ C, J e) ≤ N*(∑ x ∈ C.image Prod.fst, (f x)^2/u x) := calc
    _ ≤ ∑ e ∈ C, N*(g e.2*((f e.1)^2/u e.1/B e.1)) := by
      apply sum_le_sum; intro e he
      have cap : v e.2 ≤ N/u e.1 := (le_div_iff₀ (hu _)).mpr (by simpa [mul_comm] using banda e he)
      calc
        J e ≤ (N/u e.1)*(f e.1)^2*g e.2/B e.1 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right cap (sq_nonneg _)) (hg _)) (hB _ (mem_image_of_mem Prod.fst he)).le
        _ = _ := by ring
    _ = N*(∑ e ∈ C, g e.2*((f e.1)^2/u e.1/B e.1)) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left otro hN
  apply (holder_cubico C (fun e => f e.1*g e.2) F G J hF hG hJ producto).trans
  have hP : 0 ≤ 2*P := (sum_nonneg hF).trans caminos
  exact mul_le_mul (mul_le_mul caminos segundo (sum_nonneg hG) hP) tercero (sum_nonneg hJ)
    (mul_nonneg hP (sum_nonneg (fun y _ => div_nonneg (sq_nonneg _) (hv y).le)))
end Erdos425.AuditoriaTernas.Caminos
end
section
namespace Erdos425.AuditoriaTernas.Particion
open Finset PesoCociente
noncomputable def masaCamino (Y y : ℕ) (z : Paso) : ℝ :=
  (peso y z.x:ℝ)*(peso y z.w:ℝ)*(1/2:ℝ)^(grandes Y (fila z).1 (fila z).2.2 (fila z).2.1)
theorem presupuesto_caminos {A : Finset ℕ} (ha : RProductsDistinct 3 A)
    (sq : ∀ n ∈ A, Squarefree n) (P : Finset Paso) (N Y y : ℕ) (cortes : Y ≤ y)
    (et : ∀ z ∈ P, etiquetas A z)
    (banda : ∀ z ∈ P, (fila z).1 ≤ N ∧ (fila z).2.1 ≤ N ∧ N < 2*(fila z).2.2) :
    ∑ z ∈ P, masaCamino Y y z ≤ 4 * ∑ h ∈ Icc 1 (2*N), (1/2:ℝ)^(Omega y h-Omega Y h) := by
  apply sumar_por_cociente ha sq P N _ _ (fun _ => by positivity) et banda
  intro h hh r hr
  let F := (P.filter (fun z => cociente z=h)).filter (fun z => fila z=r)
  obtain ⟨t,ht,eq⟩ := mem_image.mp hr
  obtain ⟨htP,hte⟩ := mem_filter.mp ht
  have datos (z : Paso) (hz : z ∈ F) : cociente z=h ∧ fila z=r :=
    ⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩
  have er := et t htP
  rw [etiquetas,eq] at er
  have sa := sq _ er.1
  have sc := sq _ er.2.1
  have sb := sq _ er.2.2.1
  have prodEq := identidad t
  rw [hte,eq] at prodEq
  have ax (z : Paso) (hz : z ∈ F) : z.x*z.v=r.1 := congrArg Prod.fst (datos z hz).2
  have bx (z : Paso) (hz : z ∈ F) : z.u*z.v=r.2.2 := congrArg (fun r : Rep => r.2.2) (datos z hz).2
  have cx (z : Paso) (hz : z ∈ F) : z.u*z.w=r.2.1 := congrArg (fun r : Rep => r.2.1) (datos z hz).2
  have card := Fibras.caminos_etiquetas_fijas F Paso.x Paso.v Paso.u Paso.w sb ax bx cx (by
    intro i _ j _ ex ev eu ew
    cases i; cases j; simp_all)
  have particion (n : ℕ) : (mayores Y n).card+(hasta Y n).card=n.primeFactors.card := by
    simpa [mayores,hasta,not_lt] using
      n.primeFactors.card_filter_add_card_filter_not (fun p => Y < p)
  rw [Nat.gcd_assoc] at card
  have bound := cota_fila F Paso.x Paso.w cortes sa sb sc (Nat.ne_of_gt (mem_Icc.mp hh).1)
    prodEq (fun z hz => (datos z hz).1)
    (fun z hz => (ax z hz ▸ sa : Squarefree (z.x*z.v)).of_mul_left)
    (fun z hz => (cx z hz ▸ sc : Squarefree (z.u*z.w)).of_mul_right)
    (by simpa only [grandes,chicos,particion,comunes] using card)
  apply le_trans _ bound
  apply sum_le_sum
  intro z hz
  simp only [masaCamino,(datos z hz).2,le_refl]
end Erdos425.AuditoriaTernas.Particion
namespace Erdos425.AuditoriaTernas.GrafoBanda
open Finset PesoCociente
theorem presupuesto_del_grupo {A : Finset ℕ} (ha : RProductsDistinct 3 A)
    (E C : Finset (ℕ × ℕ)) (N Y y : ℕ) (cortes : Y ≤ y) (sub : C ⊆ E)
    (et : ∀ e ∈ E, e.1*e.2 ∈ A) (sq : ∀ a ∈ A, Squarefree a)
    (banda : ∀ e ∈ E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (gu : ∀ e ∈ C, 8 ≤ gradoU E y e.2) (gv : ∀ e ∈ C, 8 ≤ gradoV E y e.1)
    (avg : ∀ e ∈ C, momento E Y y e ≤ 4*(gradoU E y e.2*gradoV E y e.1)) :
    (∑ e ∈ C, gradoU E y e.2*gradoV E y e.1) ≤
      (4096/49:ℝ)*∑ h ∈ Icc 1 (2*N), (1/2:ℝ)^(Omega y h-Omega Y h) := by
  obtain ⟨P,etP,bandP,abajo⟩ := existen_caminos E C N Y y sub et sq banda gu gv avg
  have arriba := Particion.presupuesto_caminos ha sq P N Y y cortes etP bandP
  change 49*_ ≤ 1024*∑ z ∈ P, Particion.masaCamino Y y z at abajo
  linarith
private theorem grado_por_fibra_U (E : Finset (ℕ × ℕ)) (y v : ℕ) :
    ∑ e ∈ E.filter (fun e => e.2=v), (peso y e.1 : ℝ) = gradoU E y v := by
  rw [gradoU,U,sum_image]
  intro e he d hd eq
  exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm)
private theorem grado_por_fibra_V (E : Finset (ℕ × ℕ)) (y u : ℕ) :
    ∑ e ∈ E.filter (fun e => e.1=u), (peso y e.2 : ℝ) = gradoV E y u := by
  rw [gradoV,V,sum_image]
  intro e he d hd eq
  exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) eq
end Erdos425.AuditoriaTernas.GrafoBanda
end
section
namespace Erdos425.AuditoriaTernas.ReferenciasObservadas
open Finset PreimagenesEtapa MarcasGrupos
noncomputable section
abbrev Grupo := Finset Arista
def carga (E : Grupo) (y : ℕ) (v : Arista → ℕ) (x : ℕ) : ℝ :=
  ∑ e∈E.filter (fun e => v e=x), masa y e
def momento (y x : ℕ) : ℝ := (peso y x : ℝ)^2 / x
def total (E : Grupo) (y : ℕ) (v : Arista → ℕ) : ℝ :=
  ∑ x∈E.image v, momento y x
def proporcion (E : Grupo) (y : ℕ) (v : Arista → ℕ) (x : ℕ) : ℝ :=
  momento y x / total E y v
def bajas (E : Grupo) (y : ℕ) (v : Arista → ℕ) (q : ℝ) : Grupo :=
  E.filter (fun e => carga E y v (v e) < q * proporcion E y v (v e))
def altas (E : Grupo) (y : ℕ) (v : Arista → ℕ) (q : ℝ) : Finset ℕ :=
  (E.image v).filter (fun x => q * proporcion E y v x < carga E y v x)
private theorem nn (y : ℕ) (e : Arista) : 0 ≤ masa y e := by unfold masa peso; positivity
private theorem completa (E : Grupo) (y : ℕ) (v : Arista → ℕ) :
    ∑ x∈E.image v, carga E y v x = ∑ e∈E, masa y e := by
  exact sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem v he) _
theorem carga_derecha (E : Grupo) (y x : ℕ) :
    carga E y Prod.snd x = (peso y x : ℝ)*GrafoBanda.gradoU E y x := by
  unfold carga GrafoBanda.gradoU GrafoBanda.U
  rw [sum_image,mul_sum]
  · apply sum_congr rfl; intro e he
    simp only [masa,(mem_filter.mp he).2,mul_comm]
  · intro a ha b hb h; exact Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
theorem carga_izquierda (E : Grupo) (y x : ℕ) :
    carga E y Prod.fst x = (peso y x : ℝ)*GrafoBanda.gradoV E y x := by
  unfold carga GrafoBanda.gradoV GrafoBanda.V
  rw [sum_image,mul_sum]
  · apply sum_congr rfl; intro e he
    simp only [masa,(mem_filter.mp he).2]
  · intro a ha b hb h; exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
private theorem proporcion_total (E : Grupo) (y : ℕ) (v : Arista → ℕ) :
    ∑ x∈E.image v, proporcion E y v x ≤ 1 := by
  simp only [proporcion,←sum_div]
  change total E y v / total E y v ≤ 1
  by_cases h : total E y v=0 <;> simp [h]
theorem bajas_lado (E : Grupo) (y : ℕ) (v : Arista → ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∑ e∈bajas E y v q, masa y e ≤ q := by
  let C := bajas E y v q
  have sub : C ⊆ E := filter_subset _ _
  calc
    _ = ∑ x∈E.image v, ∑ e∈C.filter (fun e => v e=x), masa y e :=
      (sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem v (sub he)) _).symm
    _ ≤ ∑ x∈E.image v, q*proporcion E y v x := by
      apply sum_le_sum; intro x _
      by_cases h : carga E y v x < q*proporcion E y v x
      · exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub) (fun e _ _ => nn y e)).trans h.le
      · have hempty : C.filter (fun e => v e=x)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro e he
          obtain ⟨he,ex⟩ := mem_filter.mp he
          exact h (ex ▸ (mem_filter.mp he).2)
        rw [hempty,sum_empty]
        apply mul_nonneg hq
        apply div_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        exact sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ q := by rw [←mul_sum]; simpa using mul_le_mul_of_nonneg_left (proporcion_total E y v) hq
theorem altas_lado (E : Grupo) (y : ℕ) (v : Arista → ℕ) (q : ℝ) :
    q * ∑ x∈altas E y v q, proporcion E y v x ≤ ∑ e∈E, masa y e := by
  rw [mul_sum,←completa E y v]
  apply (sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)).trans
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro x _ _; exact sum_nonneg (fun e _ => nn y e)
def bajasGrupo (E : Grupo) (y : ℕ) (q : ℝ) : Grupo :=
  bajas E y Prod.fst q ∪ bajas E y Prod.snd q
theorem bajas_total {ι : Type*} (I : Finset ι) (E : ι → Grupo) (y : ι → ℕ)
    (w : ι → ℝ) {M H : ℝ} (hm : 0 ≤ M) (hh : 0<H) (wn : ∀ g∈I, 0 ≤ w g) :
    masaTotal I y (fun g => bajasGrupo (E g) (y g) (M/H*w g)) ≤ (2*M/H)*∑ g∈I,w g := by
  unfold masaTotal
  rw [mul_sum]
  apply sum_le_sum; intro g hg
  let q := M/H*w g
  have qp : 0 ≤ q := mul_nonneg (div_nonneg hm hh.le) (wn g hg)
  have ha := bajas_lado (E g) (y g) Prod.fst qp
  have hb := bajas_lado (E g) (y g) Prod.snd qp
  have un : (∑ e∈bajasGrupo (E g) (y g) q, masa (y g) e)  ≤
      (∑ e∈bajas (E g) (y g) Prod.fst q, masa (y g) e) +
      ∑ e∈bajas (E g) (y g) Prod.snd q, masa (y g) e :=
    (le_add_of_nonneg_right (sum_nonneg (fun e _ => nn (y g) e))).trans_eq sum_union_inter
  calc
    _ ≤ q+q := un.trans (add_le_add ha hb)
    _ = _ := by dsimp [q]; ring
private theorem momento_no_negativo (y x : ℕ) : 0 ≤ momento y x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg x)
private theorem momento_sub (E C : Grupo) (sub : C⊆E) (y : ℕ) (v : Arista → ℕ) :
    (∑ x∈C.image v, momento y x) ≤ total E y v :=
  sum_le_sum_of_subset_of_nonneg (image_subset_image sub) (fun x _ _ => momento_no_negativo y x)
theorem momento_alto (E C : Grupo) (sub : C⊆E) (y : ℕ) (v : Arista → ℕ)
    {q : ℝ} (hq : 0 ≤ q) (alto : C.image v ⊆ altas E y v q) :
    q * ∑ x∈C.image v, momento y x ≤ total E y v * ∑ e∈E, masa y e := by
  let T := total E y v
  have tn : 0 ≤ T := sum_nonneg (fun x _ => momento_no_negativo y x)
  have cn : 0 ≤ ∑ x∈C.image v, momento y x := sum_nonneg (fun x _ => momento_no_negativo y x)
  have step := (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg alto
    (fun x _ _ => div_nonneg (momento_no_negativo y x) tn)) hq).trans (altas_lado E y v q)
  by_cases hz : T=0
  · have cap := momento_sub E C sub y v
    change (∑ x∈C.image v,momento y x) ≤ T at cap
    have eq : (∑ x∈C.image v,momento y x)=0 := le_antisymm (cap.trans_eq hz) cn
    simp [eq,show total E y v=0 from hz]
  · simp only [←sum_div,mul_div_assoc'] at step
    change q*(∑ x∈C.image v,momento y x)/T ≤ _ at step
    exact ((div_le_iff₀ (lt_of_le_of_ne tn (Ne.symm hz))).mp step).trans_eq (mul_comm _ T)
end
end Erdos425.AuditoriaTernas.ReferenciasObservadas
end
section
namespace Erdos425.AuditoriaTernas.SumaExcepciones
open Finset PreimagenesEtapa MarcasGrupos ReferenciasObservadas
noncomputable section
theorem dos_cotas {m k r b : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (ar : m^3 ≤ k^3*r) (ab : m^3 ≤ k^3*b) :
    m ≤ k*r^(1/6:ℝ)*b^(1/6:ℝ) := by
  have both := mul_le_mul ar ab (pow_nonneg hm 3) (mul_nonneg (pow_nonneg hk 3) hr)
  have pr (x : ℝ) (hx : 0 ≤ x) : (x^(1/6:ℝ))^6=x := by
    rw [←Real.rpow_mul_natCast hx]; norm_num
  apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by positivity)
  rw [mul_pow,mul_pow,pr r hr,pr b hb]
  nlinarith only [both]
end
end Erdos425.AuditoriaTernas.SumaExcepciones
end
section
namespace Erdos425.AuditoriaTernas.PresupuestoAfinado
open Finset GrafoBanda Amortiguacion PesoCociente
open Particion (Paso)
private theorem mantener_media {b L M l m U V u v : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (izq : u*L ≤ U*l) (der : v*M ≤ V*m)
    (original : U*M + L*V ≤ b*(L*M)) : u*m + l*v ≤ b*(l*m) := by
  have comparacion : (u*m+l*v)*(L*M) ≤ b*(l*m)*(L*M) := by
    calc
      _ = (u*L)*(m*M) + (v*M)*(l*L) := by ring
      _ ≤ (U*l)*(m*M) + (V*m)*(l*L) :=
        add_le_add (mul_le_mul_of_nonneg_right izq (mul_nonneg hm hM.le))
                   (mul_le_mul_of_nonneg_right der (mul_nonneg hl hL.le))
      _ = (U*M+L*V)*(l*m) := by ring
      _ ≤ (b*(L*M))*(l*m) := mul_le_mul_of_nonneg_right original (mul_nonneg hl hm)
      _ = _ := by ring
  exact le_of_not_gt (fun contra =>
    (not_lt_of_ge comparacion) (mul_lt_mul_of_pos_right contra (mul_pos hL hM)))
theorem recta_inicial (s : ℕ) : 2 - (s:ℝ) ≤ 2*(1/2:ℝ)^s := by
  by_cases h : s < 2
  · interval_cases s <;> norm_num
  · have h2 : (2:ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    exact (sub_nonpos.mpr h2).trans (by positivity)
private theorem retencion {α : Type*} (D : Finset α) (w : α → ℝ) (s : α → ℕ)
    (M b : ℝ) (hb : b ≤ 2) (hw : ∀ x ∈ D, 0 ≤ w x)
    (distintas : 49*M ≤ 64*∑ x ∈ D, w x)
    (momento : (∑ x ∈ D, w x*(s x:ℝ)) ≤ b*∑ x ∈ D, w x) :
    (49*(2-b))*M ≤ 128*∑ x ∈ D, w x*(1/2:ℝ)^(s x) := by
  have c : (∑ x ∈ D, (2*w x-w x*(s x:ℝ))) ≤
      ∑ x ∈ D, 2*(w x*(1/2:ℝ)^(s x)) := by
    apply sum_le_sum
    intro x hx
    nlinarith only [mul_le_mul_of_nonneg_left (recta_inicial (s x)) (hw x hx)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at c
  have q := mul_le_mul_of_nonneg_left distintas (sub_nonneg.mpr hb)
  linarith
theorem central_parametrica {α β : Type*} [DecidableEq α] [DecidableEq β]
    (b : ℝ) (hb : b ≤ 2) (U : Finset α) (V : Finset β) (u : α) (v : β) (hu : u ∈ U) (hv : v ∈ V)
    (f : α → ℝ) (g : β → ℝ) (s : α → ℕ) (t : β → ℕ)
    (hf : ∀ x ∈ U, 0 ≤ f x) (hg : ∀ y ∈ V, 0 ≤ g y)
    (fu : f u ≤ 1) (gv : g v ≤ 1)
    (gradoU : 8 ≤ ∑ x ∈ U, f x) (gradoV : 8 ≤ ∑ y ∈ V, g y)
    (maxU : ∀ x ∈ U, s x ≤ s u) (maxV : ∀ y ∈ V, t y ≤ t v)
    (esperanza : (∑ x ∈ U, ∑ y ∈ V, f x*g y*((s x : ℝ)+(t y : ℝ))) ≤
      b*((∑ x ∈ U, f x)*(∑ y ∈ V, g y))) :
    (49*(2-b))*((∑ x ∈ U, f x)*(∑ y ∈ V, g y)) ≤
      128*∑ x ∈ U.erase u, ∑ y ∈ V.erase v, f x*g y*(1/2 : ℝ)^(s x+t y) := by
  let I := U.erase u
  let J := V.erase v
  have hi : ∀ x ∈ I, 0 ≤ f x := fun x hx => hf x (mem_of_mem_erase hx)
  have hj : ∀ y ∈ J, 0 ≤ g y := fun y hy => hg y (mem_of_mem_erase hy)
  have restU : (∑ x ∈ U, f x) - f u = ∑ x ∈ I, f x := by
    have h := sum_erase_add U f hu
    dsimp [I]
    linarith
  have restV : (∑ y ∈ V, g y) - g v = ∑ y ∈ J, g y := by
    have h := sum_erase_add V g hv
    dsimp [J]
    linarith
  have carga := masa_sin_retrocesos gradoU gradoV fu gv
  rw [restU, restV] at carga
  have recU := quitar_maximo U u hu f (fun x => (s x : ℝ)) hf
    (fun x hx => by exact_mod_cast maxU x hx)
  have recV := quitar_maximo V v hv g (fun y => (t y : ℝ)) hg
    (fun y hy => by exact_mod_cast maxV y hy)
  rw [momento_producto] at esperanza
  have cond := mantener_media (by linarith : 0 < ∑ x ∈ U, f x)
    (by linarith : 0 < ∑ y ∈ V, g y) (sum_nonneg hi) (sum_nonneg hj)
    recU recV esperanza
  have m : (∑ z ∈ I ×ˢ J, f z.1 * g z.2) =
      (∑ x ∈ I, f x)*(∑ y ∈ J, g y) := by
    rw [sum_product, sum_mul]
    simp only [mul_sum]
  have cond' : (∑ z ∈ I ×ˢ J, (f z.1*g z.2)*((s z.1+t z.2 : ℕ) : ℝ)) ≤
      b*∑ z ∈ I ×ˢ J, f z.1*g z.2 := by
    rw [m, sum_product]
    simp only [Nat.cast_add]
    rw [momento_producto]
    exact cond
  have fin := retencion (I ×ˢ J) (fun z => f z.1*g z.2)
    (fun z => s z.1+t z.2) ((∑ x ∈ U, f x)*(∑ y ∈ V, g y)) b hb
    (fun z hz => mul_nonneg (hi _ (mem_product.mp hz).1) (hj _ (mem_product.mp hz).2))
    (by rw [m]; exact carga) cond'
  rw [sum_product] at fin
  exact fin
private theorem peso_no_negativo (y x : ℕ) : (0:ℝ) ≤ peso y x := by
  exact_mod_cast (show (0:ℚ) ≤ peso y x by unfold peso; positivity)
private theorem peso_hasta_uno (y x : ℕ) : (peso y x : ℝ) ≤ 1 := by
  have hi : peso y x ≤ 1 := by
    unfold peso
    apply pow_le_one₀ <;> norm_num
  exact_mod_cast hi
private theorem arista {A : Finset ℕ} {E : Finset (ℕ × ℕ)} (b : ℝ) (hb : b ≤ 2) (Y y : ℕ) (e : ℕ × ℕ)
    (he : e ∈ E) (et : ∀ q ∈ E, q.1*q.2∈A) (sq : ∀ a ∈ A, Squarefree a)
    (gu : 8 ≤ gradoU E y e.2) (gv : 8 ≤ gradoV E y e.1)
    (avg : momento E Y y e ≤ b*(gradoU E y e.2*gradoV E y e.1)) :
    (49*(2-b))*(gradoU E y e.2*gradoV E y e.1) ≤
      128*∑ x ∈ (U E e.2).erase e.1, ∑ w ∈ (V E e.1).erase e.2, masa Y y ⟨x,e.2,e.1,w⟩ := by
  obtain ⟨u,v⟩ := e
  have sb := sq _ (et _ he)
  have un := sb.of_mul_left.ne_zero
  have vn := sb.of_mul_right.ne_zero
  let s := fun x : ℕ => (mayores Y (Nat.gcd x u)).card
  let t := fun w : ℕ => (mayores Y (Nat.gcd v w)).card
  have xn (x) (hx : x ∈ U E v) : x ≠ 0 := (sq _ (et _ (mem_U.mp hx))).of_mul_left.ne_zero
  have wn (w) (hw : w ∈ V E u) : w ≠ 0 := (sq _ (et _ (mem_V.mp hw))).of_mul_right.ne_zero
  have cnt (x) (hx : x ∈ U E v) (w) (hw : w ∈ V E u) :
      grandes Y (x*v) (u*v) (u*w) = s x+t w :=
    PesoCociente.grandes_camino _ _ _ _ _ (xn x hx) vn un (wn w hw) (Nat.coprime_of_squarefree_mul sb)
  have hmax (w) (hw : w ∈ V E u) : t w ≤ t v := by
    simpa only [t,Nat.gcd_comm v w] using PesoCociente.maximo_brazo Y w v (wn w hw) vn
  have eqmom : momento E Y y (u,v) =
      ∑ x ∈ U E v, ∑ w ∈ V E u, (peso y x : ℝ)*(peso y w : ℝ)*((s x:ℝ)+(t w:ℝ)) := by
    unfold momento
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro w hw
    simp only [cnt x hx w hw,Nat.cast_add]
  rw [eqmom] at avg
  have r := central_parametrica b hb (U E v) (V E u) u v (mem_U.mpr he) (mem_V.mpr he)
    (fun x => (peso y x : ℝ)) (fun w => (peso y w : ℝ)) s t
    (fun x _ => peso_no_negativo y x) (fun w _ => peso_no_negativo y w)
    (peso_hasta_uno y u) (peso_hasta_uno y v) gu gv
    (fun x hx => PesoCociente.maximo_brazo Y x u (xn x hx) un) hmax avg
  convert r using 1
  congr 1
  apply congrArg (fun q : ℝ => 128*q)
  apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro w hw
  simp only [masa,cnt x (mem_of_mem_erase hx) w (mem_of_mem_erase hw)]
end Erdos425.AuditoriaTernas.PresupuestoAfinado
end
section
namespace Erdos425.AuditoriaTernas.CruceExcepciones
open Finset PreimagenesEtapa
open GrafoBanda (U V gradoU gradoV)
open ReferenciasObservadas (momento total altas)
noncomputable section
abbrev Aristas := Finset Arista
def masaDe (C : Aristas) (y : ℕ) := ∑ e∈C, PreimagenesEtapa.masa y e
def caminosDe (E C : Aristas) (y : ℕ) := ∑ e∈C, gradoU E y e.2 * gradoV E y e.1
private theorem pesoNN (y x : ℕ) : (0:ℝ) ≤ peso y x := by unfold peso; positivity
private theorem masaNN (C : Aristas) (y : ℕ) : 0 ≤ masaDe C y :=
  sum_nonneg (fun _ _ => mul_nonneg (pesoNN y _) (pesoNN y _))
private theorem caminosNN (E C : Aristas) (y : ℕ) : 0 ≤ caminosDe E C y :=
  sum_nonneg (fun _ _ => mul_nonneg (sum_nonneg (fun _ _ => pesoNN y _)) (sum_nonneg (fun _ _ => pesoNN y _)))
private theorem grado_por_fibra_U (E : Finset (ℕ × ℕ)) (y v : ℕ) :
    ∑ e ∈ E.filter (fun e => e.2=v), (peso y e.1 : ℝ) = gradoU E y v := by
  rw [gradoU,U,sum_image]
  intro e he d hd eq
  exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm)
private theorem grado_por_fibra_V (E : Finset (ℕ × ℕ)) (y u : ℕ) :
    ∑ e ∈ E.filter (fun e => e.1=u), (peso y e.2 : ℝ) = gradoV E y u := by
  rw [gradoV,V,sum_image]
  intro e he d hd eq
  exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) eq
theorem cubo_local (E C : Aristas) (N y : ℕ) (sub : C⊆E)
    (banda : ∀ e∈C,N<2*(e.1*e.2) ∧ e.1*e.2 ≤ N)
    (gu : ∀ e∈C,0 < gradoU E y e.2) (gv : ∀ e∈C,0 < gradoV E y e.1) :
    (masaDe C y)^3 ≤ caminosDe E C y * total C y Prod.snd * (N*total C y Prod.fst) := by
  let B := caminosDe E C y
  let posCoord := fun n : ℕ => (max 1 n : ℕ)
  have pos (e : ℕ × ℕ) (he : e ∈ C) : 1 ≤ e.1 ∧ 1 ≤ e.2 := by
    have hn : 0 < e.1*e.2 := by have := (banda e he).1; omega
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne'),Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')⟩
  have nn (x : ℕ) : (0:ℝ) ≤ peso y x := by
    exact_mod_cast (show (0:ℚ) ≤ peso y x by unfold peso; positivity)
  have positivo (x : ℕ) : (0:ℝ) < posCoord x := by
    exact_mod_cast (show 0 < max 1 x from lt_of_lt_of_le (by decide) (le_max_left ..))
  have cap (e : ℕ × ℕ) (he : e ∈ C) : (posCoord e.1:ℝ)*posCoord e.2 ≤ N := by
    have ⟨hu,hv⟩ := pos e he
    simpa [posCoord,max_eq_right hu,max_eq_right hv] using
      (show (e.1:ℝ)*e.2 ≤ N by exact_mod_cast (banda e he).2)
  have bound : (∑ e ∈ C, gradoU E y e.2*gradoV E y e.1) ≤ 2*(B/2) := by
    rw [show 2*(B/2)=B by ring]; exact le_rfl
  have hol := Caminos.holder_aristas E C sub (fun x => (peso y x:ℝ)) (fun x => (posCoord x:ℝ))
    (gradoV E y) (fun x => (peso y x:ℝ)) (fun x => (posCoord x:ℝ)) (gradoU E y)
    nn nn positivo positivo (Nat.cast_nonneg N)
    (by intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; linarith [gu e he])
    (by intro u hu; obtain ⟨e,he,rfl⟩ := mem_image.mp hu; linarith [gv e he])
    (fun v _ => (grado_por_fibra_U E y v).le) (fun u _ => (grado_por_fibra_V E y u).le)
    cap bound
  have coord (p : ℕ × ℕ → ℕ) (hp : ∀ e ∈ C, 1 ≤ p e) :
      (∑ x ∈ C.image p, (peso y x:ℝ)^2/(posCoord x:ℝ)) =
      ∑ x ∈ C.image p, (peso y x:ℝ)^2/x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    simp [posCoord,max_eq_right (hp e he)]
  rw [show 2*(B/2)=B by ring,coord Prod.snd (fun e he => (pos e he).2),
    coord Prod.fst (fun e he => (pos e he).1)] at hol
  exact hol
structure Marca where
  izq : Finset ℕ
  der : Finset ℕ
def pasa (m : Marca) (e : Arista) : Prop := e.1∈m.izq ∨ e.2∈m.der
instance (m : Marca) (e : Arista) : Decidable (pasa m e) := inferInstanceAs (Decidable (_ ∨ _))
def seleccion (C : Aristas) (a b : Marca) := C.filter (fun e => pasa a e ∧ pasa b e)
def clase (a b : Marca) (e : Arista) : Bool × Bool := (decide (e.1∈a.izq),decide (e.1∈b.izq))
def claves (F : Aristas) (a b : Marca) := F.image (clase a b)
def fibra (F : Aristas) (a b : Marca) (i : Bool × Bool) := F.filter (fun e => clase a b e=i)
private theorem momNN (y x : ℕ) : 0 ≤ momento y x := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
def marcado (E : Aristas) (y : ℕ) (v : Arista → ℕ) (S : Finset ℕ) :=
  ∑ x∈(E.image v)∩S, momento y x
def productoMarcado (E : Aristas) (y : ℕ) (m : Marca) :=
  max (total E y Prod.snd * marcado E y Prod.fst m.izq)
      (marcado E y Prod.snd m.der * total E y Prod.fst)
private theorem cap (E C : Aristas) (y : ℕ) (h : C⊆E) (m : Marca)
    (lado : C.image Prod.fst ⊆ m.izq ∨ C.image Prod.snd ⊆ m.der) :
    total C y Prod.snd * total C y Prod.fst ≤ productoMarcado E y m := by
  have normal (v : Arista→ℕ) : total C y v ≤ total E y v :=
    sum_le_sum_of_subset_of_nonneg (image_subset_image h) (fun x _ _ => momNN y x)
  have mar (v : Arista→ℕ) (s : Finset ℕ) (hs : C.image v⊆s) : total C y v ≤ marcado E y v s :=
    sum_le_sum_of_subset_of_nonneg (subset_inter (image_subset_image h) hs) (fun x _ _ => momNN y x)
  have nn (D : Aristas) (v : Arista→ℕ) : 0 ≤ total D y v := sum_nonneg (fun x _ => momNN y x)
  rcases lado with hi | hd
  · apply le_trans _ (le_max_left _ _)
    exact mul_le_mul (normal _) (mar _ _ hi) (nn C _) (nn E _)
  · apply le_trans _ (le_max_right _ _)
    exact mul_le_mul (mar _ _ hd) (normal _) (nn C _) (sum_nonneg (fun x _ => momNN y x))
private theorem lado_fijo (D : Aristas) (m : Marca) (b : Bool)
    (fijo : ∀ e∈D, decide (e.1∈m.izq)=b) (hm : ∀ e∈D,pasa m e) :
    D.image Prod.fst ⊆ m.izq ∨ D.image Prod.snd ⊆ m.der := by
  cases b with
  | false =>
    right; intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hm e he).resolve_left (of_decide_eq_false (fijo e he))
  | true =>
    left; intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact of_decide_eq_true (fijo e he)
theorem caminos_compartidos (E C : Aristas) (N y : ℕ) (a b : Marca) (sub : C⊆E)
    (banda : ∀ e∈C,N<2*(e.1*e.2) ∧ e.1*e.2 ≤ N)
    (gu : ∀ e∈C,0 < gradoU E y e.2) (gv : ∀ e∈C,0 < gradoV E y e.1) :
    let F := seleccion C a b
    (masaDe F y)^3 ≤ ((claves F a b).card:ℝ)^2 * caminosDe E F y *
      (N * min (productoMarcado E y a) (productoMarcado E y b)) := by
  dsimp only
  let F := seleccion C a b
  let I := claves F a b
  let D := fibra F a b
  let Z := (N:ℝ)*min (productoMarcado E y a) (productoMarcado E y b)
  have sc : F ⊆ C := filter_subset _ _
  have part (f : Arista→ℝ) : (∑ i∈I,∑ e∈D i,f e) = ∑ e∈F,f e :=
    sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem _ he) _
  have bound (i : Bool×Bool) : (masaDe (D i) y)^3 ≤ caminosDe E (D i) y * Z := by
    have sf : D i⊆F := filter_subset _ _
    have cc := sf.trans sc
    have h := cubo_local E (D i) N y (cc.trans sub) (fun e he => banda e (cc he))
      (fun e he => gu e (cc he)) (fun e he => gv e (cc he))
    have h1 := lado_fijo (D i) a i.1 (fun e he => congrArg Prod.fst (mem_filter.mp he).2)
      (fun e he => (mem_filter.mp (sf he)).2.1)
    have h2 := lado_fijo (D i) b i.2 (fun e he => congrArg Prod.snd (mem_filter.mp he).2)
      (fun e he => (mem_filter.mp (sf he)).2.2)
    have prod := le_min (cap E (D i) y (cc.trans sub) a h1) (cap E (D i) y (cc.trans sub) b h2)
    calc
      _ ≤ _ := h
      _ = caminosDe E (D i) y * (N*(total (D i) y Prod.snd*total (D i) y Prod.fst)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg _)) (caminosNN _ _ _)
  have hol := Caminos.holder_cubico I (fun i => masaDe (D i) y) (fun i => (masaDe (D i) y)^3)
    (fun _ => 1) (fun _ => 1) (fun i _ => pow_nonneg (masaNN _ _) _)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun i _ => by ring)
  have hsum := sum_le_sum (fun i (_ : i∈I) => bound i)
  have idM : (∑ i∈I,masaDe (D i) y)=masaDe F y := part _
  have idP : (∑ i∈I,caminosDe E (D i) y)=caminosDe E F y := part _
  rw [idM] at hol
  simp only [sum_const,nsmul_eq_mul,mul_one] at hol
  rw [←sum_mul,idP] at hsum
  calc
    _ ≤ _ := hol
    _ ≤ ((caminosDe E F y)*Z)*(I.card:ℝ)*I.card := by gcongr
    _ = _ := by ring
theorem numero_clases (F : Aristas) (a b : Marca) : (claves F a b).card ≤ 4 := by
  simpa using card_le_univ (claves F a b)
theorem productoNN (E : Aristas) (y : ℕ) (m : Marca) : 0 ≤ productoMarcado E y m :=
  (mul_nonneg (sum_nonneg (fun x _ => momNN y x)) (sum_nonneg (fun x _ => momNN y x))).trans (le_max_left _ _)
def coste (E C : Aristas) (N y : ℕ) (a b : Marca) : ℝ :=
  (((claves (seleccion C a b) a b).card:ℝ)^2*caminosDe E (seleccion C a b) y*
    (N*min (productoMarcado E y a) (productoMarcado E y b)))^(1/3:ℝ)
end
end Erdos425.AuditoriaTernas.CruceExcepciones
end
section
namespace Erdos425.AuditoriaTernas.AltasAgregadas
open Finset CruceExcepciones
open GrafoBanda (gradoU gradoV)
open ReferenciasObservadas (total)
noncomputable section
def marcaAlta (E : Aristas) (y : ℕ) (q : ℝ) : Marca :=
  ⟨ReferenciasObservadas.altas E y Prod.fst q,ReferenciasObservadas.altas E y Prod.snd q⟩
private theorem masaNN (E : Aristas) (y : ℕ) : 0 ≤ masaDe E y :=
  sum_nonneg (fun e _ => by unfold PreimagenesEtapa.masa peso; positivity)
private theorem totalNN (E : Aristas) (y : ℕ) (v : PreimagenesEtapa.Arista→ℕ) : 0 ≤ total E y v :=
  sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg x))
private theorem caminosNN (E C : Aristas) (y : ℕ) : 0 ≤ caminosDe E C y :=
  sum_nonneg (fun e _ => by unfold gradoU gradoV peso; positivity)
private theorem momento_alto (E : Aristas) (y : ℕ) (q : ℝ) (hq : 0≤q) (v : PreimagenesEtapa.Arista→ℕ) :
    q*marcado E y v (ReferenciasObservadas.altas E y v q) ≤ total E y v*masaDe E y := by
  let S := ReferenciasObservadas.altas E y v q
  let D := E.filter (fun e => v e∈S)
  have id : D.image v=E.image v ∩ S := by
    ext n; simp only [D,mem_image,mem_filter,mem_inter]; constructor
    · rintro ⟨e,⟨he,hs⟩,rfl⟩; exact ⟨⟨e,he,rfl⟩,hs⟩
    · rintro ⟨⟨e,he,rfl⟩,hs⟩; exact ⟨e,⟨he,hs⟩,rfl⟩
  have h := ReferenciasObservadas.momento_alto E D (filter_subset _ _) y v hq
    (show D.image v ⊆ S by rw [id]; exact inter_subset_right)
  rw [id] at h
  exact h
theorem producto_alto (E : Aristas) (y : ℕ) {q : ℝ} (hq : 0 < q) :
    productoMarcado E y (marcaAlta E y q) ≤ (total E y Prod.snd*total E y Prod.fst)*(masaDe E y/q) := by
  let W := masaDe E y
  have side (v : PreimagenesEtapa.Arista→ℕ) : marcado E y v (ReferenciasObservadas.altas E y v q) ≤ total E y v*(W/q) := by
    rw [←mul_div_assoc,le_div_iff₀ hq,mul_comm _ q]; exact momento_alto E y q hq.le v
  apply max_le
  · calc
      _ ≤ total E y Prod.snd*(total E y Prod.fst*(W/q)) := mul_le_mul_of_nonneg_left (side _) (totalNN ..)
      _ = _ := by ring
  · calc
      _ ≤ (total E y Prod.snd*(W/q))*total E y Prod.fst := mul_le_mul_of_nonneg_right (side _) (totalNN ..)
      _ = _ := by ring
def factor (P Z : ℝ) (N : ℕ) := (16*P*N*Z)^(1/3:ℝ)
theorem cotas_de_grupo (E C : Aristas) (y N : ℕ) (cola : Marca) {q P Z r : ℝ}
    (hq : 0<q) (pn : 0≤P) (zn : 0≤Z) (rn : 0≤r)
    (sub : C⊆E) (banda : ∀ e∈C,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (gu : ∀ e∈C,0 < gradoU E y e.2) (gv : ∀ e∈C,0 < gradoV E y e.1)
    (cp : caminosDe E C y ≤ P) (ct : total E y Prod.snd*total E y Prod.fst ≤ Z)
    (cr : productoMarcado E y cola ≤ Z*r) :
    masaDe (seleccion C cola (marcaAlta E y q)) y ≤
      factor P Z N*r^(1/6:ℝ)*(masaDe E y/q)^(1/6:ℝ) := by
  let b := marcaAlta E y q
  let F := seleccion C cola b
  have incl : F⊆C := filter_subset _ _
  have cc : caminosDe E F y ≤ P :=
    (sum_le_sum_of_subset_of_nonneg incl (fun e _ _ => by unfold gradoU gradoV peso; positivity)).trans cp
  have nn : (0:ℝ) ≤ 16*P*N*Z := by positivity
  have cube : (factor P Z N)^3=16*P*N*Z := by
    rw [factor,←Real.rpow_mul_natCast nn]; norm_num
  have n : ((claves F cola b).card:ℝ) ≤ 4 := by exact_mod_cast numero_clases F cola b
  have ns : ((claves F cola b).card:ℝ)^2 ≤ 16 := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) n 2).trans_eq (by norm_num)
  have base (h : ℝ) (cap : min (productoMarcado E y cola) (productoMarcado E y b) ≤ Z*h) :
      (masaDe F y)^3 ≤ (factor P Z N)^3*h := by
    apply (caminos_compartidos E C N y cola b sub banda gu gv).trans
    rw [cube]
    calc
      _ ≤ (16*P)*(N*(Z*h)) := mul_le_mul
        (mul_le_mul ns cc (caminosNN E F y) (by norm_num)) (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg N))
        (mul_nonneg (Nat.cast_nonneg _) (le_min (productoNN ..) (productoNN ..))) (by positivity)
      _ = _ := by ring
  have wn := div_nonneg (masaNN E y) hq.le
  exact SumaExcepciones.dos_cotas (masaNN F y) (Real.rpow_nonneg nn _) rn wn
    (base r ((min_le_left ..).trans cr)) (base _ ((min_le_right ..).trans
      ((producto_alto E y hq).trans (mul_le_mul_of_nonneg_right ct wn))))
end
end Erdos425.AuditoriaTernas.AltasAgregadas
end
section
namespace Erdos425.AuditoriaTernas.SerieDelCruce
open Finset
noncomputable section
def base (j : ℕ) := ((2:ℝ)^j*(1+j))^(1/3:ℝ)
def x (j : ℕ) := (2:ℝ)^j/48
def termino (j : ℕ) := if j=4 then base 4 else if 5 ≤ j then base j*Real.exp (-x j) else 0
private theorem base_cubo (j : ℕ) : (base j)^3=(2:ℝ)^j*(1+j) := by
  rw [base,←Real.rpow_mul_natCast (by positivity)]; norm_num
private theorem base_cuatro : base 4 ≤ 5 := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
  rw [base_cubo]; norm_num
private theorem polinomio (j : ℕ) (h : 5 ≤ j) : 125*(1+(j:ℝ)) ≤ ((2:ℝ)^j)^2 := by
  induction j,h using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ (2:ℝ) j]; push_cast
    nlinarith only [ih,show (5:ℝ) ≤ j by exact_mod_cast hj]
private theorem base_alta (j : ℕ) (h : 5 ≤ j) : base j ≤ (2:ℝ)^j/5 := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [base_cubo]
  nlinarith only [mul_le_mul_of_nonneg_left (polinomio j h) (by positivity : 0 ≤ (2:ℝ)^j)]
private theorem diferencia (a : ℝ) : a*Real.exp (-a) ≤ 2*(Real.exp (-a/2)-Real.exp (-a)) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a/2)) (Real.exp_pos (-a)).le
  rw [←Real.exp_add,show a/2+-a= -a/2 by ring] at h
  linarith
private theorem cola (j : ℕ) (h : 5 ≤ j) :
    termino j ≤ (96/5)*(Real.exp (-x j/2)-Real.exp (-x j)) := by
  rw [termino,if_neg (by omega),if_pos h]
  have eq : (2:ℝ)^j/5=48/5*x j := by unfold x; ring
  calc
    _ ≤ ((2:ℝ)^j/5)*Real.exp (-x j) := mul_le_mul_of_nonneg_right (base_alta j h) (Real.exp_pos _).le
    _ = (48/5)*(x j*Real.exp (-x j)) := by rw [eq]; ring
    _ ≤ (48/5)*(2*(Real.exp (-x j/2)-Real.exp (-x j))) :=
      mul_le_mul_of_nonneg_left (diferencia _) (by norm_num)
    _ = _ := by ring
private theorem parcial_j (n : ℕ) :
    ∑ j∈range (5+n),termino j ≤ 5+(96/5)*(Real.exp (-x 4)-Real.exp (-x (4+n))) := by
  induction n with
  | zero =>
    norm_num only [Nat.add_zero,sub_self,mul_zero,add_zero]
    simpa [sum_range_succ,termino] using base_cuatro
  | succ n ih =>
    rw [show 5+(n+1)=(5+n)+1 by omega,sum_range_succ]
    have c := cola (5+n) (by omega)
    have eq : -x (5+n)/2= -x (4+n) := by
      rw [show 5+n=(4+n)+1 by omega]; unfold x; rw [pow_succ]; ring
    rw [eq] at c
    rw [show 4+(n+1)=5+n by omega]; linarith
theorem suma_j (n : ℕ) : ∑ j∈range n,termino j ≤ 121/5 := by
  have nn (j : ℕ) : 0 ≤ termino j := by unfold termino base; split_ifs <;> positivity
  have ext : range n ⊆ range (5+n) := range_mono (by omega)
  have h := (sum_le_sum_of_subset_of_nonneg ext (fun j _ _ => nn j)).trans (parcial_j n)
  have pos : 0 ≤ x 4 := by unfold x; positivity
  have h4 : Real.exp (-x 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [Real.exp_pos (-x (4+n))]
private theorem escala {τ : ℝ} (i : ℕ) (hn : 0 ≤ τ) (ht : τ ≤ (1/2:ℝ)^i) :
    τ^(11/36:ℝ) ≤ (6/7:ℝ)^i := by
  rcases hn.eq_or_lt with hz | hp
  · subst τ; rw [Real.zero_rpow (by norm_num : (11/36:ℝ) ≠ 0)]; positivity
  have under : τ ≤ 1 := ht.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have root : (1/2:ℝ)^(1/4:ℝ) ≤ 6/7 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num
  calc
    _ ≤ τ^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_ge hp under (by norm_num)
    _ ≤ ((1/2:ℝ)^i)^(1/4:ℝ) := Real.rpow_le_rpow hn ht (by norm_num)
    _ = ((1/2:ℝ)^(1/4:ℝ))^i := by
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (i:ℝ),Real.rpow_mul_natCast (by norm_num)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) root i
private theorem suma_i (m : ℕ) : ∑ i∈range m,(6/7:ℝ)^i ≤ 7 := by
  have h := geom_sum_mul (6/7:ℝ) m
  have p : 0 ≤ (6/7:ℝ)^m := by positivity
  linarith
theorem uniforme (G : Finset (ℕ×ℕ)) (τ : ℕ×ℕ→ℝ) (m n : ℕ)
    (sub : G ⊆ range m ×ˢ range n) (cotas : ∀ g∈G,0 ≤ τ g ∧ τ g ≤ (1/2:ℝ)^g.1) :
    1+(∑ g∈G,(τ g)^(11/36:ℝ)*termino g.2) ≤ 852/5 := by
  have nn (j : ℕ) : 0 ≤ termino j := by unfold termino base; split_ifs <;> positivity
  have h : (∑ g∈G,(τ g)^(11/36:ℝ)*termino g.2) ≤ 7*(121/5) := calc
    _ ≤ ∑ g∈G,(6/7:ℝ)^g.1*termino g.2 := sum_le_sum (fun g hg =>
      mul_le_mul_of_nonneg_right (escala _ (cotas g hg).1 (cotas g hg).2) (nn _))
    _ ≤ ∑ g∈range m ×ˢ range n,(6/7:ℝ)^g.1*termino g.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => mul_nonneg (by positivity) (nn _))
    _ = (∑ i∈range m,(6/7:ℝ)^i)*(∑ j∈range n,termino j) := by rw [sum_product,sum_mul]; simp only [mul_sum]
    _ ≤ _ := mul_le_mul (suma_i m) (suma_j n) (sum_nonneg (fun j _ => nn j)) (by norm_num)
  linarith
theorem tau_del_tope {L t : ℝ} (i : ℕ) (lp : 0<L) (tope : t*(2:ℝ)^i ≤ L) :
    t/L ≤ (1/2:ℝ)^i := by
  rw [one_div_pow,div_le_div_iff₀ lp (by positivity)]
  simpa using tope
end
end Erdos425.AuditoriaTernas.SerieDelCruce
end
section
namespace Erdos425.AuditoriaTernas.AltasPorEscalas
open Finset CruceExcepciones AltasAgregadas
open GrafoBanda (gradoU gradoV)
open ReferenciasObservadas (total)
noncomputable section
end
end Erdos425.AuditoriaTernas.AltasPorEscalas
end
section
namespace Erdos425.AuditoriaTernas.GrafoBanda
open Finset PesoCociente
def franja (Z Y b : ℕ) := (hasta Y b).filter (Z < ·)
noncomputable def masaDiv (S : Finset ℕ) (y p : ℕ) : ℝ :=
  ∑ x ∈ S.filter (p ∣ ·), (peso y x : ℝ)
private theorem separa {Z Y a b c : ℕ} (ord : Z ≤ Y) (ha : a ≠ 0) (hb : b ≠ 0) :
    grandes Z a b c = grandes Y a b c +
      ((franja Z Y b).filter (fun p => p ∣ a ∧ p ∣ c)).card := by
  have hn : comunes a b c ≠ 0 := by
    exact Nat.gcd_ne_zero_left ha
  have eq : mayores Z (comunes a b c) = mayores Y (comunes a b c) ∪
      ((franja Z Y b).filter (fun p => p ∣ a ∧ p ∣ c)) := by
    ext p
    simp only [mayores, franja, hasta, mem_filter, mem_union]
    simp only [Nat.mem_primeFactors_of_ne_zero hn, Nat.mem_primeFactors_of_ne_zero hb]
    simp only [comunes, Nat.dvd_gcd_iff]
    grind
  have dis : Disjoint (mayores Y (comunes a b c))
      ((franja Z Y b).filter (fun p => p ∣ a ∧ p ∣ c)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact (not_lt_of_ge (mem_filter.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2) (mem_filter.mp h₁).2
  unfold grandes
  rw [eq,card_union_of_disjoint dis]
private theorem ventana (E : Finset (ℕ × ℕ)) {Z Y : ℕ} (y u v : ℕ)
    (ord : Z ≤ Y) (he : (u,v) ∈ E) (libres : ∀ q ∈ E, Squarefree (q.1*q.2)) :
    momento E Z y (u,v) = momento E Y y (u,v) +
      ∑ p ∈ franja Z Y (u*v), ∑ x ∈ U E v, ∑ w ∈ V E u,
        if p ∣ x*v ∧ p ∣ u*w then (peso y x:ℝ)*(peso y w:ℝ) else 0 := by
  have sq := libres (u,v) he
  unfold momento
  rw [sum_comm (s:=franja Z Y (u*v)) (t:=U E v)]
  rw [←sum_add_distrib]
  apply sum_congr rfl; intro x hx
  rw [sum_comm (s:=franja Z Y (u*v)) (t:=V E u), ←sum_add_distrib]
  apply sum_congr rfl; intro w _
  rw [separa ord (libres (x,v) (mem_U.mp hx)).ne_zero sq.ne_zero, Nat.cast_add, mul_add]
  congr 1
  rw [←sum_filter]
  simp [mul_comm]
private theorem divisor_un_lado {p u v : ℕ} (hp : p.Prime)
    (h : p ∣ u*v) (sq : Squarefree (u*v)) :
    (p ∣ u ∧ ¬p ∣ v) ∨ (p ∣ v ∧ ¬p ∣ u) := by
  have mutuo (pu : p ∣ u) (pv : p ∣ v) : False := by
    have hd := Nat.dvd_gcd pu pv
    rw [show Nat.gcd u v=1 from Nat.coprime_of_squarefree_mul sq] at hd
    exact hp.not_dvd_one hd
  rcases hp.dvd_mul.mp h with a|a
  · exact Or.inl ⟨a,mutuo a⟩
  · exact Or.inr ⟨a,fun b => mutuo b a⟩
theorem propagar_momento {E : Finset (ℕ × ℕ)} {Z Y y u v : ℕ} {δ : ℝ}
    (ord : Z ≤ Y) (he : (u,v) ∈ E) (libres : ∀ q ∈ E, Squarefree (q.1*q.2))
    (izq : ∀ p ∈ franja Z Y (u*v), p ∣ u → masaDiv (U E v) y p ≤ δ*gradoU E y v)
    (der : ∀ p ∈ franja Z Y (u*v), p ∣ v → masaDiv (V E u) y p ≤ δ*gradoV E y u) :
    momento E Z y (u,v) ≤ momento E Y y (u,v) +
      (franja Z Y (u*v)).card * δ * (gradoU E y v*gradoV E y u) := by
  rw [ventana E y u v ord he libres]
  apply add_le_add_right
  have nn (n : ℕ) : (0 : ℝ) ≤ peso y n := by
    exact_mod_cast (show 0 ≤ peso y n by unfold peso; positivity)
  have posU : 0 ≤ gradoU E y v := sum_nonneg (fun x _ => nn x)
  have posV : 0 ≤ gradoV E y u := sum_nonneg (fun w _ => nn w)
  calc
    _ ≤ ∑ _p ∈ franja Z Y (u*v), δ*(gradoU E y v*gradoV E y u) := by
      apply sum_le_sum; intro p hp
      obtain ⟨pp,div, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp hp).1).1
      rcases divisor_un_lado pp div (libres _ he) with ⟨pu,pv⟩|⟨pv,pu⟩
      · simp only [pp.dvd_mul, pu, pv, or_false, true_or, and_true]
        calc
          _ = masaDiv (U E v) y p * gradoV E y u := by
            rw [masaDiv,gradoV,sum_mul,sum_filter]
            apply sum_congr rfl; intro x _
            by_cases h : p ∣ x <;> simp [h, mul_sum]
          _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (izq p hp pu) posV
      · simp only [pp.dvd_mul, pu, pv, or_true, false_or, true_and]
        calc
          _ = gradoU E y v * masaDiv (V E u) y p := by
            rw [gradoU,masaDiv,sum_mul]
            apply sum_congr rfl; intro x _
            rw [mul_sum,sum_filter]
          _ ≤ _ := by
            calc
              _ ≤ gradoU E y v*(δ*gradoV E y u) := mul_le_mul_of_nonneg_left (der p hp pv) posU
              _ = _ := by ring
    _ = _ := by simp [mul_assoc]
private theorem momento_sin_primos {E : Finset (ℕ × ℕ)} {u v Y : ℕ} (y : ℕ)
    (sq : Squarefree (u*v)) (alto : u*v ≤ Y) :
    momento E Y y (u,v)=0 := by
  unfold momento
  apply sum_eq_zero; intro x _
  apply sum_eq_zero; intro w _
  have vacio : mayores Y (comunes (x*v) (u*v) (u*w)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,pd,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    have dv : p ∣ u*v := (Nat.dvd_gcd_iff.mp (Nat.dvd_gcd_iff.mp pd).2).1
    exact (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) dv).trans alto))
      (mem_filter.mp hp).2
  simp only [grandes, vacio, card_empty, Nat.cast_zero, mul_zero]
theorem momento_inicial {E : Finset (ℕ × ℕ)} {Z y u v : ℕ} {K : ℝ}
    (_hK : 0 < K) (he : (u,v) ∈ E) (libres : ∀ q ∈ E, Squarefree (q.1*q.2))
    (izq : ∀ p ∈ mayores Z (u*v), p ∣ u → masaDiv (U E v) y p ≤ gradoU E y v/K)
    (der : ∀ p ∈ mayores Z (u*v), p ∣ v → masaDiv (V E u) y p ≤ gradoV E y u/K) :
    momento E Z y (u,v) ≤ ((mayores Z (u*v)).card:ℝ)/K * (gradoU E y v*gradoV E y u) := by
  let Y := max Z (u*v)
  have hY : u*v ≤ Y := le_max_right _ _
  have hfr : franja Z Y (u*v) = mayores Z (u*v) := by
    ext p
    simp only [franja,hasta,mayores,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hp,lo⟩
      have div := (Nat.mem_primeFactors.mp hp).2.1
      exact ⟨⟨hp,(Nat.le_of_dvd (Nat.pos_of_ne_zero (libres _ he).ne_zero) div).trans hY⟩,lo⟩
  have h := propagar_momento (δ:=1/K) (y:=y) (le_max_left Z (u*v)) he libres
    (fun p hp pu => by simpa only [div_eq_inv_mul,mul_one] using izq p (hfr ▸ hp) pu)
    (fun p hp pv => by simpa only [div_eq_inv_mul,mul_one] using der p (hfr ▸ hp) pv)
  rw [momento_sin_primos y (libres _ he) hY, zero_add,hfr] at h
  simpa only [div_eq_mul_inv,one_mul] using h
private theorem desde_grados (S T : Finset ℕ) {p y : ℕ} {G G' H γ f v : ℝ}
    (hp : p.Prime) (py : p ≤ y) (hv : 0 < v) (hH : 0 < H) (hG : 0 < G)
    (libres : ∀ x ∈ S, Squarefree x)
    (imagen : ∀ x ∈ S, p ∣ x → x/p ∈ T)
    (grado : (∑ x ∈ T, (peso y x:ℝ)) = G')
    (bajo : (γ*f/v)/H ≤ G) (alto : G' ≤ H*(γ*(f/2)/((p:ℝ)*v))) :
    masaDiv S y p ≤ H^2/(4*(p:ℝ))*G := by
  let D := S.filter (p ∣ ·)
  have tr := masa_traslado hp py D T (fun x h => (mem_filter.mp h).2)
    (fun x h => libres x (mem_filter.mp h).1)
    (fun x h => imagen x (mem_filter.mp h).1 (mem_filter.mp h).2)
  have rr : 2*masaDiv S y p ≤ G' := by
    rw [←grado]
    change 2*(∑ x ∈ D, (peso y x:ℝ)) ≤ _
    exact_mod_cast tr
  have q := probabilidad_traslado hG hv (by exact_mod_cast hp.pos : 0 < (p:ℝ)) hH rr bajo alto
  exact (div_le_iff₀ hG).mp q
theorem momento_desde_grados {E : Finset (ℕ × ℕ)} {Z Y y u v : ℕ} {H z γu γv : ℝ}
    (orden : Z ≤ Y) (Yy : Y ≤ y) (hz : 0 < z) (hH : 0 < H)
    (corte : ∀ p ∈ franja Z Y (u*v), z ≤ (p:ℝ))
    (he : (u,v) ∈ E) (libres : ∀ q ∈ E, Squarefree (q.1*q.2))
    (gu : 0 < gradoU E y v) (gv : 0 < gradoV E y u)
    (bajoU : (γu*(peso y v:ℝ)/v)/H ≤ gradoU E y v)
    (bajoV : (γv*(peso y u:ℝ)/u)/H ≤ gradoV E y u)
    (trasU : ∀ p ∈ franja Z Y (u*v), p ∣ u → ∀ x ∈ U E v, p ∣ x → (x/p,p*v) ∈ E)
    (trasV : ∀ p ∈ franja Z Y (u*v), p ∣ v → ∀ w ∈ V E u, p ∣ w → (p*u,w/p) ∈ E)
    (altoU : ∀ p ∈ franja Z Y (u*v), p ∣ u →
      gradoU E y (p*v) ≤ H*(γu*((peso y v:ℝ)/2)/((p:ℝ)*v)))
    (altoV : ∀ p ∈ franja Z Y (u*v), p ∣ v →
      gradoV E y (p*u) ≤ H*(γv*((peso y u:ℝ)/2)/((p:ℝ)*u))) :
    momento E Z y (u,v) ≤ momento E Y y (u,v) +
      (franja Z Y (u*v)).card * (H^2/(4*z)) * (gradoU E y v*gradoV E y u) := by
  have su : Squarefree (u*v) := libres _ he
  have datos (p) (hp : p ∈ franja Z Y (u*v)) : p.Prime ∧ p ≤ y :=
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,
     (mem_filter.mp (mem_filter.mp hp).1).2.trans Yy⟩
  have mono (p) (hp : p ∈ franja Z Y (u*v)) : H^2/(4*(p:ℝ)) ≤ H^2/(4*z) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [corte p hp])
  apply propagar_momento orden he libres
  · intro p hp pu
    apply le_trans _ (mul_le_mul_of_nonneg_right (mono p hp) gu.le)
    exact desde_grados (U E v) (U E (p*v)) (datos p hp).1 (datos p hp).2
      (by exact_mod_cast Nat.pos_of_ne_zero su.of_mul_right.ne_zero) hH gu
      (fun x hx => (libres (x,v) (mem_U.mp hx)).of_mul_left)
      (fun x hx px => mem_U.mpr (trasU p hp pu x hx px)) rfl bajoU (altoU p hp pu)
  · intro p hp pv
    apply le_trans _ (mul_le_mul_of_nonneg_right (mono p hp) gv.le)
    exact desde_grados (V E u) (V E (p*u)) (datos p hp).1 (datos p hp).2
      (by exact_mod_cast Nat.pos_of_ne_zero su.of_mul_left.ne_zero) hH gv
      (fun w hw => (libres (u,w) (mem_V.mp hw)).of_mul_right)
      (fun w hw pw => mem_V.mpr (trasV p hp pv w hw pw)) rfl bajoV (altoV p hp pv)
end Erdos425.AuditoriaTernas.GrafoBanda
end
section
namespace Erdos425.AuditoriaTernas.DescensoGrafo
open Finset GrafoBanda PesoCociente
noncomputable def nivel (x : ℝ) : ℕ := ⌊Real.exp x⌋₊
structure Regular (E : Finset (ℕ × ℕ)) (y : ℕ) (e : ℕ × ℕ) (X X' : ℝ) : Prop where
  cuenta : (hasta (nivel X) (e.1*e.2)).card ≤ ⌈200*Real.log X⌉₊
  referencias : ∃ γu γv : ℝ,
    (γu*(peso y e.2:ℝ)/e.2)/X^100 ≤ gradoU E y e.2 ∧
    (γv*(peso y e.1:ℝ)/e.1)/X^100 ≤ gradoV E y e.1 ∧
    (∀ p ∈ franja (nivel X') (nivel X) (e.1*e.2), p ∣ e.1 →
      (∀ x ∈ U E e.2, p ∣ x → (x/p,p*e.2) ∈ E) ∧
      gradoU E y (p*e.2) ≤ X^100*(γu*((peso y e.2:ℝ)/2)/((p:ℝ)*e.2))) ∧
    (∀ p ∈ franja (nivel X') (nivel X) (e.1*e.2), p ∣ e.2 →
      (∀ w ∈ V E e.1, p ∣ w → (p*e.1,w/p) ∈ E) ∧
      gradoV E y (p*e.1) ≤ X^100*(γv*((peso y e.1:ℝ)/2)/((p:ℝ)*e.1)))
theorem paso_de_central {E : Finset (ℕ × ℕ)} {y u v : ℕ} {C X X' : ℝ}
    (hc : 0≤C) (activo : AbsorcionEtapa.umbral C ≤ X) (sig : X'=205*Real.log X)
    (corte : nivel X ≤ y) (he : (u,v) ∈ E)
    (libres : ∀ q ∈ E, Squarefree (q.1*q.2))
    (gu : 0<gradoU E y v) (gv : 0<gradoV E y u) (r : Regular E y (u,v) X X') :
    momento E (nivel X') y (u,v) ≤ momento E (nivel X) y (u,v) +
      ((⌈200*Real.log X⌉₊:ℝ)*(X^100)^2/(4*X^205))*(gradoU E y v*gradoV E y u) := by
  obtain ⟨lo,mitad,_,_⟩ := AbsorcionEtapa.controles hc activo
  rw [←sig] at lo mitad
  have xx : X'≤X := by linarith
  have hp : 0<X := by linarith
  have ord : nivel X'≤nivel X := Nat.floor_mono (Real.exp_le_exp.mpr xx)
  have ee : Real.exp X' = X^205 := by
    rw [sig,show (205:ℝ)*Real.log X=(205:ℕ)*Real.log X by norm_num,
      Real.exp_nat_mul, Real.exp_log hp]
  have bound (p) (h : p ∈ franja (nivel X') (nivel X) (u*v)) : X^205 ≤ (p:ℝ) := by
    rw [←ee]
    exact (Nat.lt_of_floor_lt (mem_filter.mp h).2).le
  obtain ⟨γu,γv,bu,bv,tu,tv⟩ := r.referencias
  have h := momento_desde_grados ord corte (pow_pos hp 205) (pow_pos hp 100) bound he libres gu gv
    bu bv (fun p h d => (tu p h d).1) (fun p h d => (tv p h d).1)
    (fun p h d => (tu p h d).2) (fun p h d => (tv p h d).2)
  have card : ((franja (nivel X') (nivel X) (u*v)).card:ℝ) ≤ (⌈200*Real.log X⌉₊:ℝ) := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans r.cuenta
  apply h.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg gu.le gv.le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right card (by positivity)
theorem incremento_medio {X C : ℝ} (a : AbsorcionEtapa.umbral C ≤ X) :
    (⌈200*Real.log X⌉₊:ℝ)*(X^100)^2/(4*X^205) ≤ 1/(2*X) := by
  have big : (205:ℝ)^4 ≤ X := (le_max_left _ _).trans a
  have hx : 16≤X := (by norm_num : (16:ℝ)≤205^4).trans big
  have pos : 0<X := by linarith
  have hl : 0≤Real.log X := Real.log_nonneg (by linarith)
  have ce := Nat.ceil_lt_add_one (show 0≤200*Real.log X by positivity)
  have lg := Real.log_le_sub_one_of_pos pos
  have h3 : (16:ℝ)^3 ≤ X^3 := pow_le_pow_left₀ (by norm_num) hx 3
  have b4 := mul_le_mul_of_nonneg_right h3 pos.le
  have hk : (⌈200*Real.log X⌉₊:ℝ) ≤ 2*X^4 := by nlinarith only [ce,lg,b4,hx]
  calc
    _ ≤ (2*X^4)*(X^100)^2/(4*X^205) := by
      gcongr
    _ = _ := by field_simp; ring
end Erdos425.AuditoriaTernas.DescensoGrafo
end
section
namespace Erdos425.AuditoriaTernas.Equilibrio
def masa {α : Type*} (w : α → ℝ) (l : List α) : ℝ := (l.map w).sum
@[simp] private theorem masa_append {α : Type*} (w : α → ℝ) (u v : List α) :
    masa w (u++v)=masa w u+masa w v := by simp [masa]
private def valido {α : Type*} (w : α → ℝ) (t : ℝ) (b : List α) : Prop :=
  b ≠ [] ∧ 0 ≤ masa w b ∧ masa w b ≤ t
private theorem unir {α : Type*} {w : α → ℝ} {a b : List α} {t : ℝ}
    (ha : valido w t a) (hb : valido w t b) (sum : masa w a+masa w b≤t) :
    valido w t (a++b) := by
  refine ⟨fun e => ha.1 (List.append_eq_nil_iff.mp e).1,?_,?_⟩
  · rw [masa_append]; exact add_nonneg ha.2.1 hb.2.1
  · rwa [masa_append]
private theorem resto_no_negativo {α : Type*} {w : α → ℝ} {t : ℝ}
    (bs : List (List α)) (ok : ∀ b ∈ bs, valido w t b) : 0≤ masa w bs.flatten := by
  induction bs with
  | nil => simp [masa]
  | cons b bs ih =>
    simp only [List.flatten_cons,masa_append]
    exact add_nonneg (ok b (by simp)).2.1 (ih fun a ha => ok a (List.mem_cons_of_mem _ ha))
private theorem fusion {α : Type*} (w : α → ℝ) (t : ℝ) (bs : List (List α))
    (ok : ∀ b ∈ bs, valido w t b) (total : masa w bs.flatten≤3*t) (largo : 5<bs.length) :
    ∃ cs : List (List α), cs.length<bs.length ∧ cs.flatten=bs.flatten ∧ ∀ b ∈ cs, valido w t b := by
  match bs with
  | a::b::c::d::e::f::r =>
    simp only [List.forall_mem_cons] at ok
    obtain ⟨ha,hb,hc,hd,he,hf,hr⟩ := ok
    have nr := resto_no_negativo r hr
    simp only [List.flatten_cons,masa_append] at total
    by_cases p : masa w a+masa w b≤t
    · refine ⟨(a++b)::c::d::e::f::r,by simp,by simp,?_⟩
      simpa only [List.forall_mem_cons] using And.intro (unir ha hb p) ⟨hc,hd,he,hf,hr⟩
    by_cases q : masa w c+masa w d≤t
    · refine ⟨a::b::(c++d)::e::f::r,by simp,by simp,?_⟩
      simpa only [List.forall_mem_cons] using And.intro ha ⟨hb,unir hc hd q,he,hf,hr⟩
    have s : masa w e+masa w f≤t := by linarith
    refine ⟨a::b::c::d::(e++f)::r,by simp,by simp,?_⟩
    simpa only [List.forall_mem_cons] using And.intro ha ⟨hb,hc,hd,unir he hf s,hr⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at largo
private theorem reducir {α : Type*} (w : α → ℝ) (t : ℝ) (bs : List (List α))
    (ok : ∀ b ∈ bs, valido w t b) (total : masa w bs.flatten≤3*t) :
    ∃ cs : List (List α), cs.length≤5 ∧ cs.flatten=bs.flatten ∧ ∀ b ∈ cs, valido w t b := by
  by_cases fin : bs.length≤5
  · exact ⟨bs,fin,rfl,ok⟩
  obtain ⟨cs,menor,aplana,bien⟩ := fusion w t bs ok total (by omega)
  obtain ⟨rs,cota,final,h⟩ := reducir w t cs bien (aplana ▸ total)
  exact ⟨rs,cota,final.trans aplana,h⟩
termination_by bs.length
private theorem singletons {α : Type*} (xs : List α) : (xs.map (fun x => [x])).flatten=xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem cinco_bloques_capacidad {α : Type*} (xs : List α) (w : α → ℝ) (t : ℝ)
    (elementos : ∀ x ∈ xs, 0≤w x ∧ w x≤t) (total : masa w xs≤3*t) :
    ∃ bs : List (List α), bs.length≤5 ∧ bs.flatten=xs ∧
      ∀ b ∈ bs, b≠[] ∧ 0≤ masa w b ∧ masa w b≤t := by
  let init := xs.map (fun x => [x])
  have plano : init.flatten=xs := singletons xs
  have ok : ∀ b ∈ init, valido w t b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    simpa [valido,masa] using elementos x hx
  obtain ⟨bs,len,flat,h⟩ := reducir w t init ok (plano ▸ total)
  exact ⟨bs,len,flat.trans plano,h⟩
theorem cinco_bloques {α : Type*} (xs : List α) (w : α → ℝ)
    (elementos : ∀ x ∈ xs, 0≤w x ∧ w x≤1/3) (total : masa w xs≤1) :
    ∃ bs : List (List α), bs.length≤5 ∧ bs.flatten=xs ∧
      ∀ b ∈ bs, b≠[] ∧ 0≤ masa w b ∧ masa w b≤1/3 := by
  apply cinco_bloques_capacidad xs w (1/3) elementos
  linarith
end Erdos425.AuditoriaTernas.Equilibrio
end
section
namespace Erdos425.AuditoriaTernas.CincoSignos
open Finset
abbrev Eleccion := Finset (Fin 5)
private theorem contienen_dos : ∀ s : Eleccion, s.card = 2 →
    ((univ : Finset Eleccion).filter (fun t => s ⊆ t)).card = 8 := by decide
private theorem cuatro_o_cinco : ((univ : Finset Eleccion).filter (fun t => 4 ≤ t.card)).card = 6 :=
  by decide
private theorem triples (H : Finset Eleccion) (tam : ∀ s ∈ H, s.card = 3)
    (cruce : ∀ s ∈ H, ∀ t ∈ H, 2 ≤ (s ∩ t).card) : H.card ≤ 4 := by
  let E := H.image (fun s : Eleccion => sᶜ)
  have hE : E.card = H.card := card_image_of_injective _ compl_injective
  have dos : (E : Set Eleccion).Sized 2 := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    simp [card_compl, tam s hs]
  have cruzan : (E : Set Eleccion).Intersecting := by
    intro z hz k hk disj
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
    have total : s ∪ t = univ := by
      ext i
      simp only [mem_union, mem_univ, iff_true]
      by_contra! neg
      exact disjoint_left.mp disj (mem_compl.mpr neg.1) (mem_compl.mpr neg.2)
    have sizes := card_union_add_card_inter s t
    rw [total, card_univ, Fintype.card_fin, tam s hs, tam t ht] at sizes
    have := cruce s hs t ht
    omega
  have bound := erdos_ko_rado cruzan dos (by decide : 2 ≤ 5/2)
  rw [hE] at bound
  exact bound
theorem diez (H : Finset Eleccion)
    (cruce : ∀ s ∈ H, ∀ t ∈ H, 2 ≤ (s ∩ t).card) : H.card ≤ 10 := by
  have almenos (s : Eleccion) (hs : s ∈ H) : 2 ≤ s.card := by
    simpa using cruce s hs s hs
  by_cases hay : ∃ s ∈ H, s.card = 2
  · obtain ⟨s,hs,h2⟩ := hay
    have incluidos : H ⊆ univ.filter (fun t : Eleccion => s ⊆ t) := by
      intro t ht
      have same : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left
        (h2 ▸ cruce s hs t ht)
      exact mem_filter.mpr ⟨mem_univ _, same ▸ inter_subset_right⟩
    have bound := card_le_card incluidos
    rw [contienen_dos s h2] at bound
    omega
  · let A := H.filter (fun s => s.card=3)
    let B := H.filter (fun s => ¬s.card=3)
    have a4 : A.card ≤ 4 := triples A
      (fun _ hs => (mem_filter.mp hs).2)
      (fun s hs t ht => cruce s (mem_filter.mp hs).1 t (mem_filter.mp ht).1)
    have bsub : B ⊆ univ.filter (fun s : Eleccion => 4 ≤ s.card) := by
      intro s hs
      obtain ⟨h,ne3⟩ := mem_filter.mp hs
      have l := almenos s h
      have ne2 : s.card ≠ 2 := fun e => hay ⟨s,h,e⟩
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have b6 := card_le_card bsub
    rw [cuatro_o_cinco] at b6
    have part : A.card+B.card=H.card :=
      card_filter_add_card_filter_not (s := H) (fun s => s.card=3)
    omega
theorem quedan_doce (P M G : Finset Eleccion)
    (po : ∀ s ∈ P, ∀ t ∈ P, 2 ≤ (s ∩ t).card)
    (mo : ∀ s ∈ M, ∀ t ∈ M, 2 ≤ (sᶜ ∩ tᶜ).card)
    (cubren : univ ⊆ P ∪ M ∪ G) : 12 ≤ G.card := by
  have a := diez P po
  let N := M.image (fun s : Eleccion => sᶜ)
  have b := diez N (by
    intro s hs t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact mo x hx y hy)
  have cardN : N.card = M.card := card_image_of_injective _ compl_injective
  rw [cardN] at b
  have size := card_le_card cubren
  have hN : (univ : Finset Eleccion).card = 32 := by decide
  rw [hN] at size
  have h₁ := card_union_le P M
  have h₂ := card_union_le (P ∪ M) G
  omega
def balance (z : Fin 5 → ℝ) (S : Eleccion) : ℝ :=
  ∑ i : Fin 5, if i ∈ S then z i else -z i
theorem balance_complemento (z : Fin 5 → ℝ) (S : Eleccion) :
    balance z Sᶜ = -balance z S := by
  unfold balance
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]
private theorem suma_balances (z : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ z i)
    (S T : Eleccion) : balance z S + balance z T ≤ 2*∑ i ∈ S ∩ T, z i := by
  unfold balance
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ i : Fin 5, if i ∈ S ∩ T then 2*z i else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht] <;> linarith [pos i]
    _ = _ := by
      rw [← sum_filter, mul_sum]
      apply sum_congr _ (fun _ _ => rfl)
      ext i
      simp
theorem interseccion_cola (z : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ z i)
    (cota : ∀ i, z i ≤ 1/3) (S T : Eleccion)
    (hS : 1/3 < balance z S) (hT : 1/3 < balance z T) : 2 ≤ (S ∩ T).card := by
  have hst := suma_balances z pos S T
  have zj : (∑ i ∈ S ∩ T, z i) ≤ ((S ∩ T).card : ℝ)*(1/3) := by
    calc
      _ ≤ ∑ _i ∈ S ∩ T, (1/3 : ℝ) := sum_le_sum (fun i _ => cota i)
      _ = _ := by simp
  by_contra hn
  have hn' : ((S ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (S ∩ T).card ≤ 1)
  linarith
noncomputable def buenas (z : Fin 5 → ℝ) : Finset Eleccion :=
  univ.filter (fun S => -(1/3) ≤ balance z S ∧ balance z S ≤ 1/3)
theorem doce_pesos_positivos (z : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ z i)
    (cota : ∀ i, z i ≤ 1/3) : 12 ≤ (buenas z).card := by
  let P := univ.filter (fun S => 1/3 < balance z S)
  let M := univ.filter (fun S => balance z S < -(1/3))
  apply quedan_doce P M (buenas z)
  · intro S hS T hT
    exact interseccion_cola z pos cota S T (mem_filter.mp hS).2 (mem_filter.mp hT).2
  · intro S hS T hT
    apply interseccion_cola z pos cota
    · rw [balance_complemento]
      linarith [(mem_filter.mp hS).2]
    · rw [balance_complemento]
      linarith [(mem_filter.mp hT).2]
  · intro S _
    by_cases p : 1/3 < balance z S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,p⟩))
    by_cases m : balance z S < -(1/3)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,m⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, le_of_not_gt m, le_of_not_gt p⟩)
def cambiar (D S : Eleccion) : Eleccion :=
  univ.filter (fun i => (i ∈ D ∧ i ∉ S) ∨ (i ∉ D ∧ i ∈ S))
theorem involucion (D : Eleccion) : Function.Involutive (cambiar D) := by
  intro S
  ext i
  by_cases hd : i ∈ D <;> simp [cambiar,hd]
private noncomputable def negativos (z : Fin 5 → ℝ) : Eleccion := univ.filter (fun i => z i < 0)
private theorem orientar_abs (z : Fin 5 → ℝ) (S : Eleccion) :
    balance (fun i => |z i|) (cambiar (negativos z) S) = balance z S := by
  unfold balance
  apply sum_congr rfl
  intro i _
  by_cases hi : z i < 0
  · by_cases hs : i ∈ S <;> simp [cambiar, negativos, hi, hs, abs_of_neg hi]
  · by_cases hs : i ∈ S <;> simp [cambiar, negativos, hi, hs, abs_of_nonneg (le_of_not_gt hi)]
theorem doce_pesos_firmados (z : Fin 5 → ℝ) (cota : ∀ i, |z i| ≤ 1/3) :
    12 ≤ (buenas z).card := by
  let g := buenas (fun i => |z i|)
  let flip := cambiar (negativos z)
  have h12 := doce_pesos_positivos (fun i => |z i|) (fun i => abs_nonneg _) cota
  have sub : g.image flip ⊆ buenas z := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    have eq := orientar_abs z (flip T)
    change balance (fun i => |z i|) (flip (flip T)) = _ at eq
    rw [show flip (flip T) = T from involucion _ _] at eq
    exact mem_filter.mpr ⟨mem_univ _, eq ▸ (mem_filter.mp hT).2⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ (involucion _).injective] at bound
  exact h12.trans bound
theorem promediar_bloques {α : Type*} [Fintype α] [DecidableEq α]
    (orient : Eleccion → Equiv.Perm α) (G : Finset α)
    (doce : ∀ a : α, 12 ≤ (univ.filter (fun S : Eleccion => orient S a ∈ G)).card) :
    12 * Fintype.card α ≤ 32 * G.card := by
  have local_a (a : α) : 12 ≤ ∑ S : Eleccion, if orient S a ∈ G then (1:ℕ) else 0 := by
    simpa only [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one] using doce a
  have fijas (S : Eleccion) : (∑ a : α, if orient S a ∈ G then (1:ℕ) else 0) = G.card := by
    calc
      _ = ∑ b : α, if b ∈ G then (1:ℕ) else 0 :=
        Equiv.sum_comp (orient S) (fun b => if b ∈ G then (1:ℕ) else 0)
      _ = _ := by simp
  have todo := sum_le_sum (s := (univ : Finset α)) (fun a _ => local_a a)
  rw [sum_comm] at todo
  simp_rw [fijas] at todo
  simpa [Fintype.card_finset, mul_comm] using todo
theorem dos_pilas {l r : ℝ} (total : l+r ≤ 1) (menor : -(1/3) ≤ l-r)
    (mayor : l-r ≤ 1/3) : l ≤ 2/3 ∧ r ≤ 2/3 := by constructor <;> linarith
end Erdos425.AuditoriaTernas.CincoSignos
end
section
namespace Erdos425.AuditoriaTernas.Reorientacion
open Finset
open CincoSignos (Eleccion)
private theorem suma_lista {I : Type*} [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0≤w i)
    (l : List I) : (∑ i ∈ l.toFinset, w i) ≤ Equilibrio.masa w l := by
  induction l with
  | nil => simp [Equilibrio.masa]
  | cons a l ih =>
    simp only [List.toFinset_cons,Equilibrio.masa,List.map_cons,List.sum_cons] at *
    by_cases ha : a ∈ l.toFinset
    · rw [insert_eq_of_mem ha]
      linarith [hw a]
    · rw [sum_insert ha]
      linarith
theorem asignar_bloques {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (hw : ∀ i, 0≤w i ∧ w i≤1/3) (total : (∑ i, w i)≤1) :
    ∃ g : I → Fin 5, ∀ j, (∑ i ∈ univ.filter (fun i => g i=j), w i)≤1/3 := by
  classical
  let xs := (univ : Finset I).toList
  have suma : Equilibrio.masa w xs ≤ 1 := by
    simpa only [Equilibrio.masa,xs,sum_map_toList] using total
  obtain ⟨bs,hl,flat,ok⟩ := Equilibrio.cinco_bloques xs w (fun i _ => hw i) suma
  have cubre (i : I) : ∃ k : Fin bs.length, i∈bs.get k := by
    have hi : i∈bs.flatten := by rw [flat]; simp [xs]
    exact List.exists_mem_iff_get.mp (List.mem_flatten.mp hi)
  choose k hk using cubre
  let g := fun i => (k i).castLE hl
  refine ⟨g,fun j => ?_⟩
  by_cases h : j.val<bs.length
  · let t : Fin bs.length := ⟨j.val,h⟩
    have sub : univ.filter (fun i => g i=j) ⊆ (bs.get t).toFinset := by
      intro i hi
      have eq := (mem_filter.mp hi).2
      have kt : k i=t := Fin.ext (congrArg (fun q : Fin 5 => q.val) eq)
      exact List.mem_toFinset.mpr (kt ▸ hk i)
    calc
      _ ≤ ∑ i ∈ (bs.get t).toFinset, w i :=
        sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (hw i).1)
      _ ≤ _ := (suma_lista w (fun i => (hw i).1) _).trans (ok _ (List.get_mem _ _)).2.2
  · have vacio : univ.filter (fun i => g i=j)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have eq := congrArg Fin.val (mem_filter.mp hi).2
      change (k i).val=j.val at eq
      exact h (eq ▸ (k i).isLt)
    rw [vacio,sum_empty]
    norm_num
def aporte {I : Type*} (w : I → ℝ) (a : I → Bool) (i : I) := if a i then w i else -w i
noncomputable def buenas {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) : Finset (I → Bool) :=
  univ.filter (fun a => -(1/3)≤∑ i, aporte w a i ∧ (∑ i, aporte w a i)≤1/3)
private def rot {I : Type*} (g : I → Fin 5) (S : Eleccion) : Equiv.Perm (I → Bool) where
  toFun a i := if g i∈S then a i else !(a i)
  invFun a i := if g i∈S then a i else !(a i)
  left_inv a := by funext i; by_cases hi : g i∈S <;> simp [hi]
  right_inv a := by funext i; by_cases hi : g i∈S <;> simp [hi]
private noncomputable def carga {I : Type*} [Fintype I] (w : I → ℝ) (g : I → Fin 5)
    (a : I → Bool) (j : Fin 5) := ∑ i ∈ univ.filter (fun i => g i=j), aporte w a i
private theorem reorientar {I : Type*} [Fintype I] (w : I → ℝ) (g : I → Fin 5)
    (a : I → Bool) (S : Eleccion) :
    CincoSignos.balance (carga w g a) S = ∑ i, aporte w (rot g S a) i := by
  classical
  unfold CincoSignos.balance
  rw [← sum_fiberwise_of_maps_to (t:=univ) (g:=g) (fun i _ => mem_univ _)]
  apply sum_congr rfl
  intro j hj
  by_cases hjS : j∈S
  · rw [if_pos hjS]
    apply sum_congr rfl; intro i hi
    have gi := (mem_filter.mp hi).2
    simp [aporte,rot,gi,hjS]
  · rw [if_neg hjS]
    unfold carga
    rw [←sum_neg_distrib]
    apply sum_congr rfl; intro i hi
    have gi := (mem_filter.mp hi).2
    cases h : a i <;> simp [aporte,rot,gi,hjS,h]
theorem tres_octavos {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (hw : ∀ i, 0≤w i ∧ w i≤1/3) (total : (∑ i, w i)≤1) :
    3 * 2^(Fintype.card I) ≤ 8*(buenas w).card := by
  obtain ⟨g,cap⟩ := asignar_bloques w hw total
  have pos (a : I → Bool) (j : Fin 5) : |carga w g a j| ≤ 1/3 := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply le_trans _ (cap j)
    apply sum_le_sum; intro i hi
    cases h : a i <;> simp [aporte,h,abs_of_nonneg (hw i).1]
  have doce (a : I → Bool) : 12≤(univ.filter (fun S : Eleccion => rot g S a ∈ buenas w)).card := by
    apply (CincoSignos.doce_pesos_firmados (carga w g a) (pos a)).trans
    apply card_le_card
    intro S hS
    have h := (mem_filter.mp hS).2
    rw [reorientar] at h
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have prob := CincoSignos.promediar_bloques (rot g) (buenas w) doce
  simp only [Fintype.card_fun,Fintype.card_bool] at prob
  omega
noncomputable def pilas_buenas {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) :
    Finset (I → Bool) :=
  univ.filter (fun a => (∑ i, if a i then w i else 0)≤2/3 ∧ (∑ i, if a i then 0 else w i)≤2/3)
theorem tres_octavos_pilas {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (hw : ∀ i, 0≤w i ∧ w i≤1/3) (total : (∑ i, w i)≤1) :
    3 * 2^(Fintype.card I) ≤ 8*(pilas_buenas w).card := by
  apply (tres_octavos w hw total).trans (Nat.mul_le_mul_left 8 (card_le_card ?_))
  intro a ha
  let L := fun i => if a i then w i else 0
  let R := fun i => if a i then 0 else w i
  have suma : (∑ i, L i)+(∑ i, R i) = ∑ i, w i := by
    rw [←sum_add_distrib]
    apply sum_congr rfl; intro i _
    cases hi : a i <;> simp [L,R,hi]
  have dif : (∑ i, L i)-(∑ i, R i) = ∑ i, aporte w a i := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl; intro i _
    cases hi : a i <;> simp [L,R,aporte,hi]
  have h := (mem_filter.mp ha).2
  change -(1/3)≤∑ i, aporte w a i ∧ (∑ i, aporte w a i)≤1/3 at h
  rw [←dif] at h
  exact mem_filter.mpr ⟨mem_univ _,CincoSignos.dos_pilas (suma.trans_le total) h.1 h.2⟩
end Erdos425.AuditoriaTernas.Reorientacion
end
section
namespace Erdos425.AuditoriaTernas.RepartoPrimos
open Finset
abbrev Primos (m : ℕ) := ↥m.primeFactors
noncomputable def pesoLog (N m : ℕ) (p : Primos m) : ℝ :=
  Real.log (p.val : ℝ) / Real.log (N : ℝ)
def pila {m : ℕ} (a : Primos m → Bool) : ℕ :=
  ∏ p : Primos m, if a p then p.val else 1
def opuesta {m : ℕ} (a : Primos m → Bool) (p : Primos m) : Bool := !(a p)
private theorem primo {m : ℕ} (p : Primos m) : p.val.Prime :=
  (Nat.mem_primeFactors.mp p.property).1
theorem positivo {m : ℕ} (a : Primos m → Bool) : 0 < pila a := by
  apply prod_pos
  intro p _
  split <;> first | exact (primo p).pos | decide
theorem producto_pilas {m : ℕ} (sq : Squarefree m) (a : Primos m → Bool) :
    pila a * pila (opuesta a) = m := by
  unfold pila
  rw [← prod_mul_distrib]
  calc
    _ = ∏ p : Primos m, p.val := by
      apply prod_congr rfl
      intro p _
      cases h : a p <;> simp [opuesta,h]
    _ = ∏ p ∈ m.primeFactors, p := prod_coe_sort m.primeFactors id
    _ = m := Nat.prod_primeFactors_of_squarefree sq
theorem log_pila {m : ℕ} (a : Primos m → Bool) :
    Real.log (pila a : ℝ) = ∑ p : Primos m, if a p then Real.log (p.val:ℝ) else 0 := by
  rw [pila, Nat.cast_prod, Real.log_prod]
  · apply sum_congr rfl
    intro p _
    cases h : a p <;> simp
  · intro p _
    cases h : a p <;> simp [Nat.ne_of_gt (primo p).pos]
theorem peso_pila (N m : ℕ) (a : Primos m → Bool) :
    (∑ p : Primos m, if a p then pesoLog N m p else 0) =
      Real.log (pila a : ℝ) / Real.log (N:ℝ) := by
  rw [log_pila, sum_div]
  apply sum_congr rfl
  intro p _
  cases h : a p <;> simp [pesoLog]
theorem pesos_admisibles {N m : ℕ} (hN : 2 ≤ N) (sq : Squarefree m) (banda : m ≤ N)
    (pequenos : ∀ p ∈ m.primeFactors, p^3 ≤ N) :
    (∀ p : Primos m, 0 ≤ pesoLog N m p ∧ pesoLog N m p ≤ 1/3) ∧
    (∑ p : Primos m, pesoLog N m p) ≤ 1 := by
  have hN' : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have logN := Real.log_pos hN'
  constructor
  · intro p
    have hp : (1:ℝ) ≤ p.val := by exact_mod_cast (primo p).one_lt.le
    have p3 : (p.val:ℝ)^3 ≤ N := by exact_mod_cast pequenos p.val p.property
    have pp : 0 < (p.val:ℝ)^3 := by positivity
    have lc := Real.log_le_log pp p3
    rw [Real.log_pow] at lc
    change 0 ≤ Real.log (p.val:ℝ) / Real.log (N:ℝ) ∧ _
    refine ⟨div_nonneg (Real.log_nonneg hp) logN.le, (div_le_iff₀ logN).mpr ?_⟩
    norm_num at lc
    linarith
  · have todos : pila (m := m) (fun _ => true) = m := by
      unfold pila
      simp only [if_true]
      exact (prod_coe_sort m.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree sq)
    have eq := peso_pila N m (fun _ => true)
    simp only [if_true, todos] at eq
    rw [eq, div_le_iff₀ logN, one_mul]
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero sq.ne_zero)
    exact_mod_cast banda
private theorem cubo_pila {N m : ℕ} (hN : 2 ≤ N) (a : Primos m → Bool)
    (peso : (∑ p : Primos m, if a p then pesoLog N m p else 0) ≤ 2/3) :
    (pila a)^3 ≤ N^2 := by
  have hN' : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hpos : 0 < (pila a : ℝ) := by exact_mod_cast positivo a
  rw [peso_pila, div_le_iff₀ (Real.log_pos hN')] at peso
  have log_cubos : Real.log ((pila a:ℝ)^3) ≤ Real.log ((N:ℝ)^2) := by
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp log_cubos
theorem topes_enteros {N m : ℕ} (hN : 2 ≤ N) (sq : Squarefree m) (a : Primos m → Bool)
    (buena : a ∈ Reorientacion.pilas_buenas (pesoLog N m)) :
    pila a * pila (opuesta a) = m ∧ (pila a)^3 ≤ N^2 ∧ (pila (opuesta a))^3 ≤ N^2 := by
  obtain ⟨iz,der⟩ := (mem_filter.mp buena).2
  refine ⟨producto_pilas sq a,cubo_pila hN a iz,cubo_pila hN (opuesta a) ?_⟩
  convert der using 1
  apply sum_congr rfl
  intro p _
  cases h : a p <;> simp [opuesta,h]
theorem recupera {m : ℕ} (a : Primos m → Bool) (p : Primos m) :
    p.val ∣ pila a ↔ a p = true := by
  have h := (Nat.prime_iff.mp (primo p)).dvd_finsetProd_iff
    (S := (univ : Finset (Primos m))) (fun q : Primos m => if a q then q.val else 1)
  rw [pila, h]
  constructor
  · rintro ⟨q,_,hq⟩
    cases he : a q with
    | false => simp [he] at hq; exact ((primo p).ne_one hq).elim
    | true =>
      simp [he] at hq
      have eq : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (primo p) (primo q)).mp hq)
      rwa [eq]
  · intro hg
    exact ⟨p,mem_univ _,by simp [hg]⟩
theorem pila_inyectiva (m : ℕ) : Function.Injective (pila (m:=m)) := by
  intro a b eq
  funext p
  have misma : a p=true ↔ b p=true := (recupera a p).symm.trans (eq ▸ recupera b p)
  cases ha : a p <;> cases hb : b p <;> simp_all
def factorizaciones (N m : ℕ) : Finset (ℕ × ℕ) :=
  (univ.filter (fun a : Primos m → Bool => (pila a)^3 ≤ N^2 ∧ (pila (opuesta a))^3 ≤ N^2)).image
    (fun a => (pila a,pila (opuesta a)))
theorem tres_octavos_factorizaciones {N m : ℕ} (hN : 2 ≤ N) (sq : Squarefree m) (banda : m ≤ N)
    (pequenos : ∀ p ∈ m.primeFactors, p^3 ≤ N) :
    3*2^(m.primeFactors.card) ≤ 8*(factorizaciones N m).card ∧
      ∀ par ∈ factorizaciones N m, par.1*par.2=m ∧ par.1^3≤N^2 ∧ par.2^3≤N^2 := by
  have hw := pesos_admisibles hN sq banda pequenos
  have hcnt := Reorientacion.tres_octavos_pilas (pesoLog N m) hw.1 hw.2
  let U := univ.filter (fun a : Primos m → Bool => (pila a)^3 ≤ N^2 ∧ (pila (opuesta a))^3 ≤ N^2)
  have sub : Reorientacion.pilas_buenas (pesoLog N m) ⊆ U := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(topes_enteros hN sq a ha).2⟩
  have inj : Function.Injective (fun a : Primos m → Bool => (pila a,pila (opuesta a))) :=
    fun _ _ eq => pila_inyectiva m (congrArg Prod.fst eq)
  have card : (factorizaciones N m).card=U.card := card_image_of_injective _ inj
  constructor
  · rw [card]
    trans 8*(Reorientacion.pilas_buenas (pesoLog N m)).card
    · simpa only [Primos,Fintype.card_coe] using hcnt
    · exact Nat.mul_le_mul_left 8 (card_le_card sub)
  · intro par hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ⟨producto_pilas sq a,(mem_filter.mp ha).2⟩
end Erdos425.AuditoriaTernas.RepartoPrimos
end
section
namespace Erdos425.AuditoriaTernas.RepartoPrimos
open Finset PesoCociente
theorem pertenece_factorizaciones {N m u v : ℕ} (sq : Squarefree m) :
    (u,v) ∈ factorizaciones N m ↔ u*v=m ∧ u^3 ≤ N^2 ∧ v^3 ≤ N^2 := by
  constructor
  · intro hp
    obtain ⟨a,ha,eq⟩ := mem_image.mp hp
    obtain ⟨_,hu,hv⟩ := mem_filter.mp ha
    change (pila a,pila (opuesta a))=(u,v) at eq
    have ex : pila a=u := congrArg Prod.fst eq
    have ey : pila (opuesta a)=v := congrArg Prod.snd eq
    exact ⟨ex ▸ ey ▸ producto_pilas sq a,ex ▸ hu,ey ▸ hv⟩
  · rintro ⟨eq,hu,hv⟩
    let a : Primos m → Bool := fun p => decide (p.val ∣ u)
    have e := producto_pilas sq a
    have sp : Squarefree (pila a*pila (opuesta a)) := (congrArg Squarefree e).mpr sq
    have su : Squarefree (u*v) := eq ▸ sq
    have dp : pila a ∣ m := ⟨pila (opuesta a),e.symm⟩
    have du : u ∣ m := eq ▸ dvd_mul_right _ _
    have mismos : (pila a).primeFactors = u.primeFactors := by
      ext p
      constructor
      · intro h
        obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp h
        let i : Primos m := ⟨p,Nat.mem_primeFactors.mpr ⟨pp,d.trans dp,sq.ne_zero⟩⟩
        have sel := (recupera a i).mp d
        exact Nat.mem_primeFactors.mpr ⟨pp,of_decide_eq_true sel,su.of_mul_left.ne_zero⟩
      · intro h
        obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp h
        let i : Primos m := ⟨p,Nat.mem_primeFactors.mpr ⟨pp,d.trans du,sq.ne_zero⟩⟩
        have sel : a i = true := decide_eq_true d
        exact Nat.mem_primeFactors.mpr ⟨pp,(recupera a i).mpr sel,sp.of_mul_left.ne_zero⟩
    have ex : pila a = u := calc
      _ = (pila a).primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree sp.of_mul_left).symm
      _ = u.primeFactors.prod id := congrArg (fun s : Finset ℕ => s.prod id) mismos
      _ = _ := Nat.prod_primeFactors_of_squarefree su.of_mul_left
    rw [ex] at e
    have ey : pila (opuesta a)=v := Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero su.of_mul_left.ne_zero) (e.trans eq.symm)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simpa only [ex,ey] using And.intro hu hv⟩,
      Prod.ext ex ey⟩
private theorem peso_del_reparto {N m u v : ℕ} (sq : Squarefree m)
    (banda : m ≤ N) (eq : u*v=m) :
    (peso (2*N) u : ℝ)*(peso (2*N) v : ℝ)=1/(2:ℝ)^m.primeFactors.card := by
  have uv : Squarefree (u*v) := eq ▸ sq
  have h := peso_extremos (2*N) u v uv.of_mul_left uv.of_mul_right
  have todos : hasta (2*N) m = m.primeFactors := by
    apply filter_true_of_mem
    intro p hp
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) (Nat.mem_primeFactors.mp hp).2.1
    omega
  rw [eq,Omega_libre _ _ sq,todos,div_pow,one_pow] at h
  have hr := congrArg (fun q : ℚ => (q:ℝ)) h
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using hr
theorem masa_exacta_por_etiqueta {N m : ℕ} (sq : Squarefree m) (banda : m ≤ N) :
    (∑ e ∈ factorizaciones N m, (peso (2*N) e.1:ℝ)*(peso (2*N) e.2:ℝ)) =
      ((factorizaciones N m).card:ℝ)/(2:ℝ)^m.primeFactors.card := by
  calc
    _ = ∑ _e ∈ factorizaciones N m, 1/(2:ℝ)^m.primeFactors.card := by
      apply sum_congr rfl
      rintro ⟨u,v⟩ he
      exact peso_del_reparto sq banda ((pertenece_factorizaciones sq).mp he).1
    _ = _ := by simp [div_eq_mul_inv]
theorem masa_por_etiqueta {N m : ℕ} (hN : 2 ≤ N) (sq : Squarefree m) (banda : m ≤ N)
    (pequenos : ∀ p ∈ m.primeFactors, p^3 ≤ N) :
    (3/8:ℝ) ≤ ∑ e ∈ factorizaciones N m, (peso (2*N) e.1:ℝ)*(peso (2*N) e.2:ℝ) := by
  have cuenta := (tres_octavos_factorizaciones hN sq banda pequenos).1
  rw [masa_exacta_por_etiqueta sq banda]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have hm : (3:ℝ)*2^m.primeFactors.card ≤ 8*((factorizaciones N m).card:ℝ) := by
    exact_mod_cast cuenta
  linarith
theorem masa_grupo_equilibrado (A : Finset ℕ) {N : ℕ} (hN : 2 ≤ N)
    (sq : ∀ m ∈ A, Squarefree m) (banda : ∀ m ∈ A, m ≤ N)
    (pequenos : ∀ m ∈ A, ∀ p ∈ m.primeFactors, p^3 ≤ N) :
    (3/8:ℝ)*A.card ≤ ∑ e ∈ A.biUnion (factorizaciones N),
      (peso (2*N) e.1:ℝ)*(peso (2*N) e.2:ℝ) := by
  rw [sum_biUnion]
  · calc
      _ = ∑ _m ∈ A, (3/8:ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun m hm => masa_por_etiqueta hN (sq m hm) (banda m hm) (pequenos m hm)
  · intro m hm n hn dif
    change Disjoint (factorizaciones N m) (factorizaciones N n)
    rw [disjoint_left]
    intro e he hf
    have a := (tres_octavos_factorizaciones hN (sq m hm) (banda m hm) (pequenos m hm)).2 e he
    have b := (tres_octavos_factorizaciones hN (sq n hn) (banda n hn) (pequenos n hn)).2 e hf
    exact dif (a.1.symm.trans b.1)
end Erdos425.AuditoriaTernas.RepartoPrimos
end
section
namespace Erdos425.AuditoriaTernas.TrasladosDelGrupo
open Finset GrafoBanda DescensoGrafo PesoCociente
abbrev Arista := ℕ × ℕ
def equilibrado (A : Finset ℕ) (N : ℕ) : Finset Arista :=
  A.biUnion (RepartoPrimos.factorizaciones N)
theorem mem_equilibrado {A : Finset ℕ} {N u v : ℕ} (sq : ∀ m ∈ A, Squarefree m) :
    (u,v) ∈ equilibrado A N ↔ u*v ∈ A ∧ u^3 ≤ N^2 ∧ v^3 ≤ N^2 := by
  constructor
  · intro h
    obtain ⟨m,hm,q⟩ := mem_biUnion.mp h
    obtain ⟨eq,hu,hv⟩ := (RepartoPrimos.pertenece_factorizaciones (sq m hm)).mp q
    exact ⟨eq ▸ hm,hu,hv⟩
  · rintro ⟨hm,hu,hv⟩
    exact mem_biUnion.mpr ⟨u*v,hm,(RepartoPrimos.pertenece_factorizaciones (sq _ hm)).mpr ⟨rfl,hu,hv⟩⟩
def adaptativo (A : Finset ℕ) (P : ℕ → ℕ) (y : ℕ) : Finset Arista :=
  A.biUnion fun m => (m.divisors.filter fun u => P m ∣ u ∧ u ∣ P m * suave y m).image
    (fun u => (u,m/u))
theorem mem_adaptativo {A : Finset ℕ} {P : ℕ → ℕ} {y u v : ℕ} (sq : ∀ m ∈ A, Squarefree m) :
    (u,v) ∈ adaptativo A P y ↔ Grupo (↑A) P y u v := by
  constructor
  · intro h
    obtain ⟨m,hm,s⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,igual⟩ := mem_image.mp s
    obtain ⟨div,cuentas⟩ := mem_filter.mp ha
    have ex : a=u := congrArg Prod.fst igual
    subst u
    have ey : m/a=v := congrArg Prod.snd igual
    exact ⟨m,hm,by rw [←ey]; exact Nat.mul_div_cancel' (Nat.mem_divisors.mp div).1,cuentas⟩
  · rintro ⟨m,hm,eq,dv,lim⟩
    have nzprod : u*v ≠ 0 := eq ▸ (sq m hm).ne_zero
    have nz : u ≠ 0 := left_ne_zero_of_mul nzprod
    have d : u ∣ m := ⟨v,eq.symm⟩
    have ey : m/u=v := by rw [←eq,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero nz)]
    exact mem_biUnion.mpr ⟨m,hm,mem_image.mpr ⟨u,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨d,(sq m hm).ne_zero⟩,dv,lim⟩,Prod.ext rfl ey⟩⟩
private theorem info_primo {p Z Y m : ℕ} (h : p ∈ GrafoBanda.franja Z Y m) :
    p.Prime ∧ p ≤ Y := by
  obtain ⟨hh,le⟩ := mem_filter.mp (mem_filter.mp h).1
  exact ⟨(Nat.mem_primeFactors.mp hh).1,le⟩
structure Brazos (E : Finset Arista) (Z Y u v : ℕ) : Prop where
  der : ∀ p ∈ GrafoBanda.franja Z Y (u*v), p ∣ u →
    ∀ x ∈ U E v, p ∣ x → (x/p,p*v) ∈ E
  izq : ∀ p ∈ GrafoBanda.franja Z Y (u*v), p ∣ v →
    ∀ w ∈ V E u, p ∣ w → (p*u,w/p) ∈ E
theorem brazos_equilibrados {A : Finset ℕ} {N Z Y u v : ℕ} (sq : ∀ m ∈ A, Squarefree m)
    (margenU : (Y*u)^3 ≤ N^2) (margenV : (Y*v)^3 ≤ N^2) :
    Brazos (equilibrado A N) Z Y u v := by
  constructor
  · intro p hp _ x hx d
    obtain ⟨et,tope,_⟩ := (mem_equilibrado sq).mp (mem_U.mp hx)
    apply (mem_equilibrado sq).mpr
    have eq : x/p*(p*v)=x*v := by rw [←Nat.mul_assoc,Nat.div_mul_cancel d]
    exact ⟨eq ▸ et,(Nat.pow_le_pow_left (Nat.div_le_self _ _) 3).trans tope,
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (info_primo hp).2) 3).trans margenV⟩
  · intro p hp _ w hw d
    obtain ⟨et,_,tope⟩ := (mem_equilibrado sq).mp (mem_V.mp hw)
    apply (mem_equilibrado sq).mpr
    have eq : p*u*(w/p)=u*w := by
      calc
        _ = u*(p*(w/p)) := by ring
        _ = _ := by rw [Nat.mul_div_cancel' d]
    exact ⟨eq ▸ et,(Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (info_primo hp).2) 3).trans margenU,
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) 3).trans tope⟩
theorem brazos_adaptativos {A : Finset ℕ} {P : ℕ → ℕ} {y Z Y u v : ℕ}
    (sq : ∀ m ∈ A, Squarefree m) (dist : ∀ m ∈ A, (P m).Prime ∧ y < P m)
    (corte : Y ≤ y) : Brazos (adaptativo A P y) Z Y u v := by
  constructor
  · intro p hp _ x hx d
    have dato := info_primo hp
    exact (mem_adaptativo sq).mpr (grupo_derecha dist
      ((mem_adaptativo sq).mp (mem_U.mp hx)) dato.1 (dato.2.trans corte) d)
  · intro p hp _ w hw d
    have dato := info_primo hp
    exact (mem_adaptativo sq).mpr (grupo_izquierda sq
      ((mem_adaptativo sq).mp (mem_V.mp hw)) dato.1 (dato.2.trans corte) d)
noncomputable def altas (E : Finset Arista) (y : ℕ) (H γu γv : ℝ) : Finset Arista := by
  classical
  exact E.filter fun e =>
    H*(γu*(peso y e.2:ℝ)/e.2) < gradoU E y e.2 ∨
    H*(γv*(peso y e.1:ℝ)/e.1) < gradoV E y e.1
private theorem mitad_peso {p y z : ℕ} (pr : p.Prime) (py : p ≤ y)
    (nz : z ≠ 0) (nd : ¬p ∣ z) : (peso y (p*z):ℝ) = (peso y z:ℝ)/2 := by
  have q := congrArg (fun v : ℚ => (v:ℝ)) (peso_primo pr py nz nd)
  push_cast at q
  linarith
theorem regular_de_marcas {E G T : Finset Arista} {u v y : ℕ} {X X' γu γv : ℝ}
    (eG : (u,v) ∈ G) (eE : (u,v) ∈ E) (libre : Squarefree (u*v))
    (corte : nivel X ≤ y) (cuenta : (hasta (nivel X) (u*v)).card ≤ ⌈200*Real.log X⌉₊)
    (bu : (γu*(peso y v:ℝ)/v)/X^100 ≤ gradoU E y v)
    (bv : (γv*(peso y u:ℝ)/u)/X^100 ≤ gradoV E y u)
    (brazos : Brazos E (nivel X') (nivel X) u v)
    (incl : altas E y (X^100) γu γv ⊆ T)
    (vive : (u,v) ∉ PreimagenesEtapa.marcas G T (nivel X') (nivel X)) :
    Regular E y (u,v) X X' := by
  classical
  have noalta (t : Arista) (ht : t ∈ E) (p) (hp : p ∈ GrafoBanda.franja (nivel X') (nivel X) (u*v))
      (mov : PreimagenesEtapa.Traslado p (u,v) t) :
      ¬ (X^100*(γu*(peso y t.2:ℝ)/t.2) < gradoU E y t.2 ∨
         X^100*(γv*(peso y t.1:ℝ)/t.1) < gradoV E y t.1) := by
    intro alto
    have destino : t ∈ T := incl (mem_filter.mpr ⟨ht,alto⟩)
    exact vive (mem_filter.mpr ⟨eG,t,destino,p,hp,mov⟩)
  have unico (p : ℕ) (pr : p.Prime) : ¬ (p ∣ u ∧ p ∣ v) := by
    rintro ⟨hu,hv⟩
    exact pr.ne_one (Nat.isUnit_iff.mp (libre p (mul_dvd_mul hu hv)))
  refine ⟨cuenta,γu,γv,bu,bv,?_,?_⟩
  · intro p hp d
    have tr := brazos.der p hp d
    have hi := noalta (u/p,p*v) (tr u (mem_U.mpr eE) d) p hp
      (PreimagenesEtapa.desde_izquierda d)
    have dg := le_of_not_gt (fun h => hi (Or.inl h))
    have dato := info_primo hp
    have w := mitad_peso dato.1 (dato.2.trans corte) libre.of_mul_right.ne_zero
      (fun h => unico p dato.1 ⟨d,h⟩)
    exact ⟨tr,by simpa only [Nat.cast_mul,w] using dg⟩
  · intro p hp d
    have tr := brazos.izq p hp d
    have hi := noalta (p*u,v/p) (tr v (mem_V.mpr eE) d) p hp
      (PreimagenesEtapa.desde_derecha d)
    have dg := le_of_not_gt (fun h => hi (Or.inr h))
    have dato := info_primo hp
    have w := mitad_peso dato.1 (dato.2.trans corte) libre.of_mul_left.ne_zero
      (fun h => unico p dato.1 ⟨h,d⟩)
    exact ⟨tr,by simpa only [Nat.cast_mul,w] using dg⟩
end Erdos425.AuditoriaTernas.TrasladosDelGrupo
end
section
namespace Erdos425.AuditoriaTernas.MediaEuler
open Finset
def primarias (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 1 X)).filter (fun q => q.1.Prime ∧ q.1^q.2≤X)
noncomputable def carga (F : ℕ → ℝ) (q : ℕ × ℕ) : ℝ :=
  F (q.1^q.2)*(q.2:ℝ)*Real.log q.1
private def separa (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨z.1 / z.2^z.1.factorization z.2,z.2,z.1.factorization z.2⟩
private def recompone (z : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨z.1*z.2.1^z.2.2,z.2.1⟩
private theorem recupera : Function.LeftInverse recompone separa := by
  rintro ⟨m,p⟩
  change (⟨m/p^m.factorization p*p^m.factorization p,p⟩ : Σ _ : ℕ, ℕ) = ⟨m,p⟩
  rw [Nat.div_mul_cancel (Nat.ordProj_dvd m p)]
theorem suma_por_cofactores (U : ℕ) (F : ℕ → ℝ) (nn : ∀ m, 0≤F m)
    (mul : ∀ a b : ℕ, Nat.Coprime a b → F (a*b)=F a*F b) :
    (∑ m ∈ Icc 1 U, F m*Real.log m) ≤
    ∑ d ∈ Icc 1 U, F d * ∑ q ∈ primarias (U/d), carga F q := by
  let S := (Icc 1 U).sigma (fun m => m.primeFactors)
  let T := (Icc 1 U).sigma (fun d => primarias (U/d))
  let W := fun z : Σ _ : ℕ, ℕ × ℕ => F z.1*carga F z.2
  have mapa : S.image separa ⊆ T := by
    intro z hz
    obtain ⟨⟨m,p⟩,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨mm,pm⟩ := mem_sigma.mp hs
    obtain ⟨m1,mu⟩ := mem_Icc.mp mm
    obtain ⟨pp,pd,m0⟩ := Nat.mem_primeFactors.mp pm
    let k := m.factorization p
    let d := m / p^k
    have k1 : 0<k := pp.factorization_pos_of_dvd m0 pd
    have d1 : 0<d := Nat.ordCompl_pos p m0
    have pe : p^k≤U/d := (Nat.le_div_iff_mul_le d1).mpr
      (by rw [show p^k*d=m from Nat.ordProj_mul_ordCompl_eq_self m p]; exact mu)
    have ple : p≤p^k := Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self p (by omega : k≠0))
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨d1,(Nat.ordCompl_le m p).trans mu⟩,mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨pp.pos,ple.trans pe⟩,
        mem_Icc.mpr ⟨k1,(Nat.lt_pow_self pp.one_lt).le.trans pe⟩⟩,pp,pe⟩⟩
  have suma : (∑ m ∈ Icc 1 U, F m*Real.log m) = ∑ z ∈ S,W (separa z) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro m hm
    rw [identidad_primaria F mul m (Nat.ne_of_gt (mem_Icc.mp hm).1)]
    apply sum_congr rfl; intro p hp
    simp only [separa,W,carga]
    ring
  calc
    _ = ∑ z ∈ S.image separa,W z := by rw [suma,sum_image]; exact recupera.injective.injOn
    _ ≤ ∑ z ∈ T, W z := by
      apply sum_le_sum_of_subset_of_nonneg mapa
      intro z hz _
      obtain ⟨_,hq⟩ := mem_sigma.mp hz
      have pp := (mem_filter.mp hq).2.1
      have p1 : (1:ℝ)≤z.2.1 := by exact_mod_cast pp.pos
      exact mul_nonneg (nn _) (mul_nonneg (mul_nonneg (nn _) (Nat.cast_nonneg _)) (Real.log_nonneg p1))
    _ = _ := by
      rw [sum_sigma]
      apply sum_congr rfl; intro d hd
      rw [mul_sum]
theorem media_desde_primarias (U : ℕ) (hU : 2≤U) (F : ℕ → ℝ) (nn : ∀ m, 0≤F m)
    (mul : ∀ a b : ℕ, Nat.Coprime a b → F (a*b)=F a*F b) {K : ℝ} (hK : 0≤K)
    (base : ∀ j : ℕ, j≤U → (∑ q ∈ primarias j, carga F q) ≤ K*j) :
    (∑ n ∈ Icc 1 U, F n) ≤ (K+1/Real.exp 1)*U/Real.log U*(∑ n ∈ Icc 1 U, F n/n) := by
  apply media_general _ F (by exact_mod_cast (show 1<U by omega))
    (fun _ h => (mem_Icc.mp h).1) (fun n _ => nn n)
  apply (suma_por_cofactores U F nn mul).trans
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ F d*(K*(U/d:ℕ)) := mul_le_mul_of_nonneg_left (base _ (Nat.div_le_self U d)) (nn d)
    _ ≤ F d*(K*((U:ℝ)/d)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Nat.cast_div_le hK) (nn d)
    _ = _ := by ring
end Erdos425.AuditoriaTernas.MediaEuler
end
section
namespace Erdos425.AuditoriaTernas.MediaEuler
open Finset
private def altas (X : ℕ) := (primarias X).filter (fun q => 2 ≤ q.2)
private def clave (q : ℕ × ℕ) := (q.1^(q.2/2), q.2%2)
theorem numero_altas (X : ℕ) : (altas X).card ≤ X.sqrt*2 := by
  have sub : (altas X).image clave ⊆ (Icc 1 X.sqrt) ×ˢ (range 2) := by
    rintro _ he
    obtain ⟨⟨p,v⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨hp,b⟩ := (mem_filter.mp (mem_filter.mp h).1).2
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, Nat.le_sqrt'.mpr ?_⟩,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    change (p^(v/2))^2 ≤ X
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (by omega : v/2*2 ≤ v)).trans b
  have inj : Set.InjOn clave (↑(altas X)) := by
    intro a ha b hb eq
    have av := (mem_filter.mp ha).2
    have bv := (mem_filter.mp hb).2
    have pa := (mem_filter.mp (mem_filter.mp ha).1).2.1
    have pb := (mem_filter.mp (mem_filter.mp hb).1).2.1
    have same := pa.pow_inj' pb (by omega : a.2/2 ≠ 0) (by omega : b.2/2 ≠ 0)
      (congrArg Prod.fst eq)
    have parity : a.2%2=b.2%2 := congrArg Prod.snd eq
    exact Prod.ext same.1 (by have := same.2; omega)
  simpa [card_image_of_injOn inj,Nat.card_Icc] using card_le_card sub
theorem carga_primaria (X : ℕ) (F : ℕ → ℝ)
    (lineal : ∀ p : ℕ, p.Prime → F p ≤ Real.exp 1)
    (pot : ∀ p v : ℕ, p.Prime → 2 ≤ v → F (p^v) ≤ ((p^v:ℕ):ℝ)^(1/4:ℝ)) :
    (∑ q ∈ primarias X, carga F q) ≤ (Real.exp 1 * Real.log 4 + 8 / Real.exp 1)*X := by
  by_cases cero : X=0
  · simp [cero,primarias]
  have xp : 0 < (X:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero cero
  have uno : (1:ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr cero
  have lx := Real.log_nonneg uno
  let bajas := (primarias X).filter (fun q => ¬2 ≤ q.2)
  have a : ∑ q ∈ bajas, carga F q ≤ Real.exp 1 * (Real.log 4 * X) := by
    have sub : bajas ⊆ (Nat.primesLE X).image (fun p => (p,1)) := by
      intro q h
      obtain ⟨hp,hv⟩ := (mem_filter.mp (mem_filter.mp h).1).2
      have hv1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2).1
      have hv2 := (mem_filter.mp h).2
      have v : q.2=1 := by omega
      refine mem_image.mpr ⟨q.1,Nat.mem_primesLE.mpr ⟨?_,?_⟩,Prod.ext rfl v.symm⟩ <;> first | exact hp | simpa [v] using hv
    calc
      _ ≤ ∑ q ∈ bajas, Real.exp 1 * Real.log q.1 := by
        apply sum_le_sum; intro q h
        obtain ⟨p,hp,eq⟩ := mem_image.mp (sub h)
        subst q
        simp only [carga,pow_one,Nat.cast_one,mul_one]
        have prime := (Nat.mem_primesLE.mp hp).2
        exact mul_le_mul_of_nonneg_right (lineal p prime) (Real.log_nonneg (by exact_mod_cast prime.pos))
      _ ≤ ∑ q ∈ (Nat.primesLE X).image (fun p => (p,1)), Real.exp 1 * Real.log q.1 := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro q h _
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by exact_mod_cast ((Nat.mem_primesLE.mp hp).2).pos))
      _ = Real.exp 1 * Chebyshev.theta X := by
        rw [sum_image (by intro a _ b _ e; exact congrArg Prod.fst e),Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x xp.le) (Real.exp_pos _).le
  let t := (X:ℝ)^(1/4:ℝ)
  have tp : 0<t := Real.rpow_pos_of_pos xp _
  have four : t^4=X := by
    dsimp [t]; rw [← Real.rpow_mul_natCast xp.le]; norm_num
  have logt : Real.log X = 4*Real.log t := by rw [←four,Real.log_pow]; norm_num
  have small : (X.sqrt:ℝ) ≤ t^2 := by
    have h : (X.sqrt:ℝ)*(X.sqrt:ℝ)≤X := by exact_mod_cast Nat.sqrt_le X
    apply le_of_sq_le_sq _ (sq_nonneg t)
    nlinarith only [h,four]
  have b : ∑ q ∈ altas X, carga F q ≤ (8/Real.exp 1)*X := by
    calc
      _ ≤ ∑ _q ∈ altas X, t * Real.log X := by
        apply sum_le_sum; intro q h
        obtain ⟨pp,pv⟩ := (mem_filter.mp (mem_filter.mp h).1).2
        have v := (mem_filter.mp h).2
        have pos : 0 < ((q.1^q.2:ℕ):ℝ) := by exact_mod_cast pow_pos pp.pos _
        have bound : ((q.1^q.2:ℕ):ℝ) ≤ X := by exact_mod_cast pv
        have w := (pot _ _ pp v).trans (Real.rpow_le_rpow pos.le bound (by norm_num : (0:ℝ)≤1/4))
        have lg := Real.log_le_log pos bound
        simp only [Nat.cast_pow, Real.log_pow] at lg
        rw [carga,mul_assoc]
        apply mul_le_mul w lg _ tp.le
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast pp.pos))
      _ ≤ (t^2*2)*(t * Real.log X) := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg tp.le lx)
        have h : ((altas X).card:ℝ) ≤ (X.sqrt:ℝ)*2 := by exact_mod_cast numero_altas X
        linarith
      _ ≤ (t^2*2)*(t*(4*(t/Real.exp 1))) := by
        rw [logt]; gcongr; exact log_sobre_e tp
      _ = _ := by rw [←four]; ring
  have total := sum_filter_add_sum_filter_not (primarias X) (fun q => 2≤q.2) (carga F)
  change (∑ q∈altas X,carga F q)+(∑ q∈bajas,carga F q)=_ at total
  linarith
theorem media_con_primarias (U : ℕ) (hu : 2 ≤ U) (F : ℕ → ℝ) (nn : ∀ n, 0 ≤ F n)
    (mul : ∀ a b : ℕ, a.Coprime b → F (a*b)=F a*F b)
    (lineal : ∀ p : ℕ, p.Prime → F p ≤ Real.exp 1)
    (pot : ∀ p v : ℕ, p.Prime → 2 ≤ v → F (p^v) ≤ ((p^v:ℕ):ℝ)^(1/4:ℝ)) :
    ∑ n ∈ Icc 1 U, F n ≤ (Real.exp 1 * Real.log 4 + 9 / Real.exp 1) *
      U / Real.log U * (∑ n ∈ Icc 1 U, F n/n) := by
  convert media_desde_primarias U hu F nn mul (K:=Real.exp 1 * Real.log 4 + 8 / Real.exp 1)
    (by positivity) (fun j _ => carga_primaria j F lineal pot) using 1
  ring
noncomputable def pesoUmbral (z : ℝ) (y n : ℕ) := z^((n.primeFactors.filter (·≤y)).card)
theorem media_del_umbral (U y : ℕ) (hu : 2 ≤ U) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∑ n ∈ Icc 1 U, pesoUmbral z y n ≤ (Real.exp 1 * Real.log 4 + 9 / Real.exp 1) *
      U / Real.log U * (∑ n ∈ Icc 1 U, pesoUmbral z y n/n) := by
  have unidad (n : ℕ) : pesoUmbral z y n ≤ 1 := pow_le_one₀ hz hz1
  apply media_con_primarias U hu _ (fun n => pow_nonneg hz _)
  · intro a b h
    rw [h.primeFactors_mul,filter_union,card_union_of_disjoint
      (h.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)),pow_add]
  · intro p _; exact (unidad p).trans (Real.one_le_exp (by norm_num))
  · intro p v hp _
    exact (unidad _).trans (Real.one_le_rpow (by exact_mod_cast (pow_pos hp.pos v)) (by norm_num))
end Erdos425.AuditoriaTernas.MediaEuler
end
section
namespace Erdos425.AuditoriaTernas.FactorialEuler
open Finset
theorem cociente {n p : ℕ} (h : 2 ≤ p) (hn : p ≤ n) :
    n-1 ≤ 2*(p-1)*(n/p) := by
  have q : 1 ≤ n/p := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hn)
  have div := Nat.mod_add_div n p
  have rem := Nat.mod_lt n (by omega : 0<p)
  have ineq : p*(n/p)+p-2 ≤ 2*(p-1)*(n/p) := by
    generalize n/p = k at q ⊢
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le q
    simp [Nat.add_mul,Nat.mul_add]
    ring_nf
    omega
  omega
private theorem factorial_menor (n : ℕ) (hn : 1≤n) :
    n.factorial ≤ n^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have s : n+1-1 = n-1+1 := by omega
    rw [s,pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))
theorem suma_factorial (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, (n/p:ℕ)*Real.log p) ≤ Real.log n.factorial := by
  have sub : Nat.primesLE n ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨pn,pp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,Nat.dvd_factorial pp.pos pn,n.factorial_ne_zero⟩
  rw [MediaEuler.log_por_primos _ n.factorial_ne_zero]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos))))
  apply sum_le_sum
  intro p hp
  have pp := (Nat.mem_primesLE.mp hp).2
  have b : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial pp (show Nat.log p n < Nat.log p n+2 by omega)]
    have := single_le_sum (f:=fun i => n / p^i) (fun _ _ => Nat.zero_le _)
      (show 1∈Ico 1 (Nat.log p n+2) by simp)
    simpa using this
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (Real.log_nonneg (by exact_mod_cast pp.pos))
theorem momento_primos (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log p / ((p:ℝ)-1)) ≤ 2*Real.log n := by
  have nr : (1:ℝ)<n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by exact_mod_cast n.factorial_pos : (0:ℝ)<n.factorial)
    (by exact_mod_cast factorial_menor n (by omega) : (n.factorial:ℝ)≤(n:ℝ)^(n-1))
  rw [Real.log_pow, Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hlog
  have h : ((n:ℝ)-1)*(∑ p ∈ Nat.primesLE n, Real.log p / ((p:ℝ)-1)) ≤
      2*(∑ p ∈ Nat.primesLE n, (n/p:ℕ)*Real.log p) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨pn,pp⟩ := Nat.mem_primesLE.mp hp
    have pr : (1:ℝ)<p := by exact_mod_cast pp.one_lt
    have c := cociente pp.two_le pn
    have cr : (n:ℝ)-1 ≤ 2*((p:ℝ)-1)*(n/p:ℕ) := by
      have cc : ((n-1:ℕ):ℝ) ≤ 2*((p-1:ℕ):ℝ)*(n/p:ℕ) := by exact_mod_cast c
      simpa [Nat.cast_sub (by omega : 1≤n), Nat.cast_sub pp.pos] using cc
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_right cr (Real.log_nonneg pr.le)]
  have f := suma_factorial n
  nlinarith [mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ)≤2),
    mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ)≤2),
    mul_pos (sub_pos.mpr nr) (show (0:ℝ)<1 by norm_num)]
end Erdos425.AuditoriaTernas.FactorialEuler
end
section
namespace Erdos425.AuditoriaTernas.ProductoEuler
open Finset MeasureTheory Set
open scoped BigOperators
noncomputable def producto (n : ℕ) : ℝ := ∏ p ∈ Nat.primesLE n, (1-(p:ℝ)⁻¹)⁻¹
theorem serie {d : ℝ} (hd : 0<d) :
    (∑' n : ℕ, (n:ℝ)^(-1-d)) ≤ 1+1/d := by
  let f := fun x : ℝ => x^(-1-d)
  have ex : -1-d < -1 := by linarith
  have anti : AntitoneOn f (Ici 1) := fun x hx _ _ h =>
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) h (by linarith)
  have h := AntitoneOn.tsum_comp_add_le_integral (f:=f) 1 (by simpa using anti) (integrableOn_Ioi_rpow_of_lt ex (by norm_num))
    (fun x hx => Real.rpow_nonneg (by have := hx.out; linarith) _)
  simp only [Nat.cast_one] at h
  change (∑' n : ℕ, ((n+1+1:ℕ):ℝ)^(-1-d)) ≤ ∫ x in Ioi (1:ℝ), x^(-1-d) at h
  rw [integral_Ioi_rpow_of_lt ex zero_lt_one,Real.one_rpow] at h
  have sm := Real.summable_nat_rpow.mpr ex
  rw [←sm.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,
    Real.zero_rpow (by linarith : -1-d≠0), Real.one_rpow]
  convert add_le_add_left h 1 using 1 <;> ring
private noncomputable def coef (d : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-1-d)
  map_one' := by simp
  map_mul' a b := by simp [Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
theorem producto_desplazado (n : ℕ) {d : ℝ} (hd : 0<d) :
    (∏ p ∈ Nat.primesLE n, (1-(p:ℝ)^(-1-d))⁻¹) ≤ 1+1/d := by
  have sm : Summable (coef d) := Real.summable_nat_rpow.mpr (by linarith)
  change (∏ p ∈ (n+1).primesBelow, (1-coef d p)⁻¹) ≤ _
  rw [EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers sm]
  apply le_trans _ (serie hd)
  exact Summable.tsum_le_tsum_of_inj (fun x : (n+1).smoothNumbers => x.val)
    Subtype.val_injective (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
    (fun _ => le_rfl) (sm.subtype _) sm
private theorem local_factor {p d : ℝ} (hp : 1<p) (hd : 0<d) :
    (1-p⁻¹)⁻¹ ≤ Real.exp (d*(Real.log p/(p-1))) * (1-p^(-1-d))⁻¹ := by
  have pos : 0<p := by linarith
  have b : 0<1-p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have c : 0<1-p^(-1-d) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have id : p^(-1-d) = p⁻¹*Real.exp (-(d*Real.log p)) := by
    rw [sub_eq_add_neg,Real.rpow_add pos,Real.rpow_neg_one,Real.rpow_def_of_pos pos]
    congr 2; ring
  rw [←div_eq_mul_inv,le_div_iff₀ c,mul_comm,←div_eq_mul_inv]
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ b).mpr
  rw [id]
  have l := Real.add_one_le_exp (-(d*Real.log p))
  have pp : p-1≠0 := by linarith
  field_simp [pos.ne', pp]
  nlinarith [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hp.le)]
theorem techo (n : ℕ) (hn : 2≤n) :
    producto n ≤ Real.exp 1 * (1+2*Real.log n) := by
  have lp : 0<Real.log n := Real.log_pos (by exact_mod_cast hn)
  let d := 1/(2*Real.log n)
  have hd : 0<d := by dsimp [d]; positivity
  have h := FactorialEuler.momento_primos n hn
  have e : Real.exp (∑ p ∈ Nat.primesLE n, d*(Real.log p/((p:ℝ)-1))) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    rw [←mul_sum]
    calc
      _ ≤ d*(2*Real.log n) := mul_le_mul_of_nonneg_left h hd.le
      _ = 1 := by dsimp [d]; field_simp
  have nn (p : ℕ) (hm : p∈Nat.primesLE n) : 1<(p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hm).2.one_lt
  calc
    _ ≤ ∏ p ∈ Nat.primesLE n, (Real.exp (d*(Real.log p/((p:ℝ)-1))) * (1-(p:ℝ)^(-1-d))⁻¹) :=
      prod_le_prod (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (nn p hp)).le))
        (fun p hp => local_factor (nn p hp) hd)
    _ = Real.exp (∑ p ∈ Nat.primesLE n, d*(Real.log p/((p:ℝ)-1))) *
      (∏ p ∈ Nat.primesLE n, (1-(p:ℝ)^(-1-d))⁻¹) := by rw [prod_mul_distrib,Real.exp_sum]
    _ ≤ Real.exp 1*(1+1/d) := mul_le_mul e (producto_desplazado n hd)
      (prod_nonneg (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (nn p hp) (by linarith)).le))) (Real.exp_pos _).le
    _ = _ := by dsimp [d]; field_simp
end Erdos425.AuditoriaTernas.ProductoEuler
end
section
namespace Erdos425.AuditoriaTernas.AtenuacionEuler
open Finset
theorem factor {a p : ℝ} (ha : 0 ≤ a) (a1 : a ≤ 1) (p2 : 2 ≤ p) :
    Real.log (1-a/p)-a*Real.log (1-1/p) ≤ 1/(p*(p-1)) := by
  have hp : 0<p := by linarith
  have hp1 : 0<p-1 := by linarith
  have u : 0<1-a/p := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have v : 0<1-1/p := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have l := Real.log_le_sub_one_of_pos u
  have m := Real.log_le_sub_one_of_pos (inv_pos.mpr v)
  rw [Real.log_inv] at m
  have id : (1-1/p)⁻¹-1=1/(p-1) := by field_simp; ring
  rw [id] at m
  calc
    _ ≤ -a/p + a*(1/(p-1)) := by
      calc
        _ = Real.log (1-a/p) + a*(-Real.log (1-1/p)) := by ring
        _ ≤ (1-a/p-1) + a*(1/(p-1)) := add_le_add l (mul_le_mul_of_nonneg_left m ha)
        _ = _ := by ring
    _ = a/(p*(p-1)) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right a1 (mul_pos hp hp1).le
theorem telescopio (k : ℕ) :
    ∑ i ∈ range k, (1:ℝ)/(((i:ℝ)+2)*((i:ℝ)+1)) = 1-1/((k:ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
end Erdos425.AuditoriaTernas.AtenuacionEuler
end
section
namespace Erdos425.AuditoriaTernas.ArmonicaUmbral
open Finset MediaEuler ProductoEuler
private noncomputable def f (z : ℝ) (y n : ℕ) := pesoUmbral z y n / n
private theorem sin_truncar (n y : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ k∈Icc 1 n, f z y k) ≤
    ∏ p ∈ Nat.primesLE n, ((1-(p:ℝ)⁻¹)⁻¹ * (if p≤y then 1-(1-z)/(p:ℝ) else 1)) := by
  have fn (k : ℕ) : 0≤f z y k := div_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _)
  have fm {a b : ℕ} (h : a.Coprime b) : f z y (a*b)=f z y a*f z y b := by
    simp only [f,pesoUmbral,Nat.cast_mul,h.primeFactors_mul,filter_union,
      card_union_of_disjoint (h.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)),pow_add]
    ring
  have conv {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖f z y (p^j)‖) := by
    have pr : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ pr))
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (fn _),f,inv_pow,←one_div]
    simp only [Nat.cast_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hz hz1) (by positivity)
  have e := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=f z y) (by simp [f,pesoUmbral]) (fun h => fm h) (fun hp => conv hp) (n+1)
  let incl : ↥(Icc 1 n) → (n+1).smoothNumbers := fun k =>
    ⟨k, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp k.2).1 (by have := (mem_Icc.mp k.2).2; omega)⟩
  have h := Summable.tsum_le_tsum_of_inj (f:=fun k : ↥(Icc 1 n) => f z y k)
    (g:=fun k : (n+1).smoothNumbers => f z y k) incl
    (fun a b eq => Subtype.ext (congrArg (fun t : (n+1).smoothNumbers => t.val) eq)) (fun k _ => fn k)
    (fun _ => le_rfl) (hasSum_fintype (fun k : ↥(Icc 1 n) => f z y k)).summable e.2.summable
  rw [e.2.tsum_eq,tsum_fintype] at h
  calc
    _ = ∑ k : ↥(Icc 1 n), f z y k := (sum_attach _ _).symm
    _ ≤ _ := h
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have pp := (Nat.mem_primesLE.mp hp).2
      have pr : (1:ℝ)<p := by exact_mod_cast pp.one_lt
      have gp := hasSum_geometric_of_lt_one (by positivity : 0≤(p:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ pr)
      rw [(conv pp).of_norm.tsum_eq_zero_add]
      have succ (j : ℕ) : f z y (p^(j+1)) =
          ((if p≤y then z else 1)*(p:ℝ)⁻¹)*((p:ℝ)⁻¹)^j := by
        simp only [f,pesoUmbral,Nat.primeFactors_pow_succ,pp.primeFactors,Nat.cast_pow]
        by_cases py : p≤y <;> simp [filter_singleton,py,div_eq_mul_inv,pow_succ,mul_comm,mul_assoc]
      simp_rw [succ,tsum_mul_left,gp.tsum_eq]
      have den : 1-(p:ℝ)⁻¹≠0 := ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ pr))
      simp only [pow_zero,f,pesoUmbral,Nat.primeFactors_one,filter_empty,card_empty,Nat.cast_one,div_one]
      simp only [div_eq_mul_inv]
      generalize (p:ℝ)⁻¹ = v at den ⊢
      by_cases py : p≤y <;> simp [py] <;> field_simp [den] <;> ring
theorem piso (m : ℕ) : Real.log ((m:ℝ)+1) ≤ producto m := by
  have h := sin_truncar m m (z:=1) (by norm_num) (by norm_num)
  have l := log_add_one_le_harmonic m
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at l
  apply l.trans
  simpa [f,pesoUmbral,producto,one_div] using h
private theorem inversos (m : ℕ) :
    (∑ p∈Nat.primesLE m, (1:ℝ)/((p:ℝ)*(p-1:ℝ))) ≤ 1 := by
  have sub : Nat.primesLE m ⊆ Ico 2 (m+2) := fun p hp =>
    mem_Ico.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, by have := (Nat.mem_primesLE.mp hp).1; omega⟩
  calc
    _ ≤ ∑ p∈Ico 2 (m+2), (1:ℝ)/((p:ℝ)*(p-1:ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      have hp' : (2:ℝ)≤p := by exact_mod_cast (mem_Ico.mp hp).1
      exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    _ = 1-1/((m:ℝ)+1) := by
      rw [sum_Ico_eq_sum_range, ←AtenuacionEuler.telescopio]
      simp only [Nat.add_sub_cancel]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    _ ≤ 1 := sub_le_self _ (by positivity)
private theorem atenuacion (m : ℕ) {a : ℝ} (ha : 0≤a) (a1 : a≤1) :
    (∏ p∈Nat.primesLE m, (1-a/(p:ℝ))) ≤ Real.exp 1 * (producto m)^(-a) := by
  have pp (p : ℕ) (hp : p∈Nat.primesLE m) : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have pos (p : ℕ) (hp : p∈Nat.primesLE m) : 0<1-a/(p:ℝ) := by
    have := pp p hp
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have inv (p : ℕ) (hp : p∈Nat.primesLE m) : 0<1-(p:ℝ)⁻¹ := by
    have := pp p hp
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have ppos : 0<producto m := prod_pos (fun p hp => inv_pos.mpr (inv p hp))
  have err := (sum_le_sum (fun p (hp : p∈Nat.primesLE m) =>
    AtenuacionEuler.factor ha a1 (pp p hp))).trans (inversos m)
  rw [sum_sub_distrib,←mul_sum] at err
  apply (Real.log_le_log_iff (prod_pos pos) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ppos _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos ppos _).ne',
    Real.log_exp,Real.log_rpow ppos,producto,Real.log_prod (fun p hp => (inv_pos.mpr (inv p hp)).ne'),
    Real.log_prod (fun p hp => (pos p hp).ne')]
  simp_rw [Real.log_inv, sum_neg_distrib,←one_div]
  linarith
theorem armonica (n y : ℕ) (hn : 2≤n) (hy : 2≤y) {z : ℝ} (hz : 0≤z) (hz1 : z≤1) :
    (∑ k∈Icc 1 n, pesoUmbral z y k/k) ≤ (Real.exp 1)^2*(1+2*Real.log n)*
      (Real.log ((min n y:ℕ)+1:ℝ))^(z-1) := by
  let m := min n y
  have filtro : (Nat.primesLE n).filter (fun p => p≤y)=Nat.primesLE m := by
    ext p; simp [Nat.mem_primesLE,m]; tauto
  have h := sin_truncar n y hz hz1
  rw [prod_mul_distrib,←prod_filter,filtro] at h
  have att := atenuacion m (sub_nonneg.mpr hz1) (by linarith : 1-z≤1)
  have lp : 0<Real.log ((m:ℝ)+1) := by
    have : 2≤ m := le_min hn hy
    apply Real.log_pos; exact_mod_cast (by omega : 1 < m+1)
  have dec := Real.rpow_le_rpow_of_nonpos lp (piso m) (sub_nonpos.mpr hz1)
  rw [show -(1-z)=z-1 by ring] at att
  have atten := att.trans (mul_le_mul_of_nonneg_left dec (Real.exp_pos _).le)
  have prodnn : 0≤∏ p ∈ Nat.primesLE m,(1-(1-z)/(p:ℝ)) := by
    apply prod_nonneg; intro p hp
    have pr : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  calc
    _ ≤ producto n * (∏ p∈Nat.primesLE m, (1-(1-z)/(p:ℝ))) := h
    _ ≤ (Real.exp 1*(1+2*Real.log n)) * (Real.exp 1*(Real.log ((m:ℝ)+1))^(z-1)) :=
      mul_le_mul (techo n hn) atten prodnn (by have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n)); positivity)
    _ = _ := by dsimp [m]; ring
theorem media (n y : ℕ) (hn : 2≤n) (hy : 2≤y) {z : ℝ} (hz : 0≤z) (hz1 : z≤1) :
    (∑ k∈Icc 1 n, pesoUmbral z y k) ≤
      ((Real.exp 1)^2*(2+1/Real.log 2)*(Real.exp 1*Real.log 4+9/Real.exp 1)) *
        n * (Real.log ((min n y:ℕ)+1:ℝ))^(z-1) := by
  let C := Real.exp 1*Real.log 4+9/Real.exp 1
  let w := (Real.log ((min n y:ℕ)+1:ℝ))^(z-1)
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ln := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ)≤n)
  have il := one_div_le_one_div_of_le l2 ln
  have wc : 0≤w := Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (min n y)] : (1:ℝ)≤(min n y:ℕ)+1)) _
  have cpos : 0≤C := by dsimp [C]; positivity
  have h := (media_del_umbral n y hn hz hz1).trans (mul_le_mul_of_nonneg_left
    (armonica n y hn hy hz hz1) (by have := l2.trans_le ln; positivity))
  calc
    _ ≤ C*n/Real.log n*((Real.exp 1)^2*(1+2*Real.log n)*w) := h
    _ = (2+1/Real.log n)*((Real.exp 1)^2*C*n*w) := by field_simp [(l2.trans_le ln).ne']; ring
    _ ≤ (2+1/Real.log 2)*((Real.exp 1)^2*C*n*w) := by gcongr
    _ = _ := by dsimp [C,w]; ring
end Erdos425.AuditoriaTernas.ArmonicaUmbral
end
section
namespace Erdos425.AuditoriaTernas.CofactoresIzquierdos
open Finset MediaEuler ProductoEuler
noncomputable section
def pesoPrimos (a : ℕ → ℝ) (d : ℕ) := ∏ p∈d.primeFactors, a p
theorem subconjuntos (D : Finset ℕ) (y : ℕ) (a : ℕ → ℝ) (an : ∀ p, 0 ≤ a p)
    (lib : ∀ d∈D, Squarefree d) (suave : ∀ d∈D, d.primeFactors ⊆ Nat.primesLE y) :
    (∑ d∈D, pesoPrimos a d/d) ≤ Real.exp (∑ p∈Nat.primesLE y,a p/p) := by
  let f := fun s : Finset ℕ => ∏ p∈s, a p/(p:ℝ)
  calc
    _ = ∑ d∈D,f d.primeFactors := by
      apply sum_congr rfl; intro d hd
      dsimp [f,pesoPrimos]; rw [prod_div_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (lib d hd)]
    _ = ∑ s∈D.image Nat.primeFactors, f s := by
      symm; apply sum_image; intro d hd k hk eq
      rw [←Nat.prod_primeFactors_of_squarefree (lib d hd),eq,Nat.prod_primeFactors_of_squarefree (lib k hk)]
    _ ≤ ∑ s∈(Nat.primesLE y).powerset,f s := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs; obtain ⟨d,hd,rfl⟩ := mem_image.mp hs; exact mem_powerset.mpr (suave d hd)
      · intro s _ _; exact prod_nonneg (fun p _ => div_nonneg (an p) (Nat.cast_nonneg p))
    _ = ∏ p∈Nat.primesLE y,(1+a p/p) := (prod_one_add _).symm
    _ ≤ ∏ p∈Nat.primesLE y,Real.exp (a p/p) := by
      apply prod_le_prod
      · intro p _; linarith [div_nonneg (an p) (Nat.cast_nonneg (α:=ℝ) p)]
      · intro p _; simpa only [add_comm] using Real.add_one_le_exp (a p/p)
    _ = _ := (Real.exp_sum ..).symm
private theorem producto_pos (y : ℕ) : 0<producto y := by
  apply prod_pos; intro p hp
  have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ pr))
private theorem reciprocales (y : ℕ) : (∑ p∈Nat.primesLE y,(1:ℝ)/p) ≤ Real.log (producto y) := by
  unfold producto; rw [Real.log_prod]
  · apply sum_le_sum; intro p hp
    have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have est := Real.log_le_sub_one_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ pr))
    rw [Real.log_inv,one_div]; linarith
  · intro p hp
    have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ pr))).ne'
private theorem incremento {p y : ℕ} (hp : p∈Nat.primesLE y) {l : ℝ} (hl : 0≤l)
    (ly : l*Real.log y≤1) :
    (p:ℝ)^l/p ≤ 1/(p:ℝ)+(Real.exp 1*l)*(Real.log p/((p:ℝ)-1)) := by
  have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have lp := Real.log_nonneg pr.le
  have exp1 := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith : (0:ℝ)<p) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)) hl).trans ly)
  have eb := Real.add_one_le_exp (-(l*Real.log p))
  rw [Real.exp_neg] at eb
  have epos := Real.exp_pos (l*Real.log p)
  have step := mul_le_mul_of_nonneg_right eb epos.le
  rw [inv_mul_cancel₀ epos.ne'] at step
  have grow : (p:ℝ)^l ≤ 1 + (Real.exp 1*l)*Real.log p := by
    rw [Real.rpow_def_of_pos (by linarith),mul_comm (Real.log p)]
    nlinarith only [step,mul_le_mul_of_nonneg_right exp1 (mul_nonneg hl lp)]
  calc
    _ ≤ (1+(Real.exp 1*l)*Real.log p)/p := div_le_div_of_nonneg_right grow (Nat.cast_nonneg p)
    _ = 1/(p:ℝ)+(Real.exp 1*l)*(Real.log p/p) := by ring
    _ ≤ _ := by gcongr; linarith
theorem suave_girado (D : Finset ℕ) (y : ℕ) (hy : 2≤y) {z l : ℝ} (hz : 0≤z) (hl : 0≤l)
    (ly : l*Real.log y≤1) (lib : ∀ d∈D, Squarefree d)
    (suave : ∀ d∈D, d.primeFactors ⊆ Nat.primesLE y) :
    (∑ d∈D, z^d.primeFactors.card*(d:ℝ)^l/d) ≤
      (producto y)^z * Real.exp (2*Real.exp 1*z*(l*Real.log y)) := by
  let a := fun p : ℕ => z*(p:ℝ)^l
  have base := subconjuntos D y a (fun p => mul_nonneg hz (Real.rpow_nonneg (Nat.cast_nonneg p) _)) lib suave
  have id (d : ℕ) (hd : d∈D) : pesoPrimos a d = z^d.primeFactors.card*(d:ℝ)^l := by
    simp only [pesoPrimos,a,prod_mul_distrib,prod_const,Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    have e : (∏ p∈d.primeFactors,(p:ℝ)) = d := by
      simpa only [Nat.cast_prod] using congrArg (fun k : ℕ => (k:ℝ)) (Nat.prod_primeFactors_of_squarefree (lib d hd))
    rw [e]
  have ana : (∑ p∈Nat.primesLE y,(p:ℝ)^l/p) ≤ Real.log (producto y)+2*Real.exp 1*(l*Real.log y) := by
    have est := sum_le_sum (fun p (hp : p∈Nat.primesLE y) => incremento hp hl ly)
    rw [sum_add_distrib,←mul_sum] at est
    have ch := mul_le_mul_of_nonneg_left (FactorialEuler.momento_primos y hy) (mul_nonneg (Real.exp_pos 1).le hl)
    linarith only [est,reciprocales y,ch]
  calc
    _ = ∑ d∈D, pesoPrimos a d/d := sum_congr rfl (fun d hd => by rw [id d hd])
    _ ≤ _ := base
    _ ≤ Real.exp (z*(Real.log (producto y)+2*Real.exp 1*(l*Real.log y))) := by
      apply Real.exp_le_exp.mpr; simpa only [a,mul_div_assoc,mul_sum] using mul_le_mul_of_nonneg_left ana hz
    _ = _ := by rw [Real.rpow_def_of_pos (producto_pos y),←Real.exp_add]; congr 1; ring
theorem suave_mixto (D : Finset ℕ) (y t : ℕ) (ty : t≤y) {z : ℝ} (hz : 0≤z)
    (lib : ∀ d∈D, Squarefree d) (suave : ∀ d∈D, d.primeFactors ⊆ Nat.primesLE y) :
    (∑ d∈D,pesoUmbral 2 t d * z^d.primeFactors.card/d) ≤ (producto y)^z*(producto t)^z := by
  let a := fun p : ℕ => z*(if p≤t then 2 else 1)
  have base := subconjuntos D y a (fun p => by dsimp [a]; split_ifs <;> positivity) lib suave
  have id (d : ℕ) : pesoPrimos a d = pesoUmbral 2 t d * z^d.primeFactors.card := by
    simp only [a,pesoPrimos,pesoUmbral,prod_mul_distrib,prod_const,←prod_filter,mul_comm]
  have filter : (Nat.primesLE y).filter (fun p => p≤t)=Nat.primesLE t := by
    ext p; simp only [mem_filter,Nat.mem_primesLE]; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ty,h.2⟩,h.1⟩⟩
  have eq : (∑ p∈Nat.primesLE y, a p/(p:ℝ)) =
      z*((∑ p∈Nat.primesLE y, (1:ℝ)/p)+∑ p∈Nat.primesLE t,(1:ℝ)/p) := by
    rw [←filter,sum_filter,←sum_add_distrib,mul_sum]
    apply sum_congr rfl; intro p _; by_cases h : p≤t <;> simp [a,h] <;> ring
  calc
    _ = ∑ d∈D,pesoPrimos a d/d := sum_congr rfl (fun d _ => by rw [id d])
    _ ≤ _ := base
    _ ≤ Real.exp (z*(Real.log (producto y)+Real.log (producto t))) := by
      rw [eq]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (reciprocales y) (reciprocales t)) hz)
    _ = _ := by rw [Real.rpow_def_of_pos (producto_pos y),Real.rpow_def_of_pos (producto_pos t),←Real.exp_add]; congr 1; ring
theorem primos_en_caja (P : Finset ℕ) {V L : ℝ} (vp : 0<V) (lp : 0<L)
    (banda : ∀ p∈P, p.Prime ∧ (p:ℝ)≤V ∧ V≤2*p ∧ L≤Real.log p) :
    (∑ p∈P, (1:ℝ)/p) ≤ 2*Real.log 4/L := by
  apply (le_div_iff₀ lp).mpr
  rw [sum_mul]
  have sub : P ⊆ Nat.primesLE ⌊V⌋₊ := by
    intro p hp
    obtain ⟨pp,cap,_,_⟩ := banda p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor cap,pp⟩
  have theta : (∑ p∈P,Real.log p) ≤ Real.log 4*V := by
    calc
      _ ≤ ∑ p∈Nat.primesLE ⌊V⌋₊,Real.log p :=
        sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
      _ = _ := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4*(⌊V⌋₊:ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le vp.le) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ ∑ p∈P, (2/V)*Real.log p := by
      apply sum_le_sum; intro p hp
      obtain ⟨pp,_,lower,logp⟩ := banda p hp
      have pr : (0:ℝ)<p := by exact_mod_cast pp.pos
      have reci : (1:ℝ)/p ≤ 2/V := (div_le_div_iff₀ pr vp).mpr (by linarith)
      exact mul_le_mul reci logp lp.le (by positivity)
    _ = (2/V)*∑ p∈P,Real.log p := (mul_sum ..).symm
    _ ≤ (2/V)*(Real.log 4*V) := mul_le_mul_of_nonneg_left theta (by positivity)
    _ = _ := by field_simp
theorem caja_por_cofactor (D : Finset ℕ) (P : ℕ → Finset ℕ) (b : ℕ → ℝ) (bn : ∀ d∈D,0≤b d)
    (V : ℕ → ℝ) {L : ℝ} (lp : 0<L) (vp : ∀ d∈D, 0<V d)
    (banda : ∀ d∈D,∀ p∈P d, p.Prime ∧ (p:ℝ)≤V d ∧ V d≤2*p ∧ L≤Real.log p) :
    (∑ d∈D,∑ p∈P d,b d/((p:ℝ)*d)) ≤ (2*Real.log 4/L)*∑ d∈D,b d/d := by
  rw [mul_sum]; apply sum_le_sum; intro d hd
  calc
    _ = (∑ p∈P d, (1:ℝ)/p)*(b d/d) := by rw [sum_mul]; apply sum_congr rfl; intro p _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (primos_en_caja (P d) (vp d hd) lp (banda d hd))
      (div_nonneg (bn d hd) (Nat.cast_nonneg d))
theorem peso_del_extremo {d p y : ℕ} (dp : 0<d) (pp : p.Prime) (yp : y<p)
    (suave : d.primeFactors⊆Nat.primesLE y) (z : ℝ) :
    pesoUmbral z y (p*d) = z^d.primeFactors.card := by
  have h : d.primeFactors.filter (fun q => q≤y)=d.primeFactors :=
    filter_eq_self.mpr (fun q hq => (Nat.mem_primesLE.mp (suave hq)).1)
  simp [pesoUmbral,Nat.primeFactors_mul pp.ne_zero dp.ne',pp.primeFactors,filter_insert,not_le.mpr yp,h]
structure Caja (S : Finset ℕ) (y : ℕ) (U L : ℝ) where
  primo : ℕ → ℕ
  cofactor : ℕ → ℕ
  topPos : 0<U
  escalaPos : 0<L
  descomp : ∀ u∈S, primo u * cofactor u = u
  pp : ∀ u∈S, (primo u).Prime
  grande : ∀ u∈S, y<primo u ∧ L≤Real.log (primo u)
  libre : ∀ u∈S, Squarefree (cofactor u)
  suave : ∀ u∈S, (cofactor u).primeFactors ⊆ Nat.primesLE y
  rango : ∀ u∈S, (u:ℝ)≤U ∧ U≤2*u
theorem extremos_por_cofactor {S : Finset ℕ} {y : ℕ} {U L : ℝ} (c : Caja S y U L)
    (b : ℕ → ℝ) (bn : ∀ d, 0≤b d) :
    (∑ u∈S,b (c.cofactor u)/u) ≤ (2*Real.log 4/L)*∑ d∈S.image c.cofactor,b d/d := by
  let D := S.image c.cofactor
  let F := fun d => S.filter (fun u => c.cofactor u=d)
  let P := fun d => (F d).image c.primo
  have dp (d : ℕ) (hd : d∈D) : (0:ℝ)<d := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    exact_mod_cast Nat.pos_of_ne_zero (c.libre u hu).ne_zero
  have aux (d : ℕ) (hd : d∈D) : (∑ u∈F d,b (c.cofactor u)/(u:ℝ)) =
      ∑ p∈P d,b d/((p:ℝ)*d) := by
    rw [show P d=(F d).image c.primo from rfl,sum_image]
    · apply sum_congr rfl; intro u hu
      obtain ⟨hs,eq⟩ := mem_filter.mp hu
      rw [←eq,←Nat.cast_mul,c.descomp u hs]
    · intro u hu v hv eq
      obtain ⟨us,ud⟩ := mem_filter.mp hu
      obtain ⟨vs,vd⟩ := mem_filter.mp hv
      rw [←c.descomp u us,←c.descomp v vs,eq,ud,vd]
  calc
    _ = ∑ d∈D,∑ u∈F d,b (c.cofactor u)/(u:ℝ) :=
      (sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem c.cofactor hu) _).symm
    _ = ∑ d∈D,∑ p∈P d,b d/((p:ℝ)*d) := sum_congr rfl aux
    _ ≤ _ := by
      apply caja_por_cofactor D P b (fun d _ => bn d) (fun d => U/d) c.escalaPos
        (fun d hd => div_pos c.topPos (dp d hd))
      intro d hd p hp
      obtain ⟨u,hf,rfl⟩ := mem_image.mp hp
      obtain ⟨hu,ud⟩ := mem_filter.mp hf
      have prod : (c.primo u:ℝ)*d = u := by exact_mod_cast (ud ▸ c.descomp u hu : c.primo u*d=u)
      refine ⟨c.pp u hu,(le_div_iff₀ (dp d hd)).mpr (prod ▸ (c.rango u hu).1),?_,(c.grande u hu).2⟩
      apply (div_le_iff₀ (dp d hd)).mpr
      rw [mul_assoc,prod]; exact (c.rango u hu).2
theorem extremos_girados {S : Finset ℕ} {y : ℕ} {U L z l : ℝ} (c : Caja S y U L)
    (hy : 2≤y) (hz : 0≤z) (hl : 0≤l) (ly : l*Real.log y≤1) :
    (∑ u∈S, pesoUmbral z y u*(c.cofactor u:ℝ)^l/u) ≤
      (2*Real.log 4/L)*((producto y)^z*Real.exp (2*Real.exp 1*z*(l*Real.log y))) := by
  have h := extremos_por_cofactor c (fun d => z^d.primeFactors.card*(d:ℝ)^l)
    (fun d => mul_nonneg (pow_nonneg hz _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  calc
    _ = ∑ u∈S,z^(c.cofactor u).primeFactors.card*(c.cofactor u:ℝ)^l/u := by
      apply sum_congr rfl; intro u hu
      have eq := peso_del_extremo (Nat.pos_of_ne_zero (c.libre u hu).ne_zero) (c.pp u hu) (c.grande u hu).1 (c.suave u hu) z
      rw [c.descomp u hu] at eq; rw [eq]
    _ ≤ _ := h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) c.escalaPos.le)
      apply suave_girado _ y hy hz hl ly <;> intro d hd <;> obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      · exact c.libre u hu
      · exact c.suave u hu
theorem extremos_mixtos {S : Finset ℕ} {y t : ℕ} {U L z : ℝ} (c : Caja S y U L)
    (ty : t≤y) (hz : 0≤z) :
    (∑ u∈S,pesoUmbral 2 t u*pesoUmbral z y u/u) ≤ (2*Real.log 4/L)*((producto y)^z*(producto t)^z) := by
  have h := extremos_por_cofactor c (fun d => pesoUmbral 2 t d*z^d.primeFactors.card)
    (fun d => mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hz _))
  calc
    _ = ∑ u∈S,pesoUmbral 2 t (c.cofactor u)*z^(c.cofactor u).primeFactors.card/u := by
      apply sum_congr rfl; intro u hu
      have pp := c.pp u hu
      have dp := Nat.pos_of_ne_zero (c.libre u hu).ne_zero
      have eq := peso_del_extremo dp pp (c.grande u hu).1 (c.suave u hu) z
      rw [c.descomp u hu] at eq; rw [eq]
      have e2 : pesoUmbral 2 t (c.primo u*c.cofactor u)=pesoUmbral 2 t (c.cofactor u) := by
        simp [pesoUmbral,Nat.primeFactors_mul pp.ne_zero dp.ne',pp.primeFactors,filter_insert,
          not_le.mpr (ty.trans_lt (c.grande u hu).1)]
      rw [c.descomp u hu] at e2; rw [e2]
    _ ≤ _ := h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) c.escalaPos.le)
      apply suave_mixto _ y t ty hz <;> intro d hd <;> obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      · exact c.libre u hu
      · exact c.suave u hu
end
end Erdos425.AuditoriaTernas.CofactoresIzquierdos
end
section
namespace Erdos425.AuditoriaTernas.GiroEuler
open Finset
private theorem por_primo {p t l : ℝ} (hp : 1<p) (pt : p≤t) (hl : 0≤l)
    (l4 : l≤1/4) (lt1 : l*Real.log t≤1) :
    (p-1)/(p-p^l) ≤ Real.exp ((2*Real.exp 1*l)*(Real.log p/(p-1))) := by
  have ppos : 0<p := by linarith
  have x := mul_nonneg hl (Real.log_nonneg hp.le)
  have x1 := (mul_le_mul_of_nonneg_left (Real.log_le_log ppos pt) hl).trans lt1
  have ep := Real.exp_le_exp.mpr x1
  have eb := Real.add_one_le_exp (-(l*Real.log p))
  rw [Real.exp_neg] at eb
  have epos := Real.exp_pos (l*Real.log p)
  have step := mul_le_mul_of_nonneg_right eb epos.le
  rw [inv_mul_cancel₀ epos.ne'] at step
  have growth : p^l-1 ≤ Real.exp 1*(l*Real.log p) := by
    rw [Real.rpow_def_of_pos ppos,mul_comm (Real.log p)]
    nlinarith only [step,mul_le_mul_of_nonneg_right ep x]
  have small : p^l ≤ Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
  have cap : 2*p^l ≤ p+1 := by
    nlinarith only [small,Real.sq_sqrt ppos.le,sq_nonneg (Real.sqrt p-1)]
  have den : 0<p-p^l := by linarith
  have den2 : 0<p-1 := by linarith
  have raw : (p^l-1)/(p-p^l) ≤ 2*(Real.exp 1*(l*Real.log p))/(p-1) := by
    apply (div_le_div_iff₀ den den2).mpr
    have posG := mul_nonneg (Real.exp_pos 1).le x
    nlinarith only [mul_le_mul_of_nonneg_right growth den2.le,
      mul_nonneg posG (by linarith : 0≤2*(p-p^l)-(p-1))]
  calc
    _ = (p^l-1)/(p-p^l)+1 := by field_simp; ring
    _ ≤ (2*Real.exp 1*l)*(Real.log p/(p-1))+1 := by
      convert add_le_add_left raw 1 using 1
      ring
    _ ≤ _ := Real.add_one_le_exp _
theorem multiplicador (t : ℕ) (ht : 2≤t) {l : ℝ} (hl : 0≤l) (l4 : l≤1/4)
    (lt1 : l*Real.log t≤1) :
    ∏ p∈Nat.primesLE t, (((p:ℝ)-1)/(p-(p:ℝ)^l)) ≤ Real.exp (4*Real.exp 1) := by
  calc
    _ ≤ ∏ p∈Nat.primesLE t, Real.exp ((2*Real.exp 1*l)*(Real.log p/((p:ℝ)-1))) := by
      apply prod_le_prod
      · intro p hp
        have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
        have small := Real.rpow_le_rpow_of_exponent_le pr.le (by linarith : l≤1)
        rw [Real.rpow_one] at small
        exact div_nonneg (sub_nonneg.mpr pr.le) (sub_nonneg.mpr small)
      · intro p hp
        obtain ⟨pt,pp⟩ := Nat.mem_primesLE.mp hp
        exact por_primo (by exact_mod_cast pp.one_lt) (by exact_mod_cast pt) hl l4 lt1
    _ = Real.exp ((2*Real.exp 1*l)*(∑ p∈Nat.primesLE t, Real.log p/((p:ℝ)-1))) := by
      rw [mul_sum,Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (FactorialEuler.momento_primos t ht)
        (by positivity : 0≤2*Real.exp 1*l), mul_le_mul_of_nonneg_left lt1 (by positivity : 0≤4*Real.exp 1)]
end Erdos425.AuditoriaTernas.GiroEuler
end
section
namespace Erdos425.AuditoriaTernas.MediaGirada
open Finset MediaEuler
noncomputable def giro (s : Finset ℕ) (l : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, ((p:ℝ)^l)^(n.factorization p)
private theorem un_primo (U p : ℕ) (hp : p.Prime) (b : ℕ → ℝ)
    (bn : ∀ k, 0 ≤ b k) (bm : ∀ k, 0 < k → b (p*k) ≤ b k)
    (r : ℝ) (hr : 1 ≤ r) (rp : r < p) :
    (∑ n ∈ Icc 1 U, b n * r^(n.factorization p) / n) ≤
      (((p:ℝ)-1)/(p-r)) * ∑ n ∈ Icc 1 U, b n / n := by
  let H := ∑ n ∈ Icc 1 U, b n / n
  let d := fun n : ℕ => b n * (r^(n.factorization p)-1) / n
  let D := ∑ n ∈ Icc 1 U, d n
  have dn (n : ℕ) : 0 ≤ d n := by
    exact div_nonneg (mul_nonneg (bn n) (sub_nonneg.mpr (one_le_pow₀ hr))) (Nat.cast_nonneg n)
  have pr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have local_bound (k : ℕ) (hk : 0<k) :
      (p:ℝ)*d (p*k) ≤ r*d k + (r-1)*(b k/k) := by
    have fac : (p*k).factorization p = k.factorization p + 1 := by
      simp [Nat.factorization_mul hp.ne_zero hk.ne', hp.factorization, add_comm]
    have kt : (0:ℝ)<k := by exact_mod_cast hk
    have step := mul_le_mul_of_nonneg_right (bm k hk)
      (sub_nonneg.mpr (one_le_pow₀ hr) : 0≤r^(k.factorization p+1)-1)
    dsimp [d]
    rw [fac,Nat.cast_mul]
    field_simp [pr.ne',kt.ne']
    rw [pow_succ] at step ⊢
    nlinarith only [step]
  let S := (Icc 1 U).filter (fun n => p ∣ n)
  have pd : (p:ℝ)*D = ∑ n ∈ S, (p:ℝ)*d n := by
    rw [show D=∑ n ∈ Icc 1 U, d n by rfl, mul_sum]
    symm
    apply sum_subset_zero_on_sdiff (filter_subset _ _)
    · intro n hn
      have hnd : ¬ p ∣ n := by simpa [S, (mem_sdiff.mp hn).1] using (mem_sdiff.mp hn).2
      simp [d,Nat.factorization_eq_zero_of_not_dvd hnd]
    · intro _ _; rfl
  have recu : (p:ℝ)*D ≤ r*D+(r-1)*H := by
    rw [pd]
    calc
      _ ≤ ∑ n ∈ S, (r*d (n/p)+(r-1)*(b (n/p)/(n/p:ℕ))) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn',hdiv⟩ := mem_filter.mp hn
        have eq := Nat.mul_div_cancel' hdiv
        have kp := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn').1 hdiv) hp.pos
        simpa only [eq] using local_bound (n/p) kp
      _ = ∑ k ∈ S.image (fun n => n/p), (r*d k+(r-1)*(b k/k)) := by
        symm; apply sum_image
        intro a ha c hc eq
        simpa only [Nat.mul_div_cancel' (mem_filter.mp ha).2,Nat.mul_div_cancel' (mem_filter.mp hc).2]
          using congrArg (p * ·) eq
      _ ≤ ∑ k ∈ Icc 1 U, (r*d k+(r-1)*(b k/k)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
          obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hi).1 hdiv) hp.pos,
            (Nat.div_le_self n p).trans (mem_Icc.mp hi).2⟩
        · intro k _ _
          exact add_nonneg (mul_nonneg (by linarith) (dn k))
            (mul_nonneg (by linarith) (div_nonneg (bn k) (Nat.cast_nonneg _)))
      _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum]
  have split : (∑ n ∈ Icc 1 U, b n*r^(n.factorization p)/n) = H+D := by
    dsimp [H,D,d]; rw [←sum_add_distrib]; apply sum_congr rfl; intro n _; ring
  rw [split,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr rp)]
  linarith only [recu]
private theorem giro_nn (s : Finset ℕ) (l : ℝ) (n : ℕ) : 0 ≤ giro s l n :=
  prod_nonneg (fun p _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) _)
private theorem primo_ajeno {s : Finset ℕ} {p k : ℕ} (hp : p.Prime) (ps : p∉s)
    (hk : 0<k) (l : ℝ) : giro s l (p*k) = giro s l k := by
  apply prod_congr rfl
  intro q hq
  have neq : p ≠ q := by intro he; exact ps (he ▸ hq)
  simp [Nat.factorization_mul hp.ne_zero hk.ne',hp.factorization,neq]
private theorem producto_parcial (s : Finset ℕ) (U : ℕ) (l : ℝ) (hl : 0≤l) (l1 : l<1)
    (hs : ∀ p∈s, Nat.Prime p) (F : ℕ → ℝ) (fn : ∀ n, 0≤F n)
    (fm : ∀ p k : ℕ, p.Prime → 0<k → F (p*k) ≤ F k) :
    (∑ n ∈ Icc 1 U, F n*giro s l n/n) ≤
      (∏ p ∈ s, (((p:ℝ)-1)/(p-(p:ℝ)^l))) * ∑ n ∈ Icc 1 U, F n/n := by
  induction s using Finset.induction_on with
  | empty => simp [giro]
  | @insert p s ps ih =>
    have pp := hs p (mem_insert_self p s)
    have pr : (1:ℝ)<p := by exact_mod_cast pp.one_lt
    have rp : (p:ℝ)^l<p := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt pr l1
    have recu := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have step := un_primo U p pp (fun n => F n*giro s l n)
      (fun k => mul_nonneg (fn k) (giro_nn s l k)) (fun k hk => by
        rw [primo_ajeno pp ps hk]
        exact mul_le_mul_of_nonneg_right (fm p k pp hk) (giro_nn s l k))
      ((p:ℝ)^l) (Real.one_le_rpow pr.le hl) rp
    rw [prod_insert ps,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left recu (div_nonneg (by linarith) (by linarith)))
    simpa only [giro,prod_insert ps,mul_assoc,mul_left_comm,mul_comm] using step
theorem armonica_relativa (U t : ℕ) (ht : 2≤t) (l : ℝ) (hl : 0≤l)
    (l4 : l≤1/4) (lt1 : l*Real.log t≤1) (F : ℕ → ℝ) (fn : ∀ n, 0≤F n)
    (fm : ∀ p k : ℕ, p.Prime → 0<k → F (p*k)≤F k) :
    (∑ n ∈ Icc 1 U, F n * giro (Nat.primesLE t) l n / n) ≤
      Real.exp (4*Real.exp 1) * ∑ n ∈ Icc 1 U, F n/n := by
  apply (producto_parcial _ U l hl (by linarith) (fun p hp => (Nat.mem_primesLE.mp hp).2) F fn fm).trans
  exact mul_le_mul_of_nonneg_right (GiroEuler.multiplicador t ht hl l4 lt1)
    (sum_nonneg (fun k _ => div_nonneg (fn k) (Nat.cast_nonneg k)))
private theorem peso_monotono (y : ℕ) {z : ℝ} (hz : 0≤z) (hz1 : z≤1)
    (p k : ℕ) (hp : p.Prime) (hk : 0<k) : pesoUmbral z y (p*k) ≤ pesoUmbral z y k := by
  apply pow_le_pow_of_le_one hz hz1
  apply card_le_card
  exact filter_subset_filter _ (Nat.primeFactors_mono (dvd_mul_left k p) (Nat.mul_pos hp.pos hk).ne')
private theorem giro_primaria (t p j : ℕ) (hp : p.Prime) (l : ℝ) :
    giro (Nat.primesLE t) l (p^j) = if p≤t then ((p:ℝ)^l)^j else 1 := by
  classical
  simp only [giro,Nat.factorization_pow,hp.factorization,Finsupp.smul_single,nsmul_eq_mul,mul_one]
  by_cases pt : p≤t
  · rw [if_pos pt]
    rw [prod_eq_single p]
    · simp
    · intro q _ hq; simp [ Ne.symm hq]
    · exact fun h => False.elim (h (Nat.mem_primesLE.mpr ⟨pt,hp⟩))
  · rw [if_neg pt]
    apply prod_eq_one
    intro q hq
    have ne : p≠q := by rintro rfl; exact pt (Nat.mem_primesLE.mp hq).1
    simp [ne]
private theorem giro_mul {a b : ℕ} (hc : a.Coprime b) (s : Finset ℕ) (l : ℝ) :
    giro s l (a*b) = giro s l a * giro s l b := by
  by_cases ha : a=0
  · subst a; simp_all [giro]
  by_cases hb : b=0
  · subst b; simp_all [giro]
  simp [giro,Nat.factorization_mul ha hb,pow_add,prod_mul_distrib]
theorem media (U y t : ℕ) (hu : 2≤U) (hy : 2≤y) (ht : 2≤t)
    {z l : ℝ} (hz : 0≤z) (hz1 : z≤1) (hl : 0≤l)
    (l4 : l≤1/4) (lt1 : l*Real.log t≤1) :
    (∑ n ∈ Icc 1 U, pesoUmbral z y n*giro (Nat.primesLE t) l n) ≤
      Real.exp (4*Real.exp 1) * ((Real.exp 1)^2*(2+1/Real.log 2)*
        (Real.exp 1*Real.log 4+9/Real.exp 1)) * U *
        (Real.log ((min U y:ℕ)+1:ℝ))^(z-1) := by
  let F := fun n => pesoUmbral z y n * giro (Nat.primesLE t) l n
  have fn (n : ℕ) : 0≤F n := mul_nonneg (pow_nonneg hz _) (giro_nn _ _ _)
  have fm (a b : ℕ) (hc : a.Coprime b) : F (a*b)=F a*F b := by
    dsimp [F]
    rw [giro_mul hc]
    simp only [pesoUmbral,hc.primeFactors_mul,filter_union,card_union_of_disjoint
      (hc.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)),pow_add]
    ring
  have f_le (n : ℕ) : F n ≤ giro (Nat.primesLE t) l n :=
    mul_le_of_le_one_left (giro_nn _ _ _) (pow_le_one₀ hz hz1)
  have fp (p : ℕ) (hp : p.Prime) : F p ≤ Real.exp 1 := by
    apply (f_le p).trans
    rw [←pow_one p,giro_primaria t p 1 hp l]
    split_ifs with pt
    · rw [pow_one,Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
      apply Real.exp_le_exp.mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast pt)) hl).trans lt1
    · exact Real.one_le_exp (by norm_num)
  have fj (p j : ℕ) (hp : p.Prime) (_ : 2≤j) : F (p^j) ≤ ((p^j:ℕ):ℝ)^(1/4:ℝ) := by
    apply (f_le _).trans
    rw [giro_primaria t p j hp l,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg p)]
    split_ifs
    · rw [←Real.rpow_mul_natCast (Nat.cast_nonneg p),mul_comm l]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
      exact mul_le_mul_of_nonneg_left l4 (Nat.cast_nonneg j)
    · exact Real.one_le_rpow (by exact_mod_cast hp.one_le) (by positivity)
  have harm := (armonica_relativa U t ht l hl l4 lt1 _ (fun n => pow_nonneg hz _)
    (peso_monotono y hz hz1)).trans (mul_le_mul_of_nonneg_left
      (ArmonicaUmbral.armonica U y hu hy hz hz1) (Real.exp_pos _).le)
  have med := media_con_primarias U hu F fn fm fp fj
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lu := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hu : (2:ℝ)≤U)
  have C : 0≤Real.exp 1*Real.log 4+9/Real.exp 1 := by positivity
  have w : 0≤(Real.log ((min U y:ℕ)+1:ℝ))^(z-1) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (min U y)])) _
  apply (med.trans (mul_le_mul_of_nonneg_left harm (div_nonneg (mul_nonneg C (Nat.cast_nonneg U))
    (l2.trans_le lu).le))).trans
  let K := Real.exp (4*Real.exp 1) * (Real.exp 1)^2*(Real.exp 1*Real.log 4+9/Real.exp 1) *
    U * (Real.log ((min U y:ℕ)+1:ℝ))^(z-1)
  calc
    _ = (2+1/Real.log U)*K := by dsimp [K]; field_simp [(l2.trans_le lu).ne']; ring
    _ ≤ (2+1/Real.log 2)*K := by
      apply mul_le_mul_of_nonneg_right (add_le_add_right (one_div_le_one_div_of_le l2 lu) _)
      dsimp [K]; positivity
    _ = _ := by dsimp [K]; ring
def parte (t n : ℕ) : ℕ := ∏ p ∈ Nat.primesLE t, p^(n.factorization p)
theorem giro_eq_parte (t n : ℕ) (l : ℝ) : giro (Nat.primesLE t) l n = (parte t n : ℝ)^l := by
  simp only [parte,Nat.cast_prod,Nat.cast_pow,giro]
  rw [←Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) l]
  apply prod_congr rfl; intro p _
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg p),←Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm]
theorem cola (U y t : ℕ) (hu : 2≤U) (hy : 2≤y) (ht : 2≤t)
    {z l R : ℝ} (hz : 0≤z) (hz1 : z≤1) (hl : 0≤l)
    (l4 : l≤1/4) (lt1 : l*Real.log t≤1) (hR : 0<R) :
    (∑ n ∈ (Icc 1 U).filter (fun n => R≤(parte t n : ℝ)), pesoUmbral z y n) ≤
      (Real.exp (4*Real.exp 1) * ((Real.exp 1)^2*(2+1/Real.log 2)*
        (Real.exp 1*Real.log 4+9/Real.exp 1)) * U *
        (Real.log ((min U y:ℕ)+1:ℝ))^(z-1)) / R^l := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
  rw [sum_mul]
  apply le_trans _ (media U y t hu hy ht hz hz1 hl l4 lt1)
  apply le_trans (sum_le_sum (g:=fun n => pesoUmbral z y n*giro (Nat.primesLE t) l n) _)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro k _ _; exact mul_nonneg (pow_nonneg hz _) (giro_nn _ _ _)
  · intro k hk
    rw [giro_eq_parte]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le (mem_filter.mp hk).2 hl)
      (pow_nonneg hz _)
end Erdos425.AuditoriaTernas.MediaGirada
end
section
namespace Erdos425.AuditoriaTernas.MediaMixta
open Finset MediaEuler ProductoEuler
private theorem masa_primo (U p : ℕ) (hp : p.Prime) (z : ℝ) (hz : 0≤z)
    (b : ℕ → ℝ) (bn : ∀ k, 0≤b k)
    (bm : ∀ k, 0<k → b (p*k) ≤ (if p∣k then b k else z*b k)) :
    (∑ n ∈ Icc 1 U, (if p∣n then 2 else 1 : ℝ)*b n/n) ≤
      (1+z/((p:ℝ)-1)) * ∑ n ∈ Icc 1 U, b n / n := by
  let H := ∑ n ∈ Icc 1 U, b n / n
  let d := fun n : ℕ => if p∣n then b n / n else 0
  let D := ∑ n ∈ Icc 1 U, d n
  have dn (n : ℕ) : 0≤d n := by dsimp [d]; split_ifs <;> positivity [bn n]
  have pr : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have local_bound (k : ℕ) (hk : 0<k) :
      (p:ℝ)*d (p*k) ≤ d k + z*(b k/k) := by
    have kt : (0:ℝ)<k := by exact_mod_cast hk
    have base := bm k hk
    simp only [d,dvd_mul_right,if_true,Nat.cast_mul]
    rw [show (p:ℝ)*(b (p*k) / (p*k))=b (p*k)/k by field_simp]
    by_cases pk : p∣k
    · simp only [pk,if_true] at base ⊢
      exact (div_le_div_of_nonneg_right base kt.le).trans
        (le_add_of_nonneg_right (mul_nonneg hz (div_nonneg (bn k) kt.le)))
    · simp only [pk,if_false,zero_add] at base ⊢
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right base kt.le
  let S := (Icc 1 U).filter (fun n => p ∣ n)
  have pd : (p:ℝ)*D = ∑ n ∈ S, (p:ℝ)*d n := by
    rw [show D=∑ n ∈ Icc 1 U, d n by rfl, mul_sum]
    symm
    apply sum_subset_zero_on_sdiff (filter_subset _ _)
    · intro n hn
      have hnd : ¬ p ∣ n := by simpa [S, (mem_sdiff.mp hn).1] using (mem_sdiff.mp hn).2
      simp [d,hnd]
    · intro _ _; rfl
  have recu : (p:ℝ)*D ≤ D+z*H := by
    rw [pd]
    calc
      _ ≤ ∑ n ∈ S, (d (n/p)+z*(b (n/p)/(n/p:ℕ))) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn',hdiv⟩ := mem_filter.mp hn
        have eq := Nat.mul_div_cancel' hdiv
        have kp := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn').1 hdiv) hp.pos
        simpa only [eq] using local_bound (n/p) kp
      _ = ∑ k ∈ S.image (fun n => n/p), (d k+z*(b k/k)) := by
        symm; apply sum_image
        intro a ha c hc eq
        simpa only [Nat.mul_div_cancel' (mem_filter.mp ha).2,Nat.mul_div_cancel' (mem_filter.mp hc).2]
          using congrArg (p * ·) eq
      _ ≤ ∑ k ∈ Icc 1 U, (d k+z*(b k/k)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
          obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hi).1 hdiv) hp.pos,
            (Nat.div_le_self n p).trans (mem_Icc.mp hi).2⟩
        · intro k _ _
          exact add_nonneg (dn k)
            (mul_nonneg (by linarith) (div_nonneg (bn k) (Nat.cast_nonneg _)))
      _ = _ := by rw [sum_add_distrib,←mul_sum]
  have split : (∑ n ∈ Icc 1 U, (if p∣n then 2 else 1 : ℝ)*b n/n) = H+D := by
    dsimp [H,D,d]; rw [←sum_add_distrib]; apply sum_congr rfl; intro n _
    split_ifs <;> ring
  rw [split,add_mul,one_mul,div_mul_eq_mul_div]
  change H+D ≤ H+z*H/((p:ℝ)-1)
  apply add_le_add_right
  apply (le_div_iff₀ (by linarith)).mpr
  linarith only [recu]
noncomputable def prima (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, (if p∣n then 2 else 1)
private theorem prima_nn (s : Finset ℕ) (n : ℕ) : 0≤prima s n := by
  apply prod_nonneg; intro p _; split_ifs <;> norm_num
private theorem prima_ajena (s : Finset ℕ) (hs : ∀ q∈s, Nat.Prime q) (p : ℕ)
    (hp : p.Prime) (ps : p∉s) (k : ℕ) : prima s (p*k)=prima s k := by
  apply prod_congr rfl; intro q hq
  have ne : q≠p := by rintro rfl; exact ps hq
  simp [(hs q hq).dvd_mul, (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).not.mpr ne]
private theorem peso_pk (y p k : ℕ) (hp : p.Prime) (py : p≤y) (hk : 0<k) (z : ℝ) :
    pesoUmbral z y (p*k) = if p∣k then pesoUmbral z y k else z*pesoUmbral z y k := by
  have iff : p ∈ k.primeFactors ↔ p∣k := by simp [Nat.mem_primeFactors,hp,hk.ne']
  simp only [pesoUmbral,Nat.primeFactors_mul hp.ne_zero hk.ne',hp.primeFactors,singleton_union,
    Finset.filter_insert,py,if_true]
  by_cases pk : p∣k
  · have mem : p∈k.primeFactors.filter (fun a => a≤y) := mem_filter.mpr ⟨iff.mpr pk,py⟩
    simp [pk,insert_eq_of_mem mem]
  · simp [pk,iff,py,pow_succ,mul_comm]
private theorem parcial (U y : ℕ) (s : Finset ℕ) (hs : s⊆Nat.primesLE y)
    {z : ℝ} (hz : 0≤z) :
    (∑ n ∈ Icc 1 U, prima s n*pesoUmbral z y n/n) ≤
      (∏ p ∈ s, (1+z/((p:ℝ)-1))) * ∑ n ∈ Icc 1 U, pesoUmbral z y n/n := by
  induction s using Finset.induction_on with
  | empty => simp [prima]
  | @insert p s ps ih =>
    have sp : s⊆Nat.primesLE y := (subset_insert _ _).trans hs
    obtain ⟨py,pp⟩ := Nat.mem_primesLE.mp (hs (mem_insert_self p s))
    have recu := ih sp
    have step := masa_primo U p pp z hz (fun n => prima s n*pesoUmbral z y n)
      (fun k => mul_nonneg (prima_nn s k) (pow_nonneg hz _)) (fun k hk => by
        rw [prima_ajena s (fun q hq => (Nat.mem_primesLE.mp (sp hq)).2) p pp ps,
          peso_pk y p k pp py hk]
        split_ifs <;> apply le_of_eq <;> ring)
    have pr : (1:ℝ)<p := by exact_mod_cast pp.one_lt
    rw [prod_insert ps,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left recu (by positivity))
    simpa only [prima,prod_insert ps,mul_assoc] using step
private theorem inversos (m : ℕ) :
    (∑ p∈Nat.primesLE m, (1:ℝ)/((p:ℝ)*(p-1:ℝ))) ≤ 1 := by
  have sub : Nat.primesLE m ⊆ Ico 2 (m+2) := fun p hp =>
    mem_Ico.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, by have := (Nat.mem_primesLE.mp hp).1; omega⟩
  calc
    _ ≤ ∑ p∈Ico 2 (m+2), (1:ℝ)/((p:ℝ)*(p-1:ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      have hp' : (2:ℝ)≤p := by exact_mod_cast (mem_Ico.mp hp).1
      exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    _ = 1-1/((m:ℝ)+1) := by
      rw [sum_Ico_eq_sum_range, ←AtenuacionEuler.telescopio]
      simp only [Nat.add_sub_cancel]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    _ ≤ 1 := sub_le_self _ (by positivity)
private theorem producto_prima (t : ℕ) {z : ℝ} (hz : 0≤z) (hz1 : z≤1) :
    (∏ p ∈ Nat.primesLE t, (1+z/((p:ℝ)-1))) ≤ Real.exp 1 * (producto t)^z := by
  let S := Nat.primesLE t
  have pp (p : ℕ) (hp : p∈S) : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have pos (p : ℕ) (hp : p∈S) : 0<1+z/((p:ℝ)-1) := by
    have := pp p hp; linarith [div_nonneg hz (by linarith : 0≤(p:ℝ)-1)]
  have den (p : ℕ) (hp : p∈S) : 0<1-1/(p:ℝ) := by
    have := pp p hp; exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have est (p : ℕ) (hp : p∈S) :
      Real.log (1+z/((p:ℝ)-1))-z*Real.log ((1-1/(p:ℝ))⁻¹) ≤ 1/((p:ℝ)*(p-1:ℝ)) := by
    have pr := pp p hp
    have h := AtenuacionEuler.factor (p:=(p:ℝ)) (sub_nonneg.mpr hz1) (by linarith : 1-z≤1) pr
    have num : 0 < 1-(1-z)/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    have eq : (1+z/((p:ℝ)-1)) = (1-(1-z)/(p:ℝ))/(1-1/(p:ℝ)) := by
      field_simp [(den p hp).ne',show (p:ℝ)-1≠0 by linarith,show (p:ℝ)≠0 by linarith]; ring
    rw [eq,Real.log_div num.ne' (den p hp).ne',Real.log_inv]
    linarith only [h]
  have err := (sum_le_sum est).trans (inversos t)
  rw [sum_sub_distrib,←mul_sum] at err
  have tp : 0<producto t := by
    apply prod_pos; intro p hp; simpa [one_div] using inv_pos.mpr (den p hp)
  apply (Real.log_le_log_iff (prod_pos pos) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos tp _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos tp _).ne',Real.log_exp,Real.log_rpow tp,
    Real.log_prod (fun p hp => (pos p hp).ne'),producto,
    Real.log_prod (fun p hp => by simpa [one_div] using (inv_pos.mpr (den p hp)).ne')]
  simpa only [one_div] using (show (∑ p∈S, Real.log (1+z/((p:ℝ)-1))) ≤
    1+z*∑ p∈S,Real.log ((1-1/(p:ℝ))⁻¹) by linarith only [err])
theorem armonica (U y t : ℕ) (ty : t≤y) {z : ℝ} (hz : 0≤z) (hz1 : z≤1) :
    (∑ n ∈ Icc 1 U, prima (Nat.primesLE t) n * pesoUmbral z y n/n) ≤
      (Real.exp 1 * (producto t)^z) * ∑ n ∈ Icc 1 U, pesoUmbral z y n/n := by
  apply (parcial U y _ (fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans ty,(Nat.mem_primesLE.mp hp).2⟩) hz).trans
  exact mul_le_mul_of_nonneg_right (producto_prima t hz hz1)
    (sum_nonneg (fun n _ => div_nonneg (pow_nonneg hz _) (Nat.cast_nonneg n)))
theorem prima_eq (t n : ℕ) (hn : 0<n) : prima (Nat.primesLE t) n = pesoUmbral 2 t n := by
  have h : (Nat.primesLE t).filter (fun p => p∣n)=n.primeFactors.filter (fun p => p≤t) := by
    ext p; simp [Nat.mem_primesLE,Nat.mem_primeFactors,hn.ne']; tauto
  simp only [prima,←prod_filter,h,prod_const,pesoUmbral]
theorem media (U y t : ℕ) (hu : 2≤U) (hy : 2≤y) (ht : 2≤t)
    (ty : t≤y) {z : ℝ} (hz : 0≤z) (z2 : z≤1/2) :
    (∑ n ∈ Icc 1 U, pesoUmbral 2 t n * pesoUmbral z y n) ≤
      (Real.exp 1 * (Real.exp 1 * (1+2*Real.log t))^z) *
      ((Real.exp 1)^2*(2+1/Real.log 2)*(Real.exp 1*Real.log 4+9/Real.exp 1)) *
      U * (Real.log ((min U y:ℕ)+1:ℝ))^(z-1) := by
  let F := fun n => pesoUmbral 2 t n * pesoUmbral z y n
  have nn (n : ℕ) : 0≤F n := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hz _)
  have fm (a b : ℕ) (hc : a.Coprime b) : F (a*b)=F a*F b := by
    dsimp [F]
    simp only [pesoUmbral,hc.primeFactors_mul,filter_union,card_union_of_disjoint
      (hc.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)),pow_add]
    ring
  have pow1 (p j : ℕ) (hp : p.Prime) : F (p^(j+1)) ≤ 1 := by
    dsimp [F,pesoUmbral]
    simp only [Nat.primeFactors_pow_succ,hp.primeFactors,filter_singleton]
    by_cases pt : p≤t
    · simp [pt,pt.trans ty]; linarith
    · by_cases py : p≤y <;> simp [pt,py]; linarith
  have fp (p : ℕ) (hp : p.Prime) : F p ≤ Real.exp 1 := by
    apply le_trans _ (Real.one_le_exp (by norm_num))
    simpa using pow1 p 0 hp
  have fj (p j : ℕ) (hp : p.Prime) (vj : 2≤j) : F (p^j) ≤ ((p^j:ℕ):ℝ)^(1/4:ℝ) := by
    apply le_trans _ (Real.one_le_rpow (by exact_mod_cast (pow_pos hp.pos j)) (by norm_num))
    cases j with
    | zero => omega
    | succ j => exact pow1 p j hp
  let A := Real.exp 1*(Real.exp 1*(1+2*Real.log t))^z
  have AP : 0≤A := by
    have : 0≤Real.log (t:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤t))
    dsimp [A]; positivity
  have base := armonica U y t ty hz (by linarith : z≤1)
  have mh : (∑ n ∈ Icc 1 U, F n/n) ≤ A *
      ((Real.exp 1)^2*(1+2*Real.log U)*(Real.log ((min U y:ℕ)+1:ℝ))^(z-1)) := by
    calc
      _ = ∑ n ∈ Icc 1 U, prima (Nat.primesLE t) n*pesoUmbral z y n/n := by
        apply sum_congr rfl; intro n hn; rw [prima_eq t n (mem_Icc.mp hn).1]
      _ ≤ _ := base
      _ ≤ _ := by
        apply mul_le_mul _ (ArmonicaUmbral.armonica U y hu hy hz (by linarith))
          (sum_nonneg (fun n _ => div_nonneg (pow_nonneg hz _) (Nat.cast_nonneg n))) AP
        dsimp [A]; gcongr
        · apply prod_nonneg; intro p hp
          have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
          exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
        · exact techo t ht
  have med := media_con_primarias U hu F nn fm fp fj
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lu := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hu : (2:ℝ)≤U)
  have C : 0≤Real.exp 1*Real.log 4+9/Real.exp 1 := by positivity
  have w : 0≤(Real.log ((min U y:ℕ)+1:ℝ))^(z-1) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (min U y)])) _
  apply (med.trans (mul_le_mul_of_nonneg_left mh (div_nonneg (mul_nonneg C (Nat.cast_nonneg U))
    (l2.trans_le lu).le))).trans
  let K := A*(Real.exp 1)^2*(Real.exp 1*Real.log 4+9/Real.exp 1) *
    U * (Real.log ((min U y:ℕ)+1:ℝ))^(z-1)
  calc
    _ = (2+1/Real.log U)*K := by dsimp [K]; field_simp [(l2.trans_le lu).ne']; ring
    _ ≤ (2+1/Real.log 2)*K := by
      apply mul_le_mul_of_nonneg_right (add_le_add_right (one_div_le_one_div_of_le l2 lu) _)
      dsimp [K]; positivity
    _ = _ := by dsimp [K,A]; ring
private theorem multiplicidades (y t n : ℕ) (ty : t≤y) :
    (1/2:ℝ)^(PesoCociente.Omega y n-PesoCociente.Omega t n) ≤
      pesoUmbral 2 t n*pesoUmbral (1/2) y n := by
  open PesoCociente in
  have sub : hasta t n ⊆ hasta y n := fun p hp => mem_filter.mpr
    ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans ty⟩
  let S := PesoCociente.hasta y n \ PesoCociente.hasta t n
  have card : S.card+(PesoCociente.hasta t n).card = (PesoCociente.hasta y n).card :=
    card_sdiff_add_card_eq_card sub
  have count : (∑ p∈S,n.factorization p)+PesoCociente.Omega t n = PesoCociente.Omega y n := by
    rw [PesoCociente.suma_soporte t,PesoCociente.suma_soporte y]
    exact sum_sdiff sub
  have le : S.card ≤ ∑ p∈S,n.factorization p := by
    rw [show S.card = ∑ _p∈S, (1:ℕ) by simp]; apply sum_le_sum; intro p hp
    have hn : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (mem_filter.mp (mem_sdiff.mp hp).1).1
    omega
  calc
    _ ≤ (1/2:ℝ)^S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by
      change _ = (2:ℝ)^(PesoCociente.hasta t n).card * (1/2:ℝ)^(PesoCociente.hasta y n).card
      rw [←card,pow_add]
      rw [mul_left_comm,←mul_pow]; norm_num
theorem anillo (U y t : ℕ) (hu : 2≤U) (hy : 2≤y) (ht : 2≤t) (ty : t≤y) :
    (∑ h ∈ Icc 1 U, (1/2:ℝ)^(PesoCociente.Omega y h-PesoCociente.Omega t h)) ≤
      (Real.exp 1 * (Real.exp 1 * (1+2*Real.log t))^(1/2:ℝ)) *
      ((Real.exp 1)^2*(2+1/Real.log 2)*(Real.exp 1*Real.log 4+9/Real.exp 1)) *
      U * (Real.log ((min U y:ℕ)+1:ℝ))^(-(1/2):ℝ) := by
  apply (sum_le_sum (fun n _ => multiplicidades y t n ty)).trans
  simpa only [show (1/2:ℝ)-1 = -(1/2) by norm_num] using
    media U y t hu hy ht ty (z:=1/2) (by norm_num) le_rfl
end Erdos425.AuditoriaTernas.MediaMixta
end
section
namespace Erdos425.AuditoriaTernas.VentanasMomentos
open Finset MediaEuler ProductoEuler CofactoresIzquierdos
noncomputable section
private theorem diadica (S : Finset ℕ) (f : ℕ → ℝ) {C : ℝ}
    (caja : ∀ B⊆S,∀ V : ℝ,0 < V → (∀ u∈B,(u:ℝ) ≤ V ∧ V ≤ 2*u) → ∑ u∈B,f u ≤ C)
    (k : ℕ) : ∀ B⊆S,∀ V : ℝ,0 < V → (∀ u∈B,(u:ℝ) ≤ V ∧ V ≤ 2^k*u) →
      ∑ u∈B,f u ≤ ((k:ℝ)+1)*C := by
  induction k with
  | zero =>
    intro B sub V vp ran
    simpa using caja B sub V vp (fun u hu => ⟨(ran u hu).1,by have h := (ran u hu).2; simp at h; linarith [Nat.cast_nonneg (α:=ℝ) u]⟩)
  | succ k ih =>
    intro B sub V vp ran
    let P := fun u : ℕ => V ≤ 2*(u:ℝ)
    have a := caja (B.filter P) ((filter_subset _ _).trans sub) V vp
      (fun u hu => ⟨(ran u (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩)
    have b := ih (B.filter (fun u => ¬P u)) ((filter_subset _ _).trans sub) (V/2) (by positivity)
      (fun u hu => by
        obtain ⟨hb,hp⟩ := mem_filter.mp hu
        have low := (ran u hb).2
        rw [pow_succ] at low
        change ¬V ≤ 2*(u:ℝ) at hp
        constructor <;> linarith)
    rw [←sum_filter_add_sum_filter_not B P f]
    apply (add_le_add a b).trans_eq; push_cast; ring
theorem ventana (S : Finset ℕ) (f : ℕ → ℝ) {C V a : ℝ} (cn : 0 ≤ C) (vp : 0 < V)
    (rango : ∀ u∈S,(u:ℝ) ≤ V ∧ V ≤ Real.exp a*u)
    (caja : ∀ B⊆S,∀ v : ℝ,0 < v → (∀ u∈B,(u:ℝ) ≤ v ∧ v ≤ 2*u) → ∑ u∈B,f u ≤ C) :
    ∑ u∈S,f u ≤ (2+max 0 a/Real.log 2)*C := by
  let k := ⌈max 0 a/Real.log 2⌉₊
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have exp : Real.exp a ≤ (2:ℝ)^k := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have h : max 0 a ≤ (k:ℝ)*Real.log 2 := (div_le_iff₀ l2).mp (Nat.le_ceil _)
    linarith [le_max_right (0:ℝ) a]
  apply (diadica S f caja k S (Subset.rfl) V vp (fun u hu =>
    ⟨(rango u hu).1,(rango u hu).2.trans (mul_le_mul_of_nonneg_right exp (Nat.cast_nonneg u))⟩)).trans
  apply mul_le_mul_of_nonneg_right _ cn
  have h : (k:ℝ) <  max 0 a/Real.log 2+1 := Nat.ceil_lt_add_one (div_nonneg (le_max_left _ _) l2.le)
  linarith
theorem izquierda {S : Finset ℕ} {y : ℕ} {L a C : ℝ}
    (p d : ℕ → ℕ) (lp : 0 < L) (pd : ∀ u∈S,p u*d u=u) (pp : ∀ u∈S,(p u).Prime)
    (gr : ∀ u∈S, y < p u ∧ L ≤ Real.log (p u)) (lib : ∀ u∈S,Squarefree (d u))
    (sm : ∀ u∈S,(d u).primeFactors ⊆ Nat.primesLE y)
    (v : ℝ) (vp : 0 < v) (rango : ∀ u∈S,(u:ℝ) ≤ v ∧ v ≤ Real.exp a*u)
    (f : ℕ → ℝ) (cn : 0 ≤ C)
    (locales : ∀ B⊆S,∀ V : ℝ,∀ c : Caja B y V L, c.primo=p → c.cofactor=d → ∑ u∈B,f u ≤ C) :
    ∑ u∈S,f u ≤ (2+max 0 a/Real.log 2)*C := by
  apply ventana S f cn vp rango
  intro B sub V Vp intervalo
  exact locales B sub V ⟨p,d,Vp,lp,fun u h => pd u (sub h),
    fun u h => pp u (sub h),fun u h => gr u (sub h),fun u h => lib u (sub h),
    fun u h => sm u (sub h),intervalo⟩ rfl rfl
theorem derecha (S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) {C V a : ℝ}
    (cn : 0 ≤ C) (fn : ∀ n, 0 ≤ f n) (vp : 0 < V) (minimo : ∀ u∈S,m ≤ u)
    (rango : ∀ u∈S,(u:ℝ) ≤ V ∧ V ≤ Real.exp a*u)
    (media : ∀ n, m ≤ n → ∑ u∈Icc 1 n,f u ≤ C*n) :
    (∑ u∈S,f u/u) ≤ (2+max 0 a/Real.log 2)*(2*C) := by
  apply ventana S _ (by positivity) vp rango
  intro B sub v vv ran
  by_cases ne : B.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have mu := (minimo u (sub hu)).trans (Nat.le_floor (ran u hu).1)
    have inclu : B ⊆ Icc 1 ⌊v⌋₊ := fun i hi =>
      mem_Icc.mpr ⟨hm.trans (minimo i (sub hi)),Nat.le_floor (ran i hi).1⟩
    have cnt := (sum_le_sum_of_subset_of_nonneg inclu (fun i _ _ => fn i)).trans (media _ mu)
    have total := cnt.trans (mul_le_mul_of_nonneg_left (Nat.floor_le vv.le) cn)
    calc
      _ ≤ ∑ i∈B,(2/v)*f i := by
        apply sum_le_sum; intro i hi
        have ip : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp (inclu hi)).1
        rw [div_eq_mul_inv,mul_comm (f i),←one_div]
        exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ ip vv).mpr (by linarith [(ran i hi).2])) (fn i)
      _ = (2/v)*∑ i∈B,f i := (mul_sum ..).symm
      _ ≤ (2/v)*(C*v) := mul_le_mul_of_nonneg_left total (by positivity)
      _ = _ := by field_simp
  · simp [not_nonempty_iff_eq_empty.mp ne,cn]
private theorem Ppos (y : ℕ) : 0 ≤ producto y := by
  apply prod_nonneg; intro p hp
  have pr : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
theorem izquierda_girada {S : Finset ℕ} {y : ℕ} {L a z l : ℝ}
    (p d : ℕ → ℕ) (lp : 0 < L) (pd : ∀ u∈S,p u*d u=u) (pp : ∀ u∈S,(p u).Prime)
    (gr : ∀ u∈S, y < p u ∧ L ≤ Real.log (p u)) (lib : ∀ u∈S,Squarefree (d u))
    (sm : ∀ u∈S,(d u).primeFactors ⊆ Nat.primesLE y)
    (v : ℝ) (vp : 0 < v) (rango : ∀ u∈S,(u:ℝ) ≤ v ∧ v ≤ Real.exp a*u)
    (hy : 2 ≤ y) (hz : 0 ≤ z) (hl : 0 ≤ l) (ly : l*Real.log y ≤ 1) :
    (∑ u∈S,pesoUmbral z y u*(d u:ℝ)^l/u) ≤ (2+max 0 a/Real.log 2)*
      ((2*Real.log 4/L)*((producto y)^z*Real.exp (2*Real.exp 1*z*(l*Real.log y)))) := by
  apply izquierda p d lp pd pp gr lib sm v vp rango
  · exact mul_nonneg (div_nonneg (by positivity) lp.le) (mul_nonneg (Real.rpow_nonneg (Ppos y) _) (Real.exp_pos _).le)
  · intro B _ V c _ cd
    simpa only [cd] using extremos_girados c hy hz hl ly
theorem izquierda_mixta {S : Finset ℕ} {y t : ℕ} {L a z : ℝ}
    (p d : ℕ → ℕ) (lp : 0 < L) (pd : ∀ u∈S,p u*d u=u) (pp : ∀ u∈S,(p u).Prime)
    (gr : ∀ u∈S, y < p u ∧ L ≤ Real.log (p u)) (lib : ∀ u∈S,Squarefree (d u))
    (sm : ∀ u∈S,(d u).primeFactors ⊆ Nat.primesLE y)
    (v : ℝ) (vp : 0 < v) (rango : ∀ u∈S,(u:ℝ) ≤ v ∧ v ≤ Real.exp a*u)
    (ty : t ≤ y) (hz : 0 ≤ z) :
    (∑ u∈S,pesoUmbral 2 t u*pesoUmbral z y u/u) ≤ (2+max 0 a/Real.log 2)*
      ((2*Real.log 4/L)*((producto y)^z*(producto t)^z)) := by
  apply izquierda p d lp pd pp gr lib sm v vp rango
  · exact mul_nonneg (div_nonneg (by positivity) lp.le) (mul_nonneg (Real.rpow_nonneg (Ppos y) _) (Real.rpow_nonneg (Ppos t) _))
  · intro B _ V c _ _; exact extremos_mixtos c ty hz
def K := (Real.exp 1)^2*(2+1/Real.log 2)*(Real.exp 1*Real.log 4+9/Real.exp 1)
def ahorro (m : ℕ) (z : ℝ) := (Real.log ((m:ℝ)+1))^(z-1)
private theorem ah_nn (m : ℕ) (z : ℝ) : 0 ≤ ahorro m z :=
  Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])) _
private theorem ah_le {m n y : ℕ} {z : ℝ} (hm : 2 ≤ m) (mn : m ≤ n) (my : m ≤ y) (z1 : z ≤ 1) :
    ahorro (min n y) z ≤ ahorro m z := by
  apply Real.rpow_le_rpow_of_nonpos
  · apply Real.log_pos; exact_mod_cast (show 1 < m+1 by omega)
  · apply Real.log_le_log (by positivity); exact_mod_cast Nat.add_le_add_right (le_min mn my) 1
  · linarith
theorem derecha_girada {S : Finset ℕ} {m y t : ℕ} {V a z l : ℝ} (hm : 2 ≤ m) (my : m ≤ y)
    (ht : 2 ≤ t) (hz : 0 ≤ z) (z1 : z ≤ 1) (hl : 0 ≤ l) (l4 : l ≤ 1/4) (lt1 : l*Real.log t ≤ 1)
    (vp : 0 < V) (minimo : ∀ u∈S,m ≤ u) (rango : ∀ u∈S,(u:ℝ) ≤ V ∧ V ≤ Real.exp a*u) :
    (∑ u∈S,(pesoUmbral z y u*(MediaGirada.parte t u:ℝ)^l)/u)  ≤
      (2+max 0 a/Real.log 2)*(2*(Real.exp (4*Real.exp 1)*K*ahorro m z)) := by
  have kp : 0 ≤ K := by dsimp [K]; positivity
  apply derecha S m (by omega) _ (mul_nonneg (mul_nonneg (Real.exp_pos _).le kp) (ah_nn _ _))
    (fun n => mul_nonneg (pow_nonneg hz _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) vp minimo rango
  intro n mn
  have h := MediaGirada.media n y t (hm.trans mn) (hm.trans my) ht hz z1 hl l4 lt1
  simp only [MediaGirada.giro_eq_parte] at h
  apply h.trans
  calc
    _ ≤ (Real.exp (4*Real.exp 1)*K*n)*ahorro m z := mul_le_mul_of_nonneg_left
      (ah_le hm mn my z1) (mul_nonneg (mul_nonneg (Real.exp_pos _).le kp) (Nat.cast_nonneg n))
    _ = _ := by ring
theorem derecha_mixta {S : Finset ℕ} {m y t : ℕ} {V a z : ℝ} (hm : 2 ≤ m) (my : m ≤ y)
    (ht : 2 ≤ t) (ty : t ≤ y) (hz : 0 ≤ z) (z2 : z ≤ 1/2)
    (vp : 0 < V) (minimo : ∀ u∈S,m ≤ u) (rango : ∀ u∈S,(u:ℝ) ≤ V ∧ V ≤ Real.exp a*u) :
    let F := Real.exp 1*(Real.exp 1*(1+2*Real.log t))^z
    (∑ u∈S,(pesoUmbral 2 t u*pesoUmbral z y u)/u)  ≤
      (2+max 0 a/Real.log 2)*(2*(F*K*ahorro m z)) := by
  dsimp only
  let F := Real.exp 1*(Real.exp 1*(1+2*Real.log t))^z
  have kp : 0 ≤ K := by dsimp [K]; positivity
  have fp : 0 ≤ F := by
    have : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    dsimp [F]; positivity
  apply derecha S m (by omega) _ (mul_nonneg (mul_nonneg fp kp) (ah_nn _ _))
    (fun n => mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hz _)) vp minimo rango
  intro n mn
  apply (MediaMixta.media n y t (hm.trans mn) (hm.trans my) ht ty hz z2).trans
  calc
    _ ≤ (F*K*n)*ahorro m z := mul_le_mul_of_nonneg_left (ah_le hm mn my (by linarith : z ≤ 1))
      (mul_nonneg (mul_nonneg fp kp) (Nat.cast_nonneg n))
    _ = _ := by ring
theorem ventana_opuesta {u v N U a : ℝ} (vp : 0 < v) (cap : 0 < U)
    (rango : u≤U ∧ U≤Real.exp a*u) (banda : N≤2*(u*v) ∧ u*v≤N) :
    v ≤ N*Real.exp a/U ∧ N*Real.exp a/U ≤ Real.exp (a+Real.log 2)*v := by
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  constructor
  · apply (le_div_iff₀ cap).mpr
    nlinarith only [mul_le_mul_of_nonneg_right rango.2 vp.le,
      mul_le_mul_of_nonneg_right banda.2 (Real.exp_pos a).le]
  · apply (div_le_iff₀ cap).mpr
    have h : N≤2*(U*v) := banda.1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right rango.1 vp.le) (by norm_num))
    nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos a).le]
theorem ventana_adaptativa {M t u : ℝ}
    (inferior : M*Real.exp (-2*t)≤u) (superior : u≤M*Real.exp (-t/2)) :
    u≤M*Real.exp (-t/2) ∧ M*Real.exp (-t/2)≤Real.exp (3*t/2)*u := by
  refine ⟨superior,?_⟩
  have id : M*Real.exp (-t/2) = Real.exp (3*t/2)*(M*Real.exp (-2*t)) := by
    rw [mul_left_comm,←Real.exp_add]; congr 2; ring
  exact id.le.trans (mul_le_mul_of_nonneg_left inferior (Real.exp_pos _).le)
end
end Erdos425.AuditoriaTernas.VentanasMomentos
end
section
namespace Erdos425.AuditoriaTernas.CortesAdaptativos
open Finset CruceExcepciones TrasladosDelGrupo
open MediaGirada (parte)
noncomputable section
def distinguido (y u : ℕ) := u / suave y u
private theorem suaves (y m : ℕ) : (suave y m).primeFactors = m.primeFactors.filter (· ≤ y) := by
  apply Nat.primeFactors_prod
  intro p hp; exact (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
private theorem suave_pos (y m : ℕ) : 0 < suave y m := by
  apply prod_pos; intro p hp; exact (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
theorem factores {A : Finset ℕ} {P : ℕ → ℕ} {y u v : ℕ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (e : (u,v)∈adaptativo A P y) :
    u*v∈A ∧ distinguido y u=P (u*v) ∧ distinguido y u*suave y u=u ∧
    Squarefree (suave y u) ∧ (suave y u).primeFactors⊆Nat.primesLE y ∧
    (u*v)/P (u*v)=suave y u*v := by
  obtain ⟨m,hm,eq,pu,lim⟩ := (mem_adaptativo sq).mp e
  subst m
  obtain ⟨pprim,py⟩ := pr _ hm
  obtain ⟨d,hd⟩ := pu
  have dm : d ∣ suave y (u*v) := by
    have eqdiv : P (u*v)*d ∣ P (u*v)*suave y (u*v) := (dvd_of_eq hd.symm).trans lim
    exact Nat.dvd_of_mul_dvd_mul_left pprim.pos eqdiv
  have sd : Squarefree d := (sq _ hm).of_mul_left.squarefree_of_dvd (show d ∣ u from ⟨P (u*v),hd.trans (Nat.mul_comm ..)⟩)
  have sm : d.primeFactors⊆Nat.primesLE y := by
    intro x hx
    have := Nat.primeFactors_mono dm (suave_pos y (u*v)).ne' hx
    rw [suaves] at this
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp this).2,(Nat.mem_primeFactors.mp hx).1⟩
  have canon : suave y u=d := by
    have h : d.primeFactors.filter (· ≤ y) = d.primeFactors :=
      filter_eq_self.mpr (fun x hx => (Nat.mem_primesLE.mp (sm hx)).1)
    have primes := congrArg Nat.primeFactors hd
    rw [Nat.primeFactors_mul pprim.ne_zero sd.ne_zero,pprim.primeFactors] at primes
    simp only [suave,primes,singleton_union,filter_insert,not_le.mpr py,if_false,h,id_eq]
    exact Nat.prod_primeFactors_of_squarefree sd
  have divp : u/d=P (u*v) := (Nat.div_eq_of_eq_mul_left sd.ne_zero.bot_lt hd)
  have divid : u*v=P (u*v)*(d*v) := by simpa only [←Nat.mul_assoc] using congrArg (·*v) hd
  refine ⟨hm,by simpa only [distinguido,canon] using divp,?_,canon ▸ sd,canon ▸ sm,?_⟩
  · simpa only [distinguido,canon,divp] using hd.symm
  · rw [canon]; exact Nat.div_eq_of_eq_mul_right pprim.pos divid
theorem parte_producto {d v : ℕ} (q : ℕ) (hd : d≠0) (hv : v≠0)
    (sm : d.primeFactors⊆Nat.primesLE q) : parte q (d*v)=d*parte q v := by
  have id : parte q d=d := by
    calc
      _ = ∏ p∈d.primeFactors,p^(d.factorization p) := by
        symm; apply prod_subset sm; intro p _ hn
        have val : d.factorization p=0 := not_ne_iff.mp (fun h => hn (Finsupp.mem_support_iff.mpr h))
        simp [val]
      _ = _ := Nat.prod_factorization_pow_eq_self hd
  simp only [parte,Nat.factorization_mul hd hv,Finsupp.add_apply,pow_add,prod_mul_distrib] at id ⊢
  rw [id]
def cola (E : Aristas) (y q : ℕ) (R : ℝ) : Marca :=
  ⟨(E.image Prod.fst).filter (fun u => R < (suave y u:ℝ)),
   (E.image Prod.snd).filter (fun v => R < (parte q v:ℝ))⟩
theorem cubre_cola {A : Finset ℕ} {P : ℕ → ℕ} {y q : ℕ} {R : ℝ} (rr : 0 ≤ R)
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m) (yq : y ≤ q)
    (previo : ∀ m∈A,R^2 < (parte q (m/P m):ℝ)) :
    ∀ e∈adaptativo A P y,pasa (cola (adaptativo A P y) y q R) e := by
  rintro ⟨u,v⟩ edge
  obtain ⟨hm,_,_,sd,sm,co⟩ := factores sq pr edge
  have s := previo _ hm
  rw [co,parte_producto q sd.ne_zero (sq _ hm).of_mul_right.ne_zero
    (fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp (sm hp)).1.trans yq,(Nat.mem_primesLE.mp (sm hp)).2⟩),Nat.cast_mul] at s
  have or : R < (suave y u:ℝ) ∨ R < (parte q v:ℝ) := by
    by_contra! h
    have hh := mul_le_mul h.1 h.2 (Nat.cast_nonneg _) rr
    nlinarith only [s,hh]
  rcases or with h | h
  · exact Or.inl (mem_filter.mpr ⟨mem_image_of_mem Prod.fst edge,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_image_of_mem Prod.snd edge,h⟩)
def abundantes (E : Aristas) (Y k : ℕ) : Marca :=
  ⟨(E.image Prod.fst).filter (fun u => k/2 < (PesoCociente.hasta Y u).card),
   (E.image Prod.snd).filter (fun v => k/2 < (PesoCociente.hasta Y v).card)⟩
theorem cubre_abundantes (E : Aristas) {u v Y k : ℕ} (he : (u,v)∈E) (nz : u*v≠0)
    (h : k < (PesoCociente.hasta Y (u*v)).card) : pasa (abundantes E Y k) (u,v) := by
  have card : (PesoCociente.hasta Y (u*v)).card ≤ (PesoCociente.hasta Y u).card+(PesoCociente.hasta Y v).card := by
    simp only [PesoCociente.hasta,Nat.primeFactors_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),filter_union]
    exact Finset.card_union_le _ _
  by_cases hi : k/2 < (PesoCociente.hasta Y u).card
  · exact Or.inl (mem_filter.mpr ⟨mem_image_of_mem Prod.fst he,hi⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_image_of_mem Prod.snd he,show k/2 < (PesoCociente.hasta Y v).card by omega⟩)
theorem geometria {A : Finset ℕ} {P : ℕ→ℕ} {y : ℕ} {M t : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 ≤ M) (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    {u v : ℕ} (e : (u,v)∈adaptativo A P y) :
    M*Real.exp (-2*t) ≤ u ∧ (u:ℝ) ≤ M*Real.exp (-t/2) := by
  obtain ⟨hm,ident,reparto,sd,sm,co⟩ := factores sq pr e
  have dpos : (1:ℝ) ≤ suave y u := by exact_mod_cast suave_pos y u
  have vpos : 0 < parte y v := prod_pos (fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _)
  have hcap := corte _ hm
  rw [co,parte_producto y sd.ne_zero (sq _ hm).of_mul_right.ne_zero sm,Nat.cast_mul] at hcap
  have dcap : (suave y u:ℝ) ≤ Real.exp (t/2) := by
    have one : (1:ℝ) ≤ parte y v := by exact_mod_cast vpos
    nlinarith only [hcap,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) (suave y u))]
  rw [ident] at reparto
  have id : (P (u*v):ℝ)*(suave y u:ℝ)=u := by exact_mod_cast reparto
  refine ⟨(escala _ hm).1.trans ?_,?_⟩
  · rw [←id]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) dpos
  · calc
      _ = _ := id.symm
      _ ≤ (M*Real.exp (-t))*Real.exp (t/2) := mul_le_mul (escala _ hm).2 dcap (Nat.cast_nonneg _) (mul_nonneg mp (Real.exp_pos _).le)
      _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
private theorem datos {A : Finset ℕ} {P : ℕ→ℕ} {y : ℕ} {M t L : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 < M) (gr : ∀ m∈A,L ≤ Real.log (P m))
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (S : Finset ℕ) (sub : S ⊆ (adaptativo A P y).image Prod.fst)
    (u : ℕ) (hu : u∈S) :
      distinguido y u*suave y u=u ∧ (distinguido y u).Prime ∧
      (y < distinguido y u ∧ L ≤ Real.log (distinguido y u)) ∧ Squarefree (suave y u) ∧
      (suave y u).primeFactors⊆Nat.primesLE y ∧
      ((u:ℝ) ≤ M*Real.exp (-t/2) ∧ M*Real.exp (-t/2) ≤ Real.exp (3*t/2)*u) := by
    obtain ⟨⟨x,v⟩,he,rfl⟩ := mem_image.mp (sub hu)
    obtain ⟨hm,ident,prod,sd,sm,_⟩ := factores sq pr he
    obtain ⟨lo,hi⟩ := geometria sq pr mp.le escala corte he
    refine ⟨prod,ident ▸ (pr _ hm).1,ident ▸ ⟨(pr _ hm).2,gr _ hm⟩,sd,sm,?_⟩
    exact VentanasMomentos.ventana_adaptativa lo hi
theorem momento_izquierdo {A : Finset ℕ} {P : ℕ→ℕ} {y : ℕ} {M t L z l : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 < M) (lp : 0 < L) (gr : ∀ m∈A,L ≤ Real.log (P m))
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (hy : 2 ≤ y) (hz : 0 ≤ z) (hl : 0 ≤ l) (ly : l*Real.log y ≤ 1)
    (S : Finset ℕ) (sub : S ⊆ (adaptativo A P y).image Prod.fst) :
    (∑ u∈S,MediaEuler.pesoUmbral z y u*(suave y u:ℝ)^l/u)  ≤
      (2+max 0 (3*t/2)/Real.log 2)*((2*Real.log 4/L)*
        ((ProductoEuler.producto y)^z*Real.exp (2*Real.exp 1*z*(l*Real.log y)))) := by
  have localU := datos sq pr mp gr escala corte S sub
  exact VentanasMomentos.izquierda_girada (distinguido y) (suave y) lp (fun u hu => (localU u hu).1)
    (fun u hu => (localU u hu).2.1) (fun u hu => (localU u hu).2.2.1)
    (fun u hu => (localU u hu).2.2.2.1) (fun u hu => (localU u hu).2.2.2.2.1)
    _ (mul_pos mp (Real.exp_pos _)) (fun u hu => (localU u hu).2.2.2.2.2) hy hz hl ly
theorem momento_izquierdo_mixto {A : Finset ℕ} {P : ℕ→ℕ} {y Y : ℕ} {M t L z : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 < M) (lp : 0 < L) (gr : ∀ m∈A,L ≤ Real.log (P m))
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (Yy : Y ≤ y) (hz : 0 ≤ z)
    (S : Finset ℕ) (sub : S ⊆ (adaptativo A P y).image Prod.fst) :
    (∑ u∈S,MediaEuler.pesoUmbral 2 Y u*MediaEuler.pesoUmbral z y u/u)  ≤
      (2+max 0 (3*t/2)/Real.log 2)*((2*Real.log 4/L)*
        ((ProductoEuler.producto y)^z*(ProductoEuler.producto Y)^z)) := by
  have localU := datos sq pr mp gr escala corte S sub
  exact VentanasMomentos.izquierda_mixta (distinguido y) (suave y) lp (fun u hu => (localU u hu).1)
    (fun u hu => (localU u hu).2.1) (fun u hu => (localU u hu).2.2.1)
    (fun u hu => (localU u hu).2.2.2.1) (fun u hu => (localU u hu).2.2.2.2.1)
    _ (mul_pos mp (Real.exp_pos _)) (fun u hu => (localU u hu).2.2.2.2.2) Yy hz
def topeDerecho (N : ℕ) (M t : ℝ) := (N:ℝ)*Real.exp (3*t/2)/(M*Real.exp (-t/2))
private theorem datos_der {A : Finset ℕ} {P : ℕ→ℕ} {y N m₀ : ℕ} {M t : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 < M)
    (base : (2:ℝ)*m₀*(M*Real.exp (-t/2)) ≤ N)
    (banda : ∀ m∈A,N<2*m ∧ m ≤ N)
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (S : Finset ℕ) (sub : S⊆(adaptativo A P y).image Prod.snd) (v : ℕ) (hv : v∈S) :
    m₀ ≤ v ∧ (v:ℝ) ≤ topeDerecho N M t ∧ topeDerecho N M t ≤ Real.exp (3*t/2+Real.log 2)*v := by
  obtain ⟨⟨u,w⟩,he,rfl⟩ := mem_image.mp (sub hv)
  obtain ⟨hmem,_,_,_,_,_⟩ := factores sq pr he
  obtain ⟨lo,hi⟩ := geometria sq pr mp.le escala corte he
  have bnd := banda _ hmem
  have b1 : (N:ℝ) < 2*((u:ℝ)*w) := by exact_mod_cast bnd.1
  have b2 : (u:ℝ)*w ≤ N := by exact_mod_cast bnd.2
  have wp : (0:ℝ)<w := by exact_mod_cast (sq _ hmem).of_mul_right.ne_zero.bot_lt
  have pos : 0 < M*Real.exp (-t/2) := mul_pos mp (Real.exp_pos _)
  refine ⟨?_,VentanasMomentos.ventana_opuesta wp pos (VentanasMomentos.ventana_adaptativa lo hi) ⟨b1.le,b2⟩⟩
  change m₀ ≤ w
  have h := mul_le_mul_of_nonneg_right hi wp.le
  have bound : (m₀:ℝ)*(M*Real.exp (-t/2)) ≤ w*(M*Real.exp (-t/2)) := by nlinarith only [base,b1,h]
  exact_mod_cast (le_of_mul_le_mul_right bound pos)
theorem momento_derecho {A : Finset ℕ} {P : ℕ→ℕ} {y q N m₀ : ℕ} {M t z l : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 < M) (hN : 0<N) (hm : 2 ≤ m₀) (my : m₀ ≤ y)
    (base : (2:ℝ)*m₀*(M*Real.exp (-t/2)) ≤ N)
    (banda : ∀ m∈A,N<2*m ∧ m ≤ N)
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (hq : 2 ≤ q) (hz : 0 ≤ z) (z1 : z ≤ 1) (hl : 0 ≤ l) (l4 : l ≤ 1/4) (lq : l*Real.log q ≤ 1)
    (S : Finset ℕ) (sub : S⊆(adaptativo A P y).image Prod.snd) :
    (∑ v∈S,MediaEuler.pesoUmbral z y v*(parte q v:ℝ)^l/v)  ≤
      (2+max 0 (3*t/2+Real.log 2)/Real.log 2)*(2*(Real.exp (4*Real.exp 1)*VentanasMomentos.K*
      VentanasMomentos.ahorro m₀ z)) := by
  have h := datos_der sq pr mp base banda escala corte S sub
  have pos : 0 < topeDerecho N M t := by unfold topeDerecho; positivity
  exact VentanasMomentos.derecha_girada hm my hq hz z1 hl l4 lq pos
    (fun v hv => (h v hv).1) (fun v hv => (h v hv).2)
theorem momento_derecho_mixto {A : Finset ℕ} {P : ℕ→ℕ} {y Y N m₀ : ℕ} {M t z : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0 < M) (hN : 0<N) (hm : 2 ≤ m₀) (my : m₀ ≤ y)
    (base : (2:ℝ)*m₀*(M*Real.exp (-t/2)) ≤ N)
    (banda : ∀ m∈A,N<2*m ∧ m ≤ N)
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (hY : 2 ≤ Y) (Yy : Y ≤ y) (hz : 0 ≤ z) (z2 : z ≤ 1/2)
    (S : Finset ℕ) (sub : S⊆(adaptativo A P y).image Prod.snd) :
    (∑ v∈S,MediaEuler.pesoUmbral 2 Y v*MediaEuler.pesoUmbral z y v/v)  ≤
      (2+max 0 (3*t/2+Real.log 2)/Real.log 2)*(2*((Real.exp 1*(Real.exp 1*(1+2*Real.log Y))^z)*
      VentanasMomentos.K*VentanasMomentos.ahorro m₀ z)) := by
  have h := datos_der sq pr mp base banda escala corte S sub
  have pos : 0 < topeDerecho N M t := by unfold topeDerecho; positivity
  exact VentanasMomentos.derecha_mixta hm my hY Yy hz z2 pos
    (fun v hv => (h v hv).1) (fun v hv => (h v hv).2)
end
end Erdos425.AuditoriaTernas.CortesAdaptativos
end
section
namespace Erdos425.AuditoriaTernas.MomentosMarcados
open Finset CruceExcepciones CortesAdaptativos
open ReferenciasObservadas (total momento)
open MediaEuler (pesoUmbral)
noncomputable section
private theorem nn (y x : ℕ) : 0 ≤ momento y x := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
def ponderado (E : Aristas) (y : ℕ) (v : PreimagenesEtapa.Arista → ℕ) (f : ℕ→ℝ) :=
  ∑ x∈E.image v, f x*momento y x
def maximo (E : Aristas) (y : ℕ) (f g : ℕ→ℝ) :=
  max (total E y Prod.snd * ponderado E y Prod.fst f) (ponderado E y Prod.snd g * total E y Prod.fst)
private theorem recargo (E : Aristas) (y : ℕ) (v : PreimagenesEtapa.Arista → ℕ) (S : Finset ℕ)
    (f : ℕ→ℝ) {B : ℝ} (bp : 0<B) (fn : ∀ x,0 ≤ f x) (cargo : ∀ x∈S,B ≤ f x) :
    marcado E y v S ≤ ponderado E y v f/B := by
  apply (le_div_iff₀ bp).mpr
  rw [marcado,sum_mul]
  apply (sum_le_sum (g:=fun x => f x*momento y x) (fun x hx => by
    simpa only [mul_comm (momento y x)] using mul_le_mul_of_nonneg_right (cargo x (mem_inter.mp hx).2) (nn y x))).trans
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun x _ _ => mul_nonneg (fn x) (nn y x))
theorem desde_momentos (E : Aristas) (y : ℕ) (m : Marca) (f g : ℕ→ℝ) {B : ℝ}
    (bp : 0<B) (fn : ∀ x,0 ≤ f x) (gn : ∀ x,0 ≤ g x)
    (iz : ∀ x∈m.izq,B ≤ f x) (de : ∀ x∈m.der,B ≤ g x) :
    productoMarcado E y m ≤ maximo E y f g/B := by
  apply max_le
  · calc
      _ ≤ total E y Prod.snd * (ponderado E y Prod.fst f/B) := mul_le_mul_of_nonneg_left
        (recargo E y _ _ _ bp fn iz) (sum_nonneg (fun x _ => nn y x))
      _ = _ := (mul_div_assoc ..).symm
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left ..) bp.le
  · calc
      _ ≤ (ponderado E y Prod.snd g/B)*total E y Prod.fst := mul_le_mul_of_nonneg_right
        (recargo E y _ _ _ bp gn de) (sum_nonneg (fun x _ => nn y x))
      _ = _ := div_mul_eq_mul_div ..
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right ..) bp.le
theorem cola_girada (E : Aristas) (y q : ℕ) {R l : ℝ} (rp : 0<R) (hl : 0 ≤ l) :
    productoMarcado E y (cola E y q R) ≤ maximo E y (fun u => (suave y u:ℝ)^l)
      (fun v => (MediaGirada.parte q v:ℝ)^l)/R^l :=
  desde_momentos E y _ _ _ (Real.rpow_pos_of_pos rp _) (fun u => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun u hu => Real.rpow_le_rpow rp.le (mem_filter.mp hu).2.le hl)
    (fun v hv => Real.rpow_le_rpow rp.le (mem_filter.mp hv).2.le hl)
theorem abundancia_mixta (E : Aristas) (y Y k : ℕ) :
    productoMarcado E y (abundantes E Y k)  ≤
      maximo E y (pesoUmbral 2 Y) (pesoUmbral 2 Y)/(2:ℝ)^(k/2+1) := by
  apply desde_momentos _ _ _ _ _ (by positivity) (fun x => pow_nonneg (by norm_num) _) (fun x => pow_nonneg (by norm_num) _)
  · intro u hu
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt (mem_filter.mp hu).2)
  · intro v hv
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt (mem_filter.mp hv).2)
theorem identidad_momento (y x : ℕ) : momento y x=pesoUmbral (1/4) y x/x := by
  unfold momento peso pesoUmbral
  push_cast
  rw [pow_right_comm]; norm_num
end
end Erdos425.AuditoriaTernas.MomentosMarcados
end
section
namespace Erdos425.AuditoriaTernas.EscalaDeAltas
open Finset
noncomputable section
def umbral (a : ℝ) := ⌊Real.exp a⌋₊
theorem redondeo {a : ℝ} (ha : 2 ≤ a) :
    2 ≤ umbral a ∧ Real.log (umbral a) ≤ a ∧ a ≤ Real.log ((umbral a:ℝ)+1) := by
  have u : 2 ≤ umbral a := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp a])
  refine ⟨u,?_,?_⟩
  · exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < umbral a)) (Nat.floor_le (Real.exp_pos a).le)).trans_eq (Real.log_exp a)
  · exact (Real.log_exp a).symm.le.trans (Real.log_le_log (Real.exp_pos _) (Nat.lt_floor_add_one _).le)
theorem base_derecha {t L : ℝ} {a : ℝ} (atop : a ≤ t/2) (lp : 3 ≤ L) :
    2*(umbral a:ℝ)*(Real.exp (2*L/3)*Real.exp (-t/2)) ≤ Real.exp L := by
  have u : (umbral a:ℝ) ≤ Real.exp a := Nat.floor_le (Real.exp_pos _).le
  calc
    _ ≤ 2*Real.exp a*(Real.exp (2*L/3)*Real.exp (-t/2)) := by gcongr
    _ = 2*Real.exp (a+2*L/3-t/2) := by rw [show a+2*L/3-t/2=a+(2*L/3+-t/2) by ring,Real.exp_add a,Real.exp_add]; ring
    _ ≤ Real.exp (L/3)*Real.exp (2*L/3) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (L/3)]
    _ = _ := by rw [←Real.exp_add]; congr 1; ring
theorem identidad {n t L X D h p z : ℝ} (np : 0<n) (tp : 0<t) (lp : 0<L) (xp : 0<X)
    (dp : 0<D) (hp : 0<h) (pp : 0<p) (zp : 0<z) :
    (16*(p*n*X^(1/2:ℝ)*(t/D)^(-(1/2):ℝ))*n*
      (z*(t/L)*t*(t/D)^(-(1/2):ℝ)))^(1/3:ℝ) /
      ((t/L)^(1/6:ℝ)/h^2)^(1/6:ℝ) =
    (16*p*z)^(1/3:ℝ)*n^(2/3:ℝ)*X^(1/6:ℝ)*(t/L)^(11/36:ℝ)*(D*h)^(1/3:ℝ) := by
  apply Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; positivity) (by apply Set.mem_Ioi.mpr; positivity)
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_div (by positivity) (by positivity)]
               | rw [Real.log_rpow (by positivity)] | rw [Real.log_pow]
  ring
theorem giro {t D : ℝ} (tp : 0<t) (dp : 0<D) :
    (Real.exp (t/4))^(1/(2*(t/D)):ℝ) = Real.exp (D/8) := by
  rw [←Real.exp_mul]; congr 1; field_simp; ring
theorem sexto (D : ℝ) : (Real.exp (-D/8))^(1/6:ℝ) = Real.exp (-D/48) := by
  rw [←Real.exp_mul]; congr 1; ring
end
end Erdos425.AuditoriaTernas.EscalaDeAltas
end
section
namespace Erdos425.AuditoriaTernas.PrimerCorteDeLista
open Finset EscalaDeAltas CortesAdaptativos
noncomputable section
open scoped Classical
def grande (m : ℕ) := m.primeFactors.sup id
theorem grande_primo {m : ℕ} (hm : 1 < m) : (grande m).Prime := by
  have ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup _ ne (id : ℕ→ℕ)
  exact (by simpa [grande,eq] using (Nat.mem_primeFactors.mp hp).1)
def y (t : ℝ) (j : ℕ) := umbral (t/(2:ℝ)^j)
def cumple (m : ℕ) (t : ℝ) (j : ℕ) : Prop :=
  (MediaGirada.parte (y t j) (m/grande m):ℝ) ≤ Real.exp (t/2)
def grupo (A : Finset ℕ) (M t : ℝ) (j : ℕ) := A.filter (fun m =>
  M*Real.exp (-2*t) < grande m ∧ (grande m:ℝ) ≤ M*Real.exp (-t) ∧
  4≤j ∧ cumple m t j ∧ ∀ h<j,4≤h → ¬ cumple m t h)
theorem unico {A : Finset ℕ} {m j k : ℕ} {M t : ℝ}
    (a : m∈grupo A M t j) (b : m∈grupo A M t k) : j=k := by
  have x := (mem_filter.mp a).2
  have z := (mem_filter.mp b).2
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim (z.2.2.2.2 j h x.2.2.1 x.2.2.2.1)
  · exact h
  · exact False.elim (x.2.2.2.2 k h z.2.2.1 z.2.2.2.1)
theorem cobertura {A : Finset ℕ} {m J : ℕ} {M t : ℝ} (hm : m∈A) (hj : 4≤J)
    (esc : M*Real.exp (-2*t) < grande m ∧ (grande m:ℝ) ≤ M*Real.exp (-t))
    (ultimo : cumple m t J) : ∃ j≤J,m∈grupo A M t j := by
  have ex : ∃ j,4≤j ∧ cumple m t j := ⟨J,hj,ultimo⟩
  exact ⟨Nat.find ex,Nat.find_min' ex ⟨hj,ultimo⟩,mem_filter.mpr ⟨hm,esc.1,esc.2,
    (Nat.find_spec ex).1,(Nat.find_spec ex).2,fun h lt lo ok => Nat.find_min ex lt ⟨lo,ok⟩⟩⟩
theorem anterior {A : Finset ℕ} {m j : ℕ} {M t : ℝ}
    (hm : m∈grupo A M t (j+1)) (hj : 4≤j) :
    Real.exp (t/2)< (MediaGirada.parte (umbral (2*(t/(2:ℝ)^(j+1)))) (m/grande m):ℝ) := by
  have b := (mem_filter.mp hm).2.2.2.2.2 j (by omega) hj
  have eq : 2*(t/(2:ℝ)^(j+1))=t/(2:ℝ)^j := by rw [pow_succ]; ring
  rw [eq]; exact lt_of_not_ge b
end
end Erdos425.AuditoriaTernas.PrimerCorteDeLista
end
section
namespace Erdos425.AuditoriaTernas.PresupuestoDeLista
open Finset CruceExcepciones ReferenciasObservadas MomentosMarcados
noncomputable section
def cP := 2*(4096/49:ℝ)*Real.exp 1*(3*Real.exp 1)^(1/2:ℝ)*VentanasMomentos.K
theorem caminos {A : Finset ℕ} (ha : RProductsDistinct 3 A) (E C : Aristas)
    {N y Y : ℕ} {a X : ℝ} (ny : y≤2*N) (hY : 2≤Y) (yc : Y≤y)
    (xp : 2≤X) (lx : Real.log Y≤X) (ap : 0<a) (ay : a ≤ Real.log ((y:ℝ)+1))
    (sub : C⊆E) (et : ∀ e∈E,e.1*e.2∈A) (sq : ∀ m∈A,Squarefree m)
    (banda : ∀ m∈A,N<2*m ∧ m≤N)
    (gu : ∀ e∈C,8≤GrafoBanda.gradoU E y e.2) (gv : ∀ e∈C,8≤GrafoBanda.gradoV E y e.1)
    (avg : ∀ e∈C,GrafoBanda.momento E Y y e≤4*(GrafoBanda.gradoU E y e.2*GrafoBanda.gradoV E y e.1)) :
    caminosDe E C y ≤ cP*N*X^(1/2:ℝ)*a^(-(1/2):ℝ) := by
  have u := GrafoBanda.presupuesto_del_grupo ha E C N Y y yc sub et sq (fun e he => banda _ (et e he)) gu gv avg
  have v := MediaMixta.anillo (2*N) y Y (by omega) (hY.trans yc) hY yc
  rw [min_eq_right ny] at v
  have lY : 0 ≤ Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Y))
  have kn : 0 ≤ VentanasMomentos.K := by unfold VentanasMomentos.K; positivity
  change _ ≤ _*VentanasMomentos.K*(2*N:ℕ)*_ at v
  have small : (Real.exp 1*(1+2*Real.log Y))^(1/2:ℝ) ≤ ((3*Real.exp 1)*X)^(1/2:ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (show 1+2*Real.log Y≤3*X by linarith) (Real.exp_pos 1).le]
  have logpos := ap.trans_le ay
  have neg := Real.rpow_le_rpow_of_nonpos ap ay (show (-(1/2):ℝ)≤0 by norm_num)
  apply u.trans
  apply (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ)≤4096/49)).trans
  push_cast
  calc
    _ ≤ (4096/49:ℝ)*(Real.exp 1*((3*Real.exp 1)*X)^(1/2:ℝ)*VentanasMomentos.K*(2*N)*a^(-(1/2):ℝ)) := by
      gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) (by linarith : 0≤X)]; unfold cP; ring
theorem equilibrado {N : ℕ} (hn : 0<N) (S : Finset ℕ)
    (hs : ∀ x∈S,Squarefree x ∧ x≤2*N) :
    (∑ x∈S,momento (2*N) x) ≤ (ProductoEuler.producto (2*N))^(1/4:ℝ) := by
  have pr (x : ℕ) (hx : x∈S) : x.primeFactors ⊆ Nat.primesLE (2*N) := by
    intro p hp
    obtain ⟨prime,div,nz⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd nz.bot_lt div).trans (hs x hx).2,prime⟩
  have h := CofactoresIzquierdos.suave_girado S (2*N) (by omega) (by norm_num : (0:ℝ)≤1/4)
    (le_refl (0:ℝ)) (by simp) (fun x hx => (hs x hx).1) pr
  simp only [Real.rpow_zero,mul_one,zero_mul,mul_zero,Real.exp_zero] at h
  apply le_trans _ h
  apply sum_le_sum; intro x hx
  have id : x.primeFactors.filter (·≤2*N)=x.primeFactors := filter_eq_self.mpr
    (fun p hp => (Nat.mem_primesLE.mp (pr x hx hp)).1)
  rw [identidad_momento,MediaEuler.pesoUmbral,id]
end
end Erdos425.AuditoriaTernas.PresupuestoDeLista
end
section
namespace Erdos425.AuditoriaTernas.MomentosDeAltas
open Finset CortesAdaptativos MediaGirada MomentosMarcados
noncomputable section
def cI := (2+3/2/Real.log 2)*(6*Real.log 4)*(3*Real.exp 1)^(1/4:ℝ)*Real.exp (Real.exp 1/2)
def cD := (3+3/2/Real.log 2)*(2*(Real.exp (4*Real.exp 1)*VentanasMomentos.K))
theorem izquierdo {A : Finset ℕ} {P : ℕ→ℕ} {y : ℕ} {M t L a l : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0<M) (lp : 0<L) (gr : ∀ m∈A,L/3 ≤ Real.log (P m))
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (hy : 2≤y) (ht : 1≤t) (ha : 1≤a) (logy : Real.log y ≤ a)
    (hl : 0≤l) (ly : l*Real.log y≤1) :
    ponderado (TrasladosDelGrupo.adaptativo A P y) y Prod.fst (fun u => (suave y u:ℝ)^l) ≤
      cI*(t/L)*a^(1/4:ℝ) := by
  let S := (TrasladosDelGrupo.adaptativo A P y).image Prod.fst
  have m := momento_izquierdo sq pr mp (div_pos lp (by norm_num : (0:ℝ)<3)) gr escala corte hy
    (by norm_num : (0:ℝ)≤1/4) hl ly S Subset.rfl
  have lp2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have win : 2+max 0 (3*t/2)/Real.log 2 ≤ (2+3/2/Real.log 2)*t := by
    rw [max_eq_right (by linarith)]; field_simp; nlinarith [mul_le_mul_of_nonneg_left ht lp2.le]
  have pn : 0 ≤ ProductoEuler.producto y := by
    apply prod_nonneg; intro p hp
    have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
  have eu : ProductoEuler.producto y ≤ (3*Real.exp 1)*a := by
    apply (ProductoEuler.techo y hy).trans
    calc
      _ ≤ Real.exp 1*(3*a) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  have ex : Real.exp (2*Real.exp 1*(1/4)*(l*Real.log y)) ≤ Real.exp (Real.exp 1/2) := by
    apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left ly (Real.exp_pos 1).le]
  change (∑ u∈S, _ * ReferenciasObservadas.momento y u) ≤ _
  calc
    _ = ∑ u∈S,MediaEuler.pesoUmbral (1/4) y u*(suave y u:ℝ)^l/u := by
      apply sum_congr rfl; intro u _; rw [identidad_momento]; ring
    _ ≤ _ := m
    _ ≤ ((2+3/2/Real.log 2)*t)*((2*Real.log 4/(L/3))*(((3*Real.exp 1)*a)^(1/4:ℝ)*Real.exp (Real.exp 1/2))) := by
      gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) (by linarith : 0≤a)]; unfold cI; ring
theorem derecho {A : Finset ℕ} {P : ℕ→ℕ} {y q N : ℕ} {M t a l : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0<M) (hN : 0<N) (hy : 2≤y) (ht : 1≤t) (ap : 0<a)
    (base : (2:ℝ)*y*(M*Real.exp (-t/2)) ≤ N)
    (banda : ∀ m∈A,N<2*m ∧ m≤N)
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (ay : a ≤ Real.log ((y:ℝ)+1)) (hq : 2≤q) (hl : 0≤l) (l4 : l≤1/4) (lq : l*Real.log q≤1) :
    ponderado (TrasladosDelGrupo.adaptativo A P y) y Prod.snd (fun v => (parte q v:ℝ)^l) ≤
      cD*t*a^(-(3/4):ℝ) := by
  let S := (TrasladosDelGrupo.adaptativo A P y).image Prod.snd
  have m := momento_derecho sq pr mp hN hy le_rfl base banda escala corte hq (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤1) hl l4 lq S Subset.rfl
  have lp2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have win : 2+max 0 (3*t/2+Real.log 2)/Real.log 2 ≤ (3+3/2/Real.log 2)*t := by
    rw [max_eq_right (by linarith)]; field_simp; nlinarith [mul_le_mul_of_nonneg_left ht lp2.le]
  have saving : VentanasMomentos.ahorro y (1/4) ≤ a^(-(3/4):ℝ) := by
    unfold VentanasMomentos.ahorro; norm_num
    exact Real.rpow_le_rpow_of_nonpos ap ay (by norm_num)
  have sn : 0 ≤ VentanasMomentos.ahorro y (1/4) := by unfold VentanasMomentos.ahorro; exact Real.rpow_nonneg ((by linarith : 0≤a).trans ay) _
  have kn : 0≤VentanasMomentos.K := by unfold VentanasMomentos.K; positivity
  change (∑ v∈S, _ * ReferenciasObservadas.momento y v) ≤ _
  calc
    _ = ∑ v∈S,MediaEuler.pesoUmbral (1/4) y v*(parte q v:ℝ)^l/v := by
      apply sum_congr rfl; intro v _; rw [identidad_momento]; ring
    _ ≤ _ := m
    _ ≤ ((3+3/2/Real.log 2)*t)*(2*(Real.exp (4*Real.exp 1)*VentanasMomentos.K*a^(-(3/4):ℝ))) := by
      gcongr
    _ = _ := by unfold cD; ring
end
end Erdos425.AuditoriaTernas.MomentosDeAltas
end
section
namespace Erdos425.AuditoriaTernas.AltasDeLista
open Finset CruceExcepciones AltasAgregadas EscalaDeAltas CortesAdaptativos
open MomentosMarcados ReferenciasObservadas PrimerCorteDeLista MomentosDeAltas
open scoped Classical
noncomputable section
def todos (E : Aristas) : Marca := ⟨E.image Prod.fst,E.image Prod.snd⟩
def retencion (j : ℕ) : ℝ := if j=4 then 1 else Real.exp (-((2:ℝ)^j)/8)
def inverso (t L : ℝ) (j : ℕ) := (t/L)^(1/6:ℝ)/(1+j:ℝ)^2
def absoluto := (16*PresupuestoDeLista.cP*(cD*cI))^(1/3:ℝ)
private theorem tn (E : Aristas) (y : ℕ) (v : PreimagenesEtapa.Arista→ℕ) : 0≤total E y v :=
  sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
private theorem completo (E : Aristas) (y : ℕ) :
    productoMarcado E y (todos E)=total E y Prod.snd*total E y Prod.fst := by
  simp [productoMarcado,todos,marcado,total]
theorem adaptativo {A : Finset ℕ} (inj : RProductsDistinct 3 A) {N : ℕ} {t L X Q : ℝ}
    (np : 0<N) (lp : 3≤L) (eqN : Real.exp L=N) (tt : 1≤t) (j : ℕ) (hj : 4≤j)
    (ax : 2≤X) (xa : X≤t/(2:ℝ)^j) (cL : t/(2:ℝ)^j<L/3) (qp : 0<Q)
    (sq : ∀ m∈A,Squarefree m) (band : ∀ m∈A,N<2*m ∧ m≤N)
    (pmin : ∀ m∈A,1 < m ∧ L/3≤Real.log (grande m))
    (C : Aristas)
    (sub : C⊆TrasladosDelGrupo.adaptativo (grupo A (Real.exp (2*L/3)) t j) grande (y t j))
    (good : let E := TrasladosDelGrupo.adaptativo (grupo A (Real.exp (2*L/3)) t j) grande (y t j)
      ∀ e∈C,8≤GrafoBanda.gradoU E (y t j) e.2 ∧ 8≤GrafoBanda.gradoV E (y t j) e.1 ∧
      GrafoBanda.momento E (umbral X) (y t j) e≤4*(GrafoBanda.gradoU E (y t j) e.2*GrafoBanda.gradoV E (y t j) e.1)) :
    let E := TrasladosDelGrupo.adaptativo (grupo A (Real.exp (2*L/3)) t j) grande (y t j)
    masaDe (C.filter (pasa (marcaAlta E (y t j) (Q*inverso t L j)))) (y t j) ≤
      absoluto*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(t/L)^(11/36:ℝ)*SerieDelCruce.termino j*
        (masaDe E (y t j)/Q)^(1/6:ℝ) := by
  let D := (2:ℝ)^j
  let a := t/D
  let M := Real.exp (2*L/3)
  let B := grupo A M t j
  let Y := y t j
  let q := umbral (2*a)
  let E := TrasladosDelGrupo.adaptativo B grande Y
  let l := 1/(2*a)
  have tp : 0<t := by linarith
  have Lp : 0<L := by linarith
  have ap : 2≤a := ax.trans xa
  have apos : 0<a := by linarith
  have dp : 0<D := by dsimp [D]; positivity
  have yr := redondeo ap
  have qr := redondeo (show 2≤2*a by linarith)
  have xr := redondeo ax
  have sy : Y ≤ q := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith : a≤2*a))
  have yx : umbral X≤Y := Nat.floor_mono (Real.exp_le_exp.mpr xa)
  have logy : Real.log (Y:ℝ)≤a := yr.2.1
  have logq : Real.log (q:ℝ)≤2*a := qr.2.1
  have parent (m : ℕ) (hm : m∈B) : m∈A := (mem_filter.mp hm).1
  have bs (m : ℕ) (hm : m∈B) := sq m (parent m hm)
  have big (m : ℕ) (hm : m∈B) := (pmin m (parent m hm)).2
  have pr (m : ℕ) (hm : m∈B) : (grande m).Prime ∧ Y<grande m := by
    refine ⟨grande_primo (pmin m (parent m hm)).1,?_⟩
    by_contra! h
    have hlog := Real.log_le_log (by exact_mod_cast (grande_primo (pmin m (parent m hm)).1).pos)
      (by exact_mod_cast h : (grande m:ℝ)≤Y)
    linarith [big m hm]
  have bnd (m : ℕ) (hm : m∈B) := band m (parent m hm)
  have sc (m : ℕ) (hm : m∈B) : M*Real.exp (-2*t)≤grande m ∧ (grande m:ℝ)≤M*Real.exp (-t) :=
    ⟨(mem_filter.mp hm).2.1.le,(mem_filter.mp hm).2.2.1⟩
  have ct (m : ℕ) (hm : m∈B) : (MediaGirada.parte Y (m/grande m):ℝ)≤Real.exp (t/2) :=
    (mem_filter.mp hm).2.2.2.2.1
  have at2 : a≤t/2 := by
    apply (div_le_iff₀ dp).mpr
    have dd : (2:ℝ)≤D := by
      simpa [D] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : 1≤j)
    nlinarith [mul_le_mul_of_nonneg_left dd tp.le]
  have br := base_derecha at2 lp
  rw [eqN] at br
  have et (e : PreimagenesEtapa.Arista) (he : e∈E) : e.1*e.2∈A := parent _ (factores bs pr he).1
  have yn : Y≤2*N := by
    have less := (Nat.floor_le (Real.exp_pos a).le).trans (Real.exp_le_exp.mpr (show a≤L by linarith))
    rw [eqN] at less
    have h : Y≤N := by exact_mod_cast less
    omega
  have pc := PresupuestoDeLista.caminos inj E C yn xr.1 yx ax xr.2.1 apos yr.2.2 sub et sq band
    (fun e h => (good e h).1) (fun e h => (good e h).2.1) (fun e h => (good e h).2.2)
  let S := cI*(t/L)*a^(1/4:ℝ)
  let T := cD*t*a^(-(3/4):ℝ)
  have lk : 0≤l := by dsimp [l]; positivity
  have l4 : l≤1/4 := by dsimp [l]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
  have lq : l*Real.log q≤1 := by dsimp [l]; rw [one_div_mul_eq_div]; exact (div_le_one (by positivity)).mpr logq
  have ly : l*Real.log Y≤1 := by
    apply (mul_le_mul_of_nonneg_left (logy.trans (by linarith : a≤2*a)) lk).trans
    dsimp [l]; rw [one_div_mul_eq_div,div_self (by positivity)]
  have si (v : ℝ) (vp : 0≤v) (vy : v*Real.log Y≤1) := izquierdo bs pr (Real.exp_pos _) Lp big sc ct yr.1 tt
    (by linarith : 1≤a) logy vp vy
  have td (v : ℝ) (vp : 0≤v) (v4 : v≤1/4) (vq : v*Real.log q≤1) := derecho bs pr (Real.exp_pos _) np yr.1 tt
    apos br bnd sc ct yr.2.2 qr.1 vp v4 vq
  have s0 : total E Y Prod.fst≤S := by simpa [ponderado,total,S,T,E] using si 0 le_rfl (by simp)
  have t0 : total E Y Prod.snd≤T := by simpa [ponderado,total,S,T,E] using td 0 le_rfl (by norm_num) (by simp)
  have sn := (tn E Y Prod.fst).trans s0
  have tn' := (tn E Y Prod.snd).trans t0
  have z0 := mul_le_mul t0 s0 (tn E Y Prod.fst) tn'
  let mark := if j=4 then todos E else cola E Y q (Real.exp (t/4))
  have cover : ∀ e∈C,pasa mark e := by
    by_cases eq : j=4
    · intro e he; simpa [mark,eq] using (show pasa (todos E) e from Or.inl (mem_image_of_mem _ (sub he)))
    · have prev (m : ℕ) (hm : m∈B) : Real.exp (t/4)^2 < (MediaGirada.parte q (m/grande m):ℝ) := by
        rw [←Real.exp_nat_mul]; norm_num; rw [show 2*(t/4)=t/2 by ring]
        cases j with
        | zero => omega
        | succ k => exact anterior hm (by omega)
      intro e he; simpa [mark,eq] using cubre_cola (Real.exp_pos _).le bs pr sy prev e (sub he)
  have z1 : productoMarcado E Y mark≤(T*S)*retencion j := by
    by_cases eq : j=4
    · simpa [mark,retencion,eq,completo] using z0
    · have maxb : maximo E Y (fun u => (suave Y u:ℝ)^l) (fun v => (MediaGirada.parte q v:ℝ)^l) ≤ T*S :=
        max_le (mul_le_mul t0 (si l lk ly) (sum_nonneg (fun x _ => by dsimp [momento]; positivity)) tn')
          (mul_le_mul (td l lk l4 lq) s0 (tn E Y Prod.fst) tn')
      have h := (cola_girada E Y q (Real.exp_pos (t/4)) lk).trans
        (div_le_div_of_nonneg_right maxb (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
      have gg : (Real.exp (t/4))^l=Real.exp (D/8) := giro tp dp
      rw [gg] at h
      simp only [mark,retencion,if_neg eq]
      apply h.trans_eq
      rw [div_eq_mul_inv (T*S) (Real.exp (D/8)),←Real.exp_neg]
      congr 2; dsimp only [D]; ring
  have cIp : 0<cI := by unfold cI; positivity
  have cDp : 0<cD := by unfold cD VentanasMomentos.K; positivity
  have cPp : 0<PresupuestoDeLista.cP := by unfold PresupuestoDeLista.cP VentanasMomentos.K; positivity
  have nz : 0<(N:ℝ) := by exact_mod_cast np
  have wp : 0 < inverso t L j := by unfold inverso; positivity
  have rp : 0<retencion j := by unfold retencion; split_ifs <;> positivity
  have hs := cotas_de_grupo E C Y N mark (mul_pos qp wp) (by positivity) (mul_nonneg tn' sn) rp.le
    sub (fun e he => band _ (et e (sub he))) (fun e h => by linarith [(good e h).1])
    (fun e h => by linarith [(good e h).2.1]) pc z0 z1
  have same : seleccion C mark (marcaAlta E Y (Q*inverso t L j))=C.filter (pasa (marcaAlta E Y (Q*inverso t L j))) := by
    ext e; simp only [seleccion,mem_filter]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,cover e h.1,h.2⟩⟩
  rw [same] at hs
  apply hs.trans_eq
  have zprod : T*S=cD*cI*(t/L)*t*a^(-(1/2):ℝ) := by
    have eq : a^(-(3/4):ℝ)*a^(1/4:ℝ)=a^(-(1/2):ℝ) := by rw [←Real.rpow_add apos]; norm_num
    unfold T S; rw [←eq]; ring
  have alg := identidad nz tp Lp (by linarith : 0<X) dp (by positivity : 0<(1+j:ℝ)) cPp (mul_pos cDp cIp)
  have ww : 0 ≤ masaDe E Y/Q := div_nonneg (sum_nonneg (fun e _ => by unfold PreimagenesEtapa.masa peso; positivity)) qp.le
  have rt : (D*(1+j:ℝ))^(1/3:ℝ)*(retencion j)^(1/6:ℝ)=SerieDelCruce.termino j := by
    by_cases eq : j=4
    · simp [eq,D,retencion,SerieDelCruce.termino,SerieDelCruce.base]
    · simp only [retencion,SerieDelCruce.termino,if_neg eq,if_pos (show 5≤j by omega),SerieDelCruce.base,SerieDelCruce.x]
      exact congrArg (fun z : ℝ => (D*(1+j:ℝ))^(1/3:ℝ)*z) (by simpa only [neg_div] using sexto D)
  rw [←div_div,Real.div_rpow ww wp.le,zprod]
  unfold factor
  change _ = absoluto*_*_*_*_*_
  rw [←rt]
  dsimp only [a,D,inverso,absoluto] at *
  linear_combination (norm := ring) (retencion j)^(1/6:ℝ)*(masaDe E Y/Q)^(1/6:ℝ)*alg
end
end Erdos425.AuditoriaTernas.AltasDeLista
end
section
namespace Erdos425.AuditoriaTernas.AltasEquilibradas
open Finset CruceExcepciones AltasAgregadas ReferenciasObservadas EscalaDeAltas
noncomputable section
def cB := (16*PresupuestoDeLista.cP*(5*Real.exp 1)^(1/2:ℝ))^(1/3:ℝ)
theorem desde_banda {A : Finset ℕ} (inj : RProductsDistinct 3 A) {N : ℕ} {X Q : ℝ}
    (np : 0<N) (L3 : 3≤Real.log N) (xp : 2≤X) (xl : X≤Real.log N) (qp : 0<Q)
    (sq : ∀ m∈A,Squarefree m) (band : ∀ m∈A,N<2*m ∧ m≤N) (C : Aristas)
    (sub : C⊆TrasladosDelGrupo.equilibrado A N)
    (good : let E := TrasladosDelGrupo.equilibrado A N
      ∀ e∈C,8≤GrafoBanda.gradoU E (2*N) e.2 ∧ 8≤GrafoBanda.gradoV E (2*N) e.1 ∧
      GrafoBanda.momento E (umbral X) (2*N) e≤4*(GrafoBanda.gradoU E (2*N) e.2*GrafoBanda.gradoV E (2*N) e.1)) :
    let E := TrasladosDelGrupo.equilibrado A N
    masaDe (C.filter (pasa (marcaAlta E (2*N) Q))) (2*N) ≤
      cB*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(masaDe E (2*N)/Q)^(1/6:ℝ) := by
  let L := Real.log (N:ℝ)
  let E := TrasladosDelGrupo.equilibrado A N
  let y := 2*N
  let S := (5*Real.exp 1*L)^(1/4:ℝ)
  have nz : 0<(N:ℝ) := by exact_mod_cast np
  have lp : 0<L := by dsimp [L]; linarith
  have et (e : PreimagenesEtapa.Arista) (he : e∈E) : e.1*e.2∈A := ((TrasladosDelGrupo.mem_equilibrado sq).mp he).1
  have xy (e : PreimagenesEtapa.Arista) (he : e∈E) :
      (Squarefree e.1 ∧ e.1≤y) ∧ (Squarefree e.2 ∧ e.2≤y) := by
    have a := sq _ (et e he)
    have b := (band _ (et e he)).2
    have u := Nat.le_of_dvd a.ne_zero.bot_lt (dvd_mul_right e.1 e.2)
    have v := Nat.le_of_dvd a.ne_zero.bot_lt (dvd_mul_left e.2 e.1)
    exact ⟨⟨a.of_mul_left,by dsimp [y]; omega⟩,⟨a.of_mul_right,by dsimp [y]; omega⟩⟩
  have ye : Real.log (y:ℝ) ≤ 2*L := by
    dsimp [y,L]; push_cast; rw [Real.log_mul (by norm_num) nz.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have eu : (ProductoEuler.producto y)^(1/4:ℝ) ≤ S := by
    apply Real.rpow_le_rpow _ _ (by norm_num)
    · apply prod_nonneg; intro p hp
      have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
    · apply (ProductoEuler.techo y (by dsimp [y]; omega)).trans
      have ll : 1≤L := by dsimp [L]; linarith
      nlinarith [mul_le_mul_of_nonneg_left (show 1+2*Real.log y≤5*L by linarith) (Real.exp_pos 1).le]
  have tt (v : PreimagenesEtapa.Arista→ℕ) (hv : ∀ e∈E,Squarefree (v e) ∧ v e≤y) :
      total E y v≤S := by
    apply (PresupuestoDeLista.equilibrado np (E.image v) _).trans eu
    intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx; exact hv e he
  have tt0 := tt Prod.snd (fun e he => (xy e he).2)
  have ss0 := tt Prod.fst (fun e he => (xy e he).1)
  have sn : 0≤S := by dsimp [S]; positivity
  have z := mul_le_mul tt0 ss0 (by apply sum_nonneg; intro u _; exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg u)) sn
  have xr := redondeo xp
  have yx : umbral X≤y := by
    have h := (Nat.floor_le (Real.exp_pos X).le).trans (Real.exp_le_exp.mpr xl)
    rw [Real.exp_log nz] at h
    have k : umbral X≤N := by exact_mod_cast h
    dsimp [y]; omega
  have ly : L≤Real.log ((y:ℝ)+1) := by apply Real.log_le_log nz; dsimp [y]; push_cast; linarith
  have pc := PresupuestoDeLista.caminos inj E C (le_refl y) xr.1 yx xp xr.2.1 lp ly sub et sq band
    (fun e h => (good e h).1) (fun e h => (good e h).2.1) (fun e h => (good e h).2.2)
  let mark : Marca := ⟨E.image Prod.fst,E.image Prod.snd⟩
  have zm : productoMarcado E y mark ≤ S*S*1 := by simpa [productoMarcado,marcado,mark,total] using z
  have cpos : 0<PresupuestoDeLista.cP := by unfold PresupuestoDeLista.cP VentanasMomentos.K; positivity
  have hs := cotas_de_grupo E C y N mark qp (by positivity) (mul_nonneg sn sn) (by norm_num : (0:ℝ)≤1)
    sub (fun e he => band _ (et e (sub he))) (fun e h => by linarith [(good e h).1])
    (fun e h => by linarith [(good e h).2.1]) pc z zm
  have eq : seleccion C mark (marcaAlta E y Q)=C.filter (pasa (marcaAlta E y Q)) := by
    ext e; simp only [seleccion,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Or.inl (mem_image_of_mem _ (sub h.1)),h.2⟩⟩
  rw [eq,Real.one_rpow,mul_one] at hs
  apply hs.trans_eq
  congr 1
  unfold factor cB S
  have xx : 0<X := by linarith
  apply Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; positivity) (by apply Set.mem_Ioi.mpr; positivity)
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_rpow (by positivity)]
  ring
end
end Erdos425.AuditoriaTernas.AltasEquilibradas
end
section
namespace Erdos425.AuditoriaTernas.AltasDesdeLaLista
open Finset PrimerCorteDeLista CruceExcepciones AltasAgregadas AltasDeLista EscalaDeAltas
open scoped Classical
noncomputable section
def banda (A : Finset ℕ) (N : ℕ) := A.filter (fun m => Squarefree m ∧ N<2*m ∧ m≤N)
def equilibradas (A : Finset ℕ) (L : ℝ) := A.filter (fun m => Real.log (grande m) ≤ L/3)
def grandes (A : Finset ℕ) (L : ℝ) := A.filter (fun m => 1 < m ∧ L/3 < Real.log (grande m))
def buenas (E : Aristas) (y : ℕ) (X : ℝ) := E.filter (fun e =>
  8≤GrafoBanda.gradoU E y e.2 ∧ 8≤GrafoBanda.gradoV E y e.1 ∧
  GrafoBanda.momento E (umbral X) y e≤4*(GrafoBanda.gradoU E y e.2*GrafoBanda.gradoV E y e.1))
def altasBuenas (E : Aristas) (y : ℕ) (X Q : ℝ) :=
  masaDe ((buenas E y X).filter (pasa (marcaAlta E y Q))) y
def constante := AltasEquilibradas.cB + (847/5)*absoluto
private theorem hereda {A B : Finset ℕ} (h : RProductsDistinct 3 A) (sub : B⊆A) :
    RProductsDistinct 3 B := fun s t ss ts cs ct eq => h (ss.trans sub) (ts.trans sub) cs ct eq
private theorem masaNN (E : Aristas) (y : ℕ) : 0 ≤ masaDe E y :=
  sum_nonneg (fun e _ => by unfold PreimagenesEtapa.masa peso; positivity)
theorem amplitud {L : ℝ} (lp : 0<L) (h : 2048≤Real.log L) :
    7680*(Real.log L)^2 ≤ Real.sqrt L := by
  let B := Real.log L
  have pos : 0≤B/2 := by dsimp [B]; linarith
  have exp := Real.pow_div_factorial_le_exp (B/2) pos 4
  have bnd : 2048^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2048) h 2
  have ss := mul_le_mul_of_nonneg_right bnd (sq_nonneg B)
  have eq : Real.sqrt L=Real.exp (B/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos lp]; congr 1; dsimp [B]; ring
  rw [eq]; norm_num [Nat.factorial] at exp; change 7680*B^2 ≤ _
  nlinarith only [exp,ss,sq_nonneg B]
theorem malla_completa {L : ℝ} (lp : 0<L) (larga : 2048≤Real.log L) :
    ∃ K J : ℕ, (2:ℝ)^K*Real.sqrt L≤L/3 ∧ L/3<(2:ℝ)^(K+1)*Real.sqrt L ∧
      128*Real.log L≤(2:ℝ)^J ∧ (2:ℝ)^J<256*Real.log L := by
  have rp := Real.sqrt_pos.mpr lp
  have l9 : 9≤L := by linarith [Real.log_le_sub_one_of_pos lp]
  have r3 : 3≤Real.sqrt L := by nlinarith [Real.sq_sqrt lp.le,rp]
  have rL : Real.sqrt L≤L/3 := by nlinarith [Real.sq_sqrt lp.le,mul_nonneg rp.le (sub_nonneg.mpr r3)]
  obtain ⟨K,lo,hi⟩ := exists_nat_pow_near ((one_le_div rp).mpr rL) (by norm_num : (1:ℝ)<2)
  obtain ⟨j,jlo,jhi⟩ := exists_nat_pow_near (show 1≤128*Real.log L by linarith) (by norm_num : (1:ℝ)<2)
  have k1 := (le_div_iff₀ rp).mp lo
  have k2 := (div_lt_iff₀ rp).mp hi
  by_cases eq : (2:ℝ)^j=128*Real.log L
  · exact ⟨K,j,k1,k2,eq.ge,by rw [eq]; linarith⟩
  · refine ⟨K,j+1,k1,k2,jhi.le,?_⟩
    rw [pow_succ]; linarith [lt_of_le_of_ne jlo eq]
theorem escala_de_etiqueta {L g : ℝ} (lp : 0<L) (ini : Real.sqrt L≤g) (fin : g≤L/3)
    (K : ℕ) (tope : L/3<(2:ℝ)^(K+1)*Real.sqrt L) :
    ∃ k≤K,(2:ℝ)^k*Real.sqrt L≤g ∧ g<2*((2:ℝ)^k*Real.sqrt L) := by
  have rp := Real.sqrt_pos.mpr lp
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near ((one_le_div rp).mpr ini) (by norm_num : (1:ℝ)<2)
  have bot := (le_div_iff₀ rp).mp lo
  refine ⟨k,?_,bot,?_⟩
  · by_contra! h
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (by omega : K+1≤k)) rp.le
    linarith
  · have hh := (div_lt_iff₀ rp).mp hi
    rw [pow_succ] at hh; linarith
theorem presupuesto_total (A : Finset ℕ) (inj : RProductsDistinct 3 A) (N K J : ℕ)
    (np : 0<N) (lp : 3≤Real.log N) (larga : 2048≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J≤256*Real.log (Real.log N)) {X Q : ℝ}
    (xp : 2≤X) (xB : X≤30*Real.log (Real.log N)) (qp : 0<Q) :
    let L := Real.log (N:ℝ)
    let B := banda A N
    let E₀ := TrasladosDelGrupo.equilibrado (equilibradas B L) N
    let I := range (K+1) ×ˢ Icc 4 J
    let t := fun i : ℕ => (2:ℝ)^(K-i)*Real.sqrt L
    let Y := fun g : ℕ×ℕ => y (t g.1) g.2
    let E := fun g : ℕ×ℕ => TrasladosDelGrupo.adaptativo
      (grupo (grandes B L) (Real.exp (2*L/3)) (t g.1) g.2) grande (Y g)
    let W := masaDe E₀ (2*N) + ∑ g∈I,masaDe (E g) (Y g)
    altasBuenas E₀ (2*N) X Q + (∑ g∈I,altasBuenas (E g) (Y g) X (Q*inverso (t g.1) L g.2)) ≤
      constante*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(W/Q)^(1/6:ℝ) := by
  dsimp only
  let L := Real.log (N:ℝ)
  let B := banda A N
  let G := grandes B L
  let F := equilibradas B L
  let E₀ := TrasladosDelGrupo.equilibrado F N
  let I := range (K+1) ×ˢ Icc 4 J
  let t := fun i : ℕ => (2:ℝ)^(K-i)*Real.sqrt L
  let Y := fun g : ℕ×ℕ => y (t g.1) g.2
  let E := fun g : ℕ×ℕ => TrasladosDelGrupo.adaptativo
    (grupo G (Real.exp (2*L/3)) (t g.1) g.2) grande (Y g)
  let W := masaDe E₀ (2*N) + ∑ g∈I,masaDe (E g) (Y g)
  let τ := fun g : ℕ×ℕ => t g.1/L
  have Lp : 0<L := by dsimp [L]; linarith
  have Xp : 0<X := by linarith
  have eqN : Real.exp L=N := Real.exp_log (by exact_mod_cast np)
  have bn : 0≤Real.log L := by linarith
  have sqL := Real.sqrt_nonneg L
  have root : (1:ℝ)≤Real.sqrt L := by nlinarith [Real.sq_sqrt Lp.le,show 3≤L from lp]
  have lg : Real.sqrt L ≤ L/3 := by
    apply le_trans _ kt
    exact le_mul_of_one_le_left sqL (one_le_pow₀ (by norm_num))
  have x0 : X≤L := by
    have h := amplitud Lp larga
    nlinarith only [xB,h,lg,mul_self_nonneg (Real.log L-1),larga,Lp.le]
  have sb : B⊆A := filter_subset _ _
  have gb : G⊆B := filter_subset _ _
  have fb : F⊆B := filter_subset _ _
  have square (m : ℕ) (hm : m∈B) : Squarefree m := (mem_filter.mp hm).2.1
  have bd (m : ℕ) (hm : m∈B) : N<2*m ∧ m≤N := (mem_filter.mp hm).2.2
  have z0 : 0≤∑ g∈I,masaDe (E g) (Y g) := sum_nonneg (fun g _ => masaNN ..)
  have w0 : masaDe E₀ (2*N)≤W := le_add_of_nonneg_right z0
  have wg (g) (hg : g∈I) : masaDe (E g) (Y g)≤W := by
    exact (single_le_sum (f:=fun g => masaDe (E g) (Y g)) (fun g _ => masaNN ..) hg).trans
      (le_add_of_nonneg_left (masaNN ..))
  have b0 := AltasEquilibradas.desde_banda (hereda inj (fb.trans sb)) np lp xp x0 qp
    (fun m hm => square m (fb hm)) (fun m hm => bd m (fb hm)) (buenas E₀ (2*N) X)
    (filter_subset _ _) (fun e he => (mem_filter.mp he).2)
  let Z := (N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(W/Q)^(1/6:ℝ)
  have wn := (masaNN E₀ _).trans w0
  have zn : 0≤Z := by dsimp [Z]; positivity
  have cbn : 0≤AltasEquilibradas.cB := by unfold AltasEquilibradas.cB PresupuestoDeLista.cP VentanasMomentos.K; positivity
  have can : 0≤absoluto := by unfold absoluto PresupuestoDeLista.cP MomentosDeAltas.cD MomentosDeAltas.cI VentanasMomentos.K; positivity
  have balanced : altasBuenas E₀ (2*N) X Q≤AltasEquilibradas.cB*Z := by
    apply b0.trans
    unfold Z; rw [←mul_assoc,←mul_assoc]; gcongr <;> first | exact div_nonneg (masaNN ..) qp.le | exact w0
  have ti (i : ℕ) : Real.sqrt L ≤ t i := le_mul_of_one_le_left sqL (one_le_pow₀ (by norm_num))
  have top (g : ℕ×ℕ) (hg : g∈I) : t g.1*(2:ℝ)^g.1 ≤ L/3 := by
    have hi := mem_range.mp (mem_product.mp hg).1
    calc
      _ = (2:ℝ)^K*Real.sqrt L := by
        dsimp [t]; rw [mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega : g.1≤K)]
      _ ≤ _ := kt
  have tof (g : ℕ×ℕ) (hg : g∈I) : t g.1 ≤ L/3 :=
    (le_mul_of_one_le_right (sqL.trans (ti _)) (one_le_pow₀ (by norm_num))).trans (top g hg)
  have term (g : ℕ×ℕ) (hg : g∈I) :
      altasBuenas (E g) (Y g) X (Q*inverso (t g.1) L g.2)≤
        (absoluto*Z)*((τ g)^(11/36:ℝ)*SerieDelCruce.termino g.2) := by
    obtain ⟨j4,jj⟩ := mem_Icc.mp (mem_product.mp hg).2
    have du : (2:ℝ)^g.2≤256*Real.log L := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) jj).trans jt
    have down : X≤t g.1/(2:ℝ)^g.2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul xB du (by positivity) (by positivity)).trans
        (by nlinarith only [amplitud Lp larga,ti g.1])
    have up : t g.1/(2:ℝ)^g.2<L/3 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have d : (1:ℝ)<(2:ℝ)^g.2 := one_lt_pow₀ (by norm_num) (by omega)
      nlinarith [tof g hg,mul_pos Lp (sub_pos.mpr d)]
    have h := AltasDeLista.adaptativo (hereda inj (gb.trans sb)) np lp eqN (root.trans (ti _))
      g.2 j4 xp down up qp (fun m hm => square m (gb hm)) (fun m hm => bd m (gb hm))
      (fun m hm => ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2.le⟩)
      (buenas (E g) (Y g) X) (filter_subset _ _) (fun e he => (mem_filter.mp he).2)
    apply h.trans
    have nn : 0≤SerieDelCruce.termino g.2 := by unfold SerieDelCruce.termino SerieDelCruce.base; split_ifs <;> positivity
    have tp := sqL.trans (ti g.1)
    calc
      _ ≤ absoluto*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(τ g)^(11/36:ℝ)*SerieDelCruce.termino g.2*(W/Q)^(1/6:ℝ) := by
        dsimp [τ]; gcongr <;> first | exact div_nonneg (masaNN ..) qp.le | exact wg g hg
      _ = _ := by unfold Z; ring
  have grid : I⊆range (K+1) ×ˢ range (J+1) := by
    intro g hg; have h := mem_product.mp hg
    exact mem_product.mpr ⟨h.1,mem_range.mpr (by have := (mem_Icc.mp h.2).2; omega)⟩
  have series := SerieDelCruce.uniforme I τ (K+1) (J+1) grid (fun g hg => ⟨div_nonneg (sqL.trans (ti _)) Lp.le,
    SerieDelCruce.tau_del_tope _ Lp ((top g hg).trans (by linarith))⟩)
  have s := sum_le_sum term
  rw [←mul_sum] at s
  have fin := mul_le_mul_of_nonneg_left (show (∑ g∈I,(τ g)^(11/36:ℝ)*SerieDelCruce.termino g.2)≤847/5 by linarith)
    (mul_nonneg can zn)
  apply (add_le_add balanced (s.trans fin)).trans_eq
  change _ = constante*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(W/Q)^(1/6:ℝ)
  unfold constante Z; ring
end
end Erdos425.AuditoriaTernas.AltasDesdeLaLista
end
section
namespace Erdos425.AuditoriaTernas.RectangulosIniciales
open Finset
theorem interpolar {α : Type*} [DecidableEq α] (U : Finset α) (f d : α → ℝ) (F : ℝ → ℝ)
    (conc : ∀ x t : ℝ, 0≤x → 0≤t → t≤1 → (1-t)*F x+t*F (x+1)≤F (x+t))
    (hf : ∀ i∈U, 0≤f i ∧ f i≤1)
    (a b : ℝ) (ha : 0≤a)
    (cotas : ∀ S ⊆ U, b+(∑ i∈S, d i)≤F (a+S.card)) :
    b+(∑ i∈U, f i*d i) ≤ F (a+∑ i∈U, f i) := by
  induction U using Finset.induction_on generalizing a b with
  | empty => simpa using cotas ∅ (empty_subset _)
  | @insert i T hi ih =>
    have sub : T ⊆ insert i T := subset_insert _ _
    have wt := hf i (mem_insert_self _ _)
    have hf' := fun j (hj : j∈T) => hf j (sub hj)
    have izq := ih hf' a b ha (fun S hs => cotas S (hs.trans sub))
    have der := ih hf' (a+1) (b+d i) (by linarith) (by
      intro S hs
      have xi : i ∉ S := fun h => hi (hs h)
      have z := cotas (insert i S) (insert_subset_insert i hs)
      rw [sum_insert xi,card_insert_of_notMem xi,Nat.cast_add,Nat.cast_one] at z
      simpa only [add_assoc,add_comm (1:ℝ) (S.card:ℝ)] using z)
    let x := a+∑ j∈T, f j
    have hx : 0≤x := add_nonneg ha (sum_nonneg (fun j h => (hf' j h).1))
    have bound := conc x (f i) hx wt.1 wt.2
    have ds : a+1+(∑ j∈T, f j) = x+1 := by dsimp [x]; ring
    rw [ds] at der
    change b+(∑ j∈T, f j*d j)≤F x at izq
    rw [sum_insert hi,sum_insert hi,show a+(f i+∑ j∈T,f j)=x+f i by dsimp [x]; ring]
    apply le_trans _ bound
    linarith only [add_le_add (mul_le_mul_of_nonneg_left izq (sub_nonneg.mpr wt.2))
      (mul_le_mul_of_nonneg_left der wt.1)]
noncomputable def techo (C x y : ℝ) := C*(x+y+(x*y)^(2/3:ℝ))
private theorem simetria (C x y : ℝ) : techo C x y = techo C y x := by
  simp only [techo, add_comm x y, mul_comm x y]
private theorem concavidad {C y : ℝ} (hC : 0≤C) (hy : 0≤y) (x t : ℝ)
    (hx : 0≤x) (ht : 0≤t) (ht' : t≤1) :
    (1-t)*techo C x y+t*techo C (x+1) y≤techo C (x+t) y := by
  have h := (Real.concaveOn_rpow (p:=2/3) (by norm_num) (by norm_num)).2
    (show x*y ∈ Set.Ici 0 from mul_nonneg hx hy)
    (show (x+1)*y ∈ Set.Ici 0 from mul_nonneg (by linarith) hy)
    (sub_nonneg.mpr ht') ht (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-t)*(x*y)+t*((x+1)*y)=(x+t)*y by ring] at h
  unfold techo
  nlinarith only [mul_le_mul_of_nonneg_left h hC]
theorem rectangulo_ponderado {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (e : α → β → ℝ) (f : α → ℝ) (g : β → ℝ)
    {C : ℝ} (hC : 0≤C) (hf : ∀ i∈U, 0≤f i ∧ f i≤1) (hg : ∀ j∈V, 0≤g j ∧ g j≤1)
    (rect : ∀ S ⊆ U, ∀ T ⊆ V, (∑ i∈S, ∑ j∈T, e i j) ≤ techo C S.card T.card) :
    (∑ i∈U, f i*(∑ j∈V, g j*e i j)) ≤ techo C (∑ i∈U,f i) (∑ j∈V,g j) := by
  let G := ∑ j∈V,g j
  have hG : 0≤G := sum_nonneg (fun j h => (hg j h).1)
  apply (by
    simpa only [zero_add] using interpolar U f (fun i => ∑ j∈V,g j*e i j)
      (fun x => techo C x G) (concavidad hC hG) hf 0 0 le_rfl : _)
  intro S hs
  have uno := interpolar V g (fun j => ∑ i∈S, e i j) (fun x => techo C x S.card)
    (concavidad hC (Nat.cast_nonneg _)) hg 0 0 le_rfl (by
      intro T hT
      rw [zero_add,zero_add,simetria,sum_comm]
      exact rect S hs T hT)
  simp only [zero_add,mul_sum] at uno
  rw [sum_comm,simetria] at uno
  exact uno
end Erdos425.AuditoriaTernas.RectangulosIniciales
end
section
namespace Erdos425.AuditoriaTernas.BordeInicial
open Finset RectangulosIniciales
theorem escala_adaptativa {L B a b r t J ell : ℝ}
    (hB : 0<B) (largo : 240*B ≤ L) (inicio : 80*B ≤ t)
    (izq : a ≤ 2*L/3-t/2) (banda : a+b ≤ L) (primo : r ≤ a)
    (clase : 2*L/3-r ≤ 2*t) (prof : 0<J) (corte : J ≤ 256*B)
    (peso : ell=t/J) (borde : 2*L/3-40*B < a ∨ 2*L/3-40*B < b) :
    2*L/3-40*B < b ∧ L/12 ≤ t ∧ L/(3072*B) ≤ ell := by
  have der : 2*L/3-40*B < b := borde.resolve_left (by linarith)
  have ht : L/12 ≤ t := by linarith
  refine ⟨der, ht, ?_⟩
  rw [peso]
  apply (div_le_div_iff₀ (by positivity) prof).mpr
  have hL : 0≤L := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left corte hL, mul_le_mul_of_nonneg_right ht hB.le]
theorem escala_grande {L : ℝ} (lp : 0<L) (h : 256≤Real.log L) :
    240*Real.log L≤L ∧ 80*Real.log L≤Real.sqrt L ∧ (1+Real.log L)^7 ≤ L := by
  let B := Real.log L
  let z := Real.exp (B/16)
  have hb : 256 ≤ B := h
  have z0 : 0 ≤ z := (Real.exp_pos _).le
  have hz : B/16+1 ≤ z := Real.add_one_le_exp _
  have hlow : 0 ≤ B/16+1 := by linarith
  have h2 : (B/16+1)^2 ≤ z^2 := pow_le_pow_left₀ hlow hz 2
  have sq : 1+B ≤ z^2 := by nlinarith only [h2,mul_nonneg (by linarith : 0≤B) (by linarith : 0≤B-256)]
  have hx : z^16 = L := by
    dsimp [z,B]; rw [←Real.exp_nat_mul]
    convert Real.exp_log lp using 2; ring
  have big : (1+B)^8 ≤ L := by
    rw [←hx,show z^16=(z^2)^8 by ring]
    exact pow_le_pow_left₀ (by linarith) sq _
  have base : 1≤1+B := by linarith
  have lo2 := pow_le_pow_right₀ base (by decide : 2≤8)
  have lo4 := pow_le_pow_right₀ base (by decide : 4≤8)
  have ge : 80*B ≤ (1+B)^2 := by nlinarith [mul_nonneg (by linarith : 0≤B) (by linarith : 0≤B-256)]
  refine ⟨?_,?_,(pow_le_pow_right₀ base (by decide : 7≤8)).trans big⟩
  · nlinarith only [lo2,big,mul_nonneg (by linarith : 0≤B) (by linarith : 0≤B-256)]
  · apply (Real.le_sqrt (by linarith : 0≤80*B) lp.le).2
    calc
      _ ≤ ((1+B)^2)^2 := pow_le_pow_left₀ (by linarith) ge _
      _ = (1+B)^4 := by ring
      _ ≤ _ := lo4.trans big
theorem absorber_cajas {L B : ℝ} (hL : 0<L) (hB : 0<B) (escala : (1+B)^7≤L) :
    (1+B)*(Real.sqrt (B/L))^(4/3:ℝ) ≤ Real.sqrt (B/L) := by
  let z := Real.sqrt (B/L)
  have z0 : 0<z := Real.sqrt_pos.mpr (div_pos hB hL)
  have z2 : z^2=B/L := Real.sq_sqrt (div_nonneg hB.le hL.le)
  have h6 : (1+B)^6 * (B/L) ≤ 1 := by
    rw [←mul_div_assoc]
    apply (div_le_one hL).mpr
    calc
      _ ≤ (1+B)^6*(1+B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1+B)^7 := by ring
      _ ≤ L := escala
  have hprod : ((1+B)*z^(1/3:ℝ))^6 ≤ 1 := by
    have pot : (z^(1/3:ℝ))^6 = z^2 := by
      calc
        _ = (z^(1/3:ℝ))^(6:ℝ) := (Real.rpow_natCast _ 6).symm
        _ = z^((1/3:ℝ)*6) := (Real.rpow_mul z0.le _ _).symm
        _ = _ := by norm_num
    rwa [mul_pow,pot,z2]
  have hroot : (1+B)*z^(1/3:ℝ) ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge hprod) (one_lt_pow₀ h (by decide : 6≠0))
  change (1+B)*z^(4/3:ℝ)≤z
  rw [show (4/3:ℝ)=1/3+1 by norm_num, Real.rpow_add z0, Real.rpow_one,←mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hroot z0.le
theorem cota_de_caja {C K U V x y z M P : ℝ} (hC : 0≤C) (hK : 0≤K)
    (hU : 0≤U) (hV : 0≤V) (hz : 0≤z) (hx : 0≤x) (hy : 0≤y)
    (izq : x≤K*U*z) (der : y≤K*V*z) (area : (U*V)^(2/3:ℝ) ≤ P*M) :
    techo C x y ≤ C*K*(U+V)*z + (C*(K*K)^(2/3:ℝ)*P)*M*z^(4/3:ℝ) := by
  have producto : x*y ≤ (K*K)*(U*V)*(z*z) := by
    calc
      _ ≤ (K*U*z)*(K*V*z) := mul_le_mul izq der hy (by positivity)
      _ = _ := by ring
  have pot : (z*z)^(2/3:ℝ) = z^(4/3:ℝ) := by
    calc
      _ = (z^(2:ℝ))^(2/3:ℝ) := by rw [Real.rpow_two, pow_two]
      _ = z^((2:ℝ)*(2/3)) := (Real.rpow_mul hz _ _).symm
      _ = _ := by norm_num
  have mixto := Real.rpow_le_rpow (mul_nonneg hx hy) producto (by norm_num : (0:ℝ)≤2/3)
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg hK hK) (mul_nonneg hU hV)) (mul_nonneg hz hz),
      Real.mul_rpow (mul_nonneg hK hK) (mul_nonneg hU hV),pot] at mixto
  have tope := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left area (Real.rpow_nonneg (mul_nonneg hK hK) (2/3:ℝ)))
    (Real.rpow_nonneg hz (4/3:ℝ))
  unfold techo
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add izq der) (mixto.trans tope)) hC]
private theorem peso_intervalo (y n : ℕ) : 0≤(peso y n : ℝ) ∧ (peso y n : ℝ)≤1 := by
  constructor
  · exact_mod_cast (show (0:ℚ)≤peso y n by unfold peso; positivity)
  · exact_mod_cast (show peso y n≤1 by unfold peso; apply pow_le_one₀ <;> norm_num)
theorem peso_antitono {a b : ℕ} (hab : a≤b) (n : ℕ) : (peso b n:ℝ) ≤ peso a n := by
  have sub : n.primeFactors.filter (·≤a) ⊆ n.primeFactors.filter (·≤b) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hab⟩
  have ord : peso b n ≤ peso a n := by
    unfold peso
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card sub)
  exact_mod_cast ord
theorem caja_aritmetica (S T : Finset ℕ) (e : ℕ → ℕ → ℝ) (corte : ℕ → ℕ → ℕ) (a : ℕ)
    {C K U V z M P : ℝ} (hC : 0≤C) (hK : 0≤K)
    (hU : 0≤U) (hV : 0≤V) (hz : 0≤z) (nn : ∀ i∈S, ∀ j∈T, 0≤e i j)
    (comun : ∀ i∈S, ∀ j∈T, e i j≠0 → a≤corte i j)
    (rect : ∀ I ⊆ S, ∀ J ⊆ T, (∑ i∈I, ∑ j∈J,e i j) ≤ techo C I.card J.card)
    (izq : ∑ i∈S,(peso a i:ℝ)≤K*U*z) (der : ∑ j∈T,(peso a j:ℝ)≤K*V*z)
    (area : (U*V)^(2/3:ℝ) ≤ P*M) :
    ∑ i∈S, ∑ j∈T,(peso (corte i j) i:ℝ)*((peso (corte i j) j:ℝ)*e i j)
      ≤ C*K*(U+V)*z + (C*(K*K)^(2/3:ℝ)*P)*M*z^(4/3:ℝ) := by
  have mayor := rectangulo_ponderado S T e (fun i => (peso a i:ℝ)) (fun j => (peso a j:ℝ))
    hC (fun i _ => peso_intervalo a i) (fun j _ => peso_intervalo a j) rect
  apply le_trans _ (mayor.trans (cota_de_caja hC hK hU hV hz
    (sum_nonneg (fun i _ => (peso_intervalo a i).1))
    (sum_nonneg (fun j _ => (peso_intervalo a j).1)) izq der area))
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases nulo : e i j=0
  · simp [nulo]
  have h := comun i hi j hj nulo
  exact mul_le_mul (peso_antitono h i)
    (mul_le_mul_of_nonneg_right (peso_antitono h j) (nn i hi j hj))
    (mul_nonneg (peso_intervalo _ _).1 (nn i hi j hj)) (peso_intervalo _ _).1
theorem presupuesto_borde {ι : Type*} (cajas : Finset ι) (peso topes : ι → ℝ)
    {L B A D G H M : ℝ} (hL : 0<L) (hB : 0<B) (escala : (1+B)^7≤L)
    (hA : 0≤A) (hD : 0≤D) (hH : 0≤H) (hM : 0≤M)
    (por_caja : ∀ i∈cajas, peso i ≤ A*topes i*Real.sqrt (B/L)+D*M*(Real.sqrt (B/L))^(4/3:ℝ))
    (lineal : ∑ i∈cajas, topes i ≤ G*M) (numero : (cajas.card:ℝ) ≤ H*(1+B)) :
    ∑ i∈cajas, peso i ≤ (A*G+D*H)*M*Real.sqrt (B/L) := by
  let z := Real.sqrt (B/L)
  have hz : 0≤z := Real.sqrt_nonneg _
  have hp : 0≤z^(4/3:ℝ) := Real.rpow_nonneg hz _
  have suma := Finset.sum_le_sum por_caja
  change ∑ i∈cajas,peso i ≤ ∑ i∈cajas,(A*topes i*z + D*M*z^(4/3:ℝ)) at suma
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul] at suma
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lineal hA) hz
  have h2 := mul_le_mul_of_nonneg_right numero (mul_nonneg (mul_nonneg hD hM) hp)
  have h3 := mul_le_mul_of_nonneg_left (absorber_cajas hL hB escala)
    (mul_nonneg (mul_nonneg hD hM) hH)
  change D*M*H*((1+B)*z^(4/3:ℝ)) ≤ D*M*H*z at h3
  change ∑ i∈cajas,peso i ≤ (A*G+D*H)*M*z
  linarith only [suma,h1,h2,h3]
end Erdos425.AuditoriaTernas.BordeInicial
end
section
namespace Erdos425.AuditoriaTernas.RectanguloBanda
open Finset GrafoBanda Particion
abbrev Par := ℕ × ℕ
def extremos (E : Finset Par) (e : Par) : Finset Par :=
  ((U E e.2).erase e.1) ×ˢ ((V E e.1).erase e.2)
theorem cuatro_por_extremos {A : Finset ℕ} (adm : RProductsDistinct 3 A)
    (sq : ∀ a∈A, Squarefree a) {E C : Finset Par} (sub : C⊆E)
    {N : ℕ} (et : ∀ e∈E, e.1*e.2∈A) (banda : ∀ e∈E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (x w : ℕ) (hx : x≠0) (hw : w≠0) :
    (C.filter (fun e => (x,w)∈extremos E e)).card ≤ 4 := by
  let F := C.filter (fun e => (x,w)∈extremos E e)
  let camino (e : Par) : Paso := ⟨x,e.2,e.1,w⟩
  let filaDe (e : Par) := fila (camino e)
  have iny : Set.InjOn filaDe (F: Set Par) := by
    intro e _ d _ h
    have h1 : x*e.2 = x*d.2 := congrArg Prod.fst h
    have h2 : e.1*w = d.1*w := congrArg (fun r : Rep => r.2.1) h
    exact Prod.ext (mul_right_cancel₀ hw h2) (mul_left_cancel₀ hx h1)
  change F.card ≤ 4
  rw [←card_image_of_injOn iny]
  apply orientadas adm sq (mul_ne_zero hx hw)
  intro r hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hr
  obtain ⟨hc,ext⟩ := mem_filter.mp he
  have hp : camino e ∈ caminos E C := by
    apply mem_biUnion.mpr
    refine ⟨e,hc,?_⟩
    exact mem_image.mpr ⟨(x,w),ext,rfl⟩
  obtain ⟨ha,hc',hb,neac,neba,nebc⟩ := (propiedades sub et sq banda hp).1
  have id : ((filaDe e).1:ℚ)*(filaDe e).2.1 = (x*w:ℕ)*(filaDe e).2.2 := by
    exact_mod_cast identidad (camino e)
  change Valida A (x*w:ℕ) (if (filaDe e).1 < (filaDe e).2.1 then filaDe e else inversa (filaDe e))
  split_ifs with orden
  · exact ⟨ha,hc',hb,orden,neba,nebc,id⟩
  · exact ⟨hc',ha,hb,lt_of_le_of_ne (le_of_not_gt orden) neac.symm,nebc,neba,(mul_comm _ _).trans id⟩
private theorem cardU (E : Finset Par) (v : ℕ) :
    (U E v).card=(E.filter (fun e=>e.2=v)).card := by
  apply card_image_of_injOn
  intro e he q hq h
  exact Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp hq).2.symm)
private theorem cardV (E : Finset Par) (u : ℕ) :
    (V E u).card=(E.filter (fun e=>e.1=u)).card := by
  apply card_image_of_injOn
  intro e he q hq h
  exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hq).2.symm) h
private theorem hojas {α : Type*} [DecidableEq α] {E : Finset Par} (S : Finset α) (lado : Par → α)
    (cabe : ∀ e∈E, lado e∈S) :
    (E.filter (fun e => (E.filter (fun q => lado q=lado e)).card<2)).card ≤ S.card := by
  let F := E.filter (fun e => (E.filter (fun q => lado q=lado e)).card<2)
  have h : Set.InjOn lado (F:Set Par) := by
    intro a ha b hb eq
    have uno := (mem_filter.mp ha).2
    have a' : a∈E.filter (fun q => lado q=lado a) := mem_filter.mpr ⟨(mem_filter.mp ha).1,rfl⟩
    have b' : b∈E.filter (fun q => lado q=lado a) := mem_filter.mpr ⟨(mem_filter.mp hb).1,eq.symm⟩
    exact (card_le_one.mp (by omega)) a a' b b'
  change F.card ≤ S.card
  rw [←card_image_of_injOn h]
  apply card_le_card
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact cabe e (mem_filter.mp he).1
theorem rectangulo_cubico {A S T : Finset ℕ} (adm : RProductsDistinct 3 A)
    (sq : ∀ a∈A, Squarefree a) {E : Finset Par} {N : ℕ}
    (et : ∀ e∈E, e.1*e.2∈A) (banda : ∀ e∈E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (cabe : E⊆S×ˢT) (hs : ∀ x∈S,x≠0) (ht : ∀ w∈T,w≠0) :
    ∃ k : ℕ, E.card ≤ S.card+T.card+k ∧ (k:ℝ)^3 ≤ 16*((S.card:ℝ)*T.card)^2 := by
  let C := E.filter (fun e => 2≤(U E e.2).card ∧ 2≤(V E e.1).card)
  have sub : C⊆E := filter_subset _ _
  have izquierdo := fun e (he : e∈E) => (mem_product.mp (cabe he)).1
  have derecho := fun e (he : e∈E) => (mem_product.mp (cabe he)).2
  have xl := hojas S Prod.fst izquierdo
  have yr := hojas T Prod.snd derecho
  refine ⟨C.card,?_,?_⟩
  · let X := E.filter (fun e => (E.filter (fun q => q.1=e.1)).card<2)
    let Y := E.filter (fun e => (E.filter (fun q => q.2=e.2)).card<2)
    have union : E ⊆ (X∪Y)∪C := by
      intro e he
      by_cases h : e∈C
      · exact mem_union_right _ h
      apply mem_union_left
      change ¬e∈E.filter _ at h
      simp only [mem_filter,he,true_and,not_and_or,not_le,cardU,cardV] at h
      exact h.elim (fun z => mem_union_right _ (mem_filter.mpr ⟨he,z⟩))
        (fun z => mem_union_left _ (mem_filter.mpr ⟨he,z⟩))
    have h1 := card_le_card union
    have h2 := card_union_le (X∪Y) C
    have h3 := card_union_le X Y
    change X.card ≤ S.card at xl
    change Y.card ≤ T.card at yr
    omega
  · let Q := S×ˢT
    have dentro (e : Par) : extremos E e ⊆ Q := by
      intro q h
      obtain ⟨a,b⟩ := mem_product.mp h
      exact mem_product.mpr ⟨izquierdo (q.1,e.2) (mem_U.mp (mem_of_mem_erase a)),
        derecho (e.1,q.2) (mem_V.mp (mem_of_mem_erase b))⟩
    have caminos_le : ∑ e∈C,(extremos E e).card ≤ 4*(S.card*T.card) := calc
      _ = ∑ e∈C, ∑ q∈Q, if q∈extremos E e then (1:ℕ) else 0 := by
        apply sum_congr rfl; intro e _
        have igual : Q.filter (fun q => q∈extremos E e)=extremos E e := by
          ext q; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨dentro e h,h⟩⟩
        rw [←sum_filter,igual]; simp
      _ = ∑ q∈Q,(C.filter (fun e => q∈extremos E e)).card := by
        rw [sum_comm]; simp
      _ ≤ ∑ _q∈Q,4 := by
        apply sum_le_sum; intro q hq
        exact cuatro_por_extremos adm sq sub et banda _ _ (hs _ (mem_product.mp hq).1)
          (ht _ (mem_product.mp hq).2)
      _ = _ := by simp [Q,mul_comm]
    have local_le (e : Par) (he : e∈C) :
        (U E e.2).card*(V E e.1).card ≤ 4*(extremos E e).card := by
      obtain ⟨he',a,b⟩ := mem_filter.mp he
      rw [extremos,card_product,card_erase_of_mem (mem_U.mpr he'),card_erase_of_mem (mem_V.mpr he')]
      generalize (U E e.2).card=i at *
      generalize (V E e.1).card=j at *
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
      simp [Nat.add_comm]; nlinarith
    let du := fun v => ((U E v).card:ℝ)
    let dv := fun u => ((V E u).card:ℝ)
    have pasos : ∑ e∈C,du e.2*dv e.1 ≤ 2*(8*((S.card:ℝ)*T.card)) := by
      have h : (∑ e∈C,(U E e.2).card*(V E e.1).card) ≤ 2*(8*(S.card*T.card)) := calc
        _ ≤ ∑ e∈C,4*(extremos E e).card := sum_le_sum local_le
        _ = 4*∑ e∈C,(extremos E e).card := (mul_sum ..).symm
        _ ≤ 4*(4*(S.card*T.card)) := Nat.mul_le_mul_left 4 caminos_le
        _ = _ := by ring
      dsimp [du,dv]
      exact_mod_cast h
    have duPos : ∀ v∈C.image Prod.snd, 0<du v := by
      intro v h; obtain ⟨e,he,rfl⟩ := mem_image.mp h
      dsimp [du]
      exact_mod_cast (by have := (mem_filter.mp he).2.1; omega : 0<(U E e.2).card)
    have dvPos : ∀ u∈C.image Prod.fst, 0<dv u := by
      intro u h; obtain ⟨e,he,rfl⟩ := mem_image.mp h
      dsimp [dv]
      exact_mod_cast (by have := (mem_filter.mp he).2.2; omega : 0<(V E e.1).card)
    have hok := Caminos.holder_aristas E C sub (fun _ => 1) (fun _ => 1) dv
      (fun _ => 1) (fun _ => 1) du (N:=1) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num) duPos dvPos
      (fun v _ => by simp [du,cardU]) (fun u _ => by simp [dv,cardV]) (fun _ _ => by norm_num) pasos
    simp at hok
    have dT : C.image Prod.snd ⊆ T := by
      intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact derecho _ (sub he)
    have dS : C.image Prod.fst ⊆ S := by
      intro u hu; obtain ⟨e,he,rfl⟩ := mem_image.mp hu; exact izquierdo _ (sub he)
    have hT : ((C.image Prod.snd).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card dT
    have hS : ((C.image Prod.fst).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card dS
    have pr := mul_le_mul hT hS (by positivity) (by positivity)
    nlinarith only [hok,mul_le_mul_of_nonneg_left pr (show (0:ℝ)≤16*(S.card*T.card) by positivity)]
theorem cota_rectangulo {A S T : Finset ℕ} (adm : RProductsDistinct 3 A)
    (sq : ∀ a∈A, Squarefree a) {E : Finset Par} {N : ℕ}
    (et : ∀ e∈E, e.1*e.2∈A) (banda : ∀ e∈E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (cabe : E⊆S×ˢT) (hs : ∀ x∈S,x≠0) (ht : ∀ w∈T,w≠0) :
    (E.card:ℝ) ≤ S.card+T.card+(16:ℝ)^(1/3:ℝ)*((S.card:ℝ)*T.card)^(2/3:ℝ) := by
  obtain ⟨k,entero,cubico⟩ := rectangulo_cubico adm sq et banda cabe hs ht
  have potencia (q : ℝ) (hq : 0≤q) (p : ℝ) :
      (q^p)^3=q^(p*3) := by
    calc
      _ = (q^p)^(3:ℝ) := (Real.rpow_natCast _ 3).symm
      _ = _ := (Real.rpow_mul hq _ _).symm
  let z := (16:ℝ)^(1/3:ℝ)*((S.card:ℝ)*T.card)^(2/3:ℝ)
  have cubo : z^3=16*((S.card:ℝ)*T.card)^2 := by
    dsimp [z]; rw [mul_pow,potencia 16 (by norm_num),potencia _ (by positivity)]; norm_num
  have menor : (k:ℝ)≤z := by
    by_contra! malo
    have hz : 0≤z := by dsimp [z]; positivity
    have estr := pow_lt_pow_left₀ malo hz (by decide : 3≠0)
    linarith only [estr,cubo,cubico]
  have h : (E.card:ℝ)≤S.card+T.card+(k:ℝ) := by exact_mod_cast entero
  exact h.trans (add_le_add le_rfl menor)
theorem todos_los_rectangulos {A S T : Finset ℕ} (adm : RProductsDistinct 3 A)
    (sq : ∀ a∈A, Squarefree a) {E : Finset Par} {N : ℕ}
    (et : ∀ e∈E, e.1*e.2∈A) (banda : ∀ e∈E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (hs : ∀ x∈S,x≠0) (ht : ∀ w∈T,w≠0) (I : Finset ℕ) (hi : I⊆S) (J : Finset ℕ) (hj : J⊆T) :
    (∑ i∈I, ∑ j∈J, if (i,j)∈E then (1:ℝ) else 0) ≤
      RectangulosIniciales.techo 3 I.card J.card := by
  let D := (I×ˢJ).filter (·∈E)
  have r := cota_rectangulo adm sq (E:=D) (N:=N) (fun e he => et e (mem_filter.mp he).2)
    (fun e he => banda e (mem_filter.mp he).2) (filter_subset _ _)
    (fun i h => hs i (hi h)) (fun j h => ht j (hj h))
  have count : (∑ i∈I, ∑ j∈J, if (i,j)∈E then (1:ℝ) else 0) = D.card := by
    calc
      _ = ∑ q∈I×ˢJ, if q∈E then (1:ℝ) else 0 := by rw [sum_product]
      _ = _ := by rw [←sum_filter]; simp [D]
  have tres : (16:ℝ)^(1/3:ℝ)≤3 := by
    calc
      _ ≤ (27:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((3:ℝ)^3)^(1/3:ℝ) := by norm_num
      _ = _ := by rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3)]; norm_num
  rw [count]
  unfold RectangulosIniciales.techo
  linarith only [r,mul_le_mul_of_nonneg_right tres
    (show 0≤((I.card:ℝ)*J.card)^(2/3:ℝ) by positivity),
    Nat.cast_nonneg (α:=ℝ) I.card,Nat.cast_nonneg (α:=ℝ) J.card]
theorem caja_del_borde {A S T : Finset ℕ} (adm : RProductsDistinct 3 A)
    (sq : ∀ a∈A, Squarefree a) {E : Finset Par} {N : ℕ}
    (et : ∀ e∈E, e.1*e.2∈A) (banda : ∀ e∈E, N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (hs : ∀ x∈S,x≠0) (ht : ∀ w∈T,w≠0) (corte : ℕ → ℕ → ℕ) (a : ℕ)
    (comun : ∀ i∈S, ∀ j∈T, (i,j)∈E → a≤corte i j) {K U V z M P : ℝ}
    (hK : 0≤K) (hU : 0≤U) (hV : 0≤V) (hz : 0≤z)
    (izq : ∑ i∈S,(peso a i:ℝ)≤K*U*z) (der : ∑ j∈T,(peso a j:ℝ)≤K*V*z)
    (area : (U*V)^(2/3:ℝ) ≤ P*M) :
    (∑ i∈S, ∑ j∈T, if (i,j)∈E then (peso (corte i j) i:ℝ)*(peso (corte i j) j:ℝ) else 0)
      ≤ 3*K*(U+V)*z + (3*(K*K)^(2/3:ℝ)*P)*M*z^(4/3:ℝ) := by
  have h := BordeInicial.caja_aritmetica S T (fun i j => if (i,j)∈E then (1:ℝ) else 0)
    corte a (by norm_num : (0:ℝ)≤3) hK hU hV hz (fun _ _ _ _ => by split <;> norm_num)
    (fun i hi j hj hn => comun i hi j hj (by by_contra h; simp [h] at hn))
    (todos_los_rectangulos adm sq et banda hs ht) izq der area
  simpa only [mul_ite,mul_one,mul_zero] using h
end Erdos425.AuditoriaTernas.RectanguloBanda
end
section
namespace Erdos425.AuditoriaTernas.DescartesDeLista
open Finset EscalaDeAltas PrimerCorteDeLista MediaGirada
open scoped Classical
noncomputable section
def coste := Real.exp (4*Real.exp 1) * ((Real.exp 1)^2*(2+1/Real.log 2)*
        (Real.exp 1*Real.log 4+9/Real.exp 1))
theorem parte_mono {q r : ℕ} (h : q≤r) (b : ℕ) : parte q b≤parte r b := by
  apply Nat.le_of_dvd _ (prod_dvd_prod_of_subset _ _ _ (Nat.primesLE_mono h))
  apply prod_pos; intro p hp
  exact pow_pos (Nat.mem_primesLE.mp hp).2.pos _
theorem escala_comun {M P p t : ℝ} (mp : 0<M) (pp : 0<P) (box : P≤p)
    (lim : p≤2*P) (large : 1≤t) (lo : t≤Real.log (M/p)) (hi : Real.log (M/p)<2*t) :
    t≤Real.log (M/P) ∧ Real.log (M/P)≤4*t := by
  have ppos := pp.trans_le box
  have id : Real.log (M/P)=Real.log (M/p)+Real.log (p/P) := by
    rw [←Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have low : 0≤Real.log (p/P) := Real.log_nonneg ((one_le_div pp).mpr box)
  have up := Real.log_le_log (div_pos ppos pp) ((div_le_iff₀ pp).mpr lim)
  rw [id]
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
def raros (V : ℕ) (G : ℝ) (J : ℕ) := (Icc 1 V).filter (fun b =>
  Real.exp (G/8)≤(parte (y G J) b:ℝ))
theorem cubierto {m V J : ℕ} {G t : ℝ} (ran : m/grande m∈Icc 1 V)
    (fail : ¬cumple m t J) (lo : t≤G) (hi : G≤4*t) :
    m/grande m∈raros V G J := by
  have small : y t J≤y G J := Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right lo (by positivity)))
  apply mem_filter.mpr ⟨ran,?_⟩
  have f := lt_of_not_ge fail
  exact (Real.exp_le_exp.mpr (by linarith : G/8≤t/2)).trans (f.le.trans (by exact_mod_cast parte_mono small _))
theorem cuantos (V J : ℕ) (hv : 2≤V) {G : ℝ} (cap : 4≤G/(2:ℝ)^J) :
    ((raros V G J).card:ℝ)≤coste*V/Real.exp ((2:ℝ)^J/8) := by
  let a := G/(2:ℝ)^J
  have ap : 0<a := by dsimp [a]; linarith
  have rd := redondeo (by linarith : 2≤a)
  have h := MediaGirada.cola V 2 (y G J) hv (by norm_num) rd.1
    (z:=1) (l:=1/a) (R:=Real.exp (G/8)) (by norm_num) (by norm_num) (by positivity)
    ((div_le_div_iff₀ ap (by norm_num : (0:ℝ)<4)).mpr (by dsimp [a]; linarith))
    (by change (1/a)*Real.log (umbral a)≤1; have q := div_le_div_of_nonneg_right rd.2.1 ap.le; simpa [div_eq_mul_inv,mul_comm,ap.ne'] using q)
    (Real.exp_pos _)
  have gp : G≠0 := by intro hh; simp [a,hh] at ap
  have eq : Real.exp (G/8)^(1/a:ℝ)=Real.exp ((2:ℝ)^J/8) := by
    rw [←Real.exp_mul]; congr 1; dsimp [a]; field_simp
  simpa only [raros,y,a,coste,MediaEuler.pesoUmbral,one_pow,sum_const,nsmul_eq_mul,mul_one,
    sub_self,Real.rpow_zero,eq] using h
theorem ahorro (V J : ℕ) (hv : 2≤V) {G L : ℝ} (lp : 0<L) (cap : 4≤G/(2:ℝ)^J)
    (last : 128*Real.log L≤(2:ℝ)^J) : ((raros V G J).card:ℝ)≤coste*V/L^16 := by
  apply (cuantos _ _ hv cap).trans
  apply div_le_div_of_nonneg_left (by unfold coste; positivity) (by positivity)
  calc
    L^16 = Real.exp (16*Real.log L) := by rw [mul_comm,Real.exp_mul]; simp [Real.exp_log lp]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
theorem cuenta_primos (S : Finset ℕ) {U L : ℝ} (up : 0<U) (lp : 0<L)
    (box : ∀ p∈S,p.Prime ∧ (p:ℝ)≤U ∧ U≤2*p ∧ L/3≤Real.log p) :
    (S.card:ℝ) ≤ (6*Real.log 4)*U/L := by
  have h := CofactoresIzquierdos.primos_en_caja S up (by linarith : 0<L/3) box
  have ones := sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=fun p : ℕ => U*(1/(p:ℝ))) (fun p hp => by
    obtain ⟨pr,lim,_,_⟩ := box p hp
    rw [mul_one_div]; exact (one_le_div (by exact_mod_cast pr.pos)).mpr lim)
  rw [←mul_sum] at ones
  simp only [sum_const,nsmul_eq_mul,mul_one] at ones
  apply ones.trans ((mul_le_mul_of_nonneg_left h up.le).trans_eq _)
  ring
end
end Erdos425.AuditoriaTernas.DescartesDeLista
end
section
namespace Erdos425.AuditoriaTernas.CoberturaBanda
open Finset
abbrev Par := ℕ × ℕ
def nivel := Nat.log 2
def caja (e : Par) : Par := (nivel e.1,nivel e.2)
def ocupadas (E : Finset Par) := E.image caja
def tope (i : ℕ) : ℕ := 2^(i+1)
def derecho (N : ℕ) (q : Par) := min (tope q.2) (N/2^q.1)
theorem particion (E : Finset Par) (w : Par→ℝ) :
    ∑ e∈E,w e = ∑ q∈ocupadas E, ∑ e∈E.filter (fun e => caja e=q),w e :=
  (sum_fiberwise_of_maps_to (g:=caja) (fun _ he => mem_image_of_mem _ he) w).symm
theorem geometria {u v N : ℕ} (banda : N<2*(u*v) ∧ u*v≤N) :
    nivel u+nivel v≤nivel N ∧ nivel N≤nivel u+nivel v+2 ∧
    u≤tope (nivel u) ∧ v≤derecho N (caja (u,v)) ∧
    tope (nivel u)*derecho N (caja (u,v))≤2*N := by
  have uv : 0<u*v := by omega
  have un := left_ne_zero_of_mul (Nat.ne_of_gt uv)
  have vn := right_ne_zero_of_mul (Nat.ne_of_gt uv)
  have a := Nat.pow_log_le_self 2 un
  have b := Nat.pow_log_le_self 2 vn
  have c := Nat.lt_pow_succ_log_self (by decide : 1<2) u
  have d := Nat.lt_pow_succ_log_self (by decide : 1<2) v
  have lo := (Nat.mul_le_mul a b).trans banda.2
  rw [←pow_add] at lo
  have hi := Nat.mul_lt_mul_of_pos_right c (Nat.pos_of_ne_zero vn)
  have hi' := Nat.mul_le_mul_left (2^(Nat.log 2 u).succ) d.le
  have NN : N<2^(Nat.log 2 u+Nat.log 2 v+3) := by
    calc
      _ < 2*(u*v) := banda.1
      _ ≤ 2*(2^(Nat.log 2 u).succ*2^(Nat.log 2 v).succ) := Nat.mul_le_mul_left 2 (hi.trans_le hi').le
      _ = _ := by simp only [pow_succ,pow_add]; ring
  have nh : N≠0 := by omega
  have h := Nat.log_lt_of_lt_pow nh NN
  refine ⟨Nat.le_log_of_pow_le (by decide) lo,by unfold nivel; omega,c.le,le_min d.le ?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact (Nat.mul_le_mul_left v a).trans (by simpa [Nat.mul_comm] using banda.2)
  · change 2^(Nat.log 2 u+1)*min _ (N/2^(Nat.log 2 u))≤2*N
    rw [pow_succ]
    have cap := (Nat.mul_le_mul_right (2^(Nat.log 2 u)) (min_le_right (tope (nivel v)) (N/2^(Nat.log 2 u)))).trans (Nat.div_mul_le_self N _)
    change 2^(Nat.log 2 u)*2*min (tope (nivel v)) (N/2^(Nat.log 2 u))≤2*N
    nlinarith only [cap]
private theorem fibra (C : Finset Par) (l r : Par→ℕ) (k : ℕ)
    (iny : ∀ a∈C, ∀ b∈C, l a=l b → r a=r b → a=b)
    (diag : ∀ a∈C, l a+r a≤k ∧ k≤l a+r a+2) (i : ℕ) :
    (C.filter (fun a=>l a=i)).card≤3 := by
  let F := C.filter (fun a=>l a=i)
  have inyecta : Set.InjOn r (F:Set Par) := by
    intro a ha b hb eq
    exact iny a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  have sub : F.image r ⊆ Icc (k-(i+2)) (k-i) := by
    intro j hj; obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have h := diag a (mem_filter.mp ha).1
    have e := (mem_filter.mp ha).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have le := (card_image_of_injOn inyecta).symm.le.trans (card_le_card sub)
  rw [Nat.card_Icc] at le
  change F.card≤3; omega
private theorem caps (C : Finset Par) (l : Par→ℕ) (H : ℕ) (hp : 0<H)
    (lim : ∀ a∈C,l a≤nivel H) (tres : ∀ i,(C.filter (fun a=>l a=i)).card≤3) :
    ∑ a∈C,tope (l a) ≤ 12*H := by
  have mapa := fun a ha => mem_range.mpr (Nat.lt_succ_of_le (lim a ha))
  rw [←sum_fiberwise_of_maps_to (g:=l) mapa]
  have localCap (i : ℕ) : (∑ a∈C.filter (fun a=>l a=i),tope (l a)) ≤ 3*tope i := by
    calc
      _ = ∑ _a∈C.filter (fun a=>l a=i),tope i := sum_congr rfl (fun a ha => congrArg tope (mem_filter.mp ha).2)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (tope i) (tres i)
  have geo (n : ℕ) : (∑ i∈range n,tope i)+2=2*2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ,show tope n=2^n*2 by rfl]; omega
  have h := sum_le_sum (s:=range (nivel H+1)) (fun i _ => localCap i)
  rw [←mul_sum] at h
  have g := geo (nivel H+1)
  rw [pow_succ] at g
  have bound : 2^(nivel H)≤H := Nat.pow_log_le_self 2 hp.ne'
  change (∑ i∈range (nivel H+1),∑ a∈C.filter (fun a=>l a=i),tope (l a))≤12*H
  omega
theorem cobertura (E : Finset Par) (N H : ℕ)
    (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (interior : ∀ e∈E,e.1≤H ∧ e.2≤H) :
    (ocupadas E).card≤3*(nivel H+1) ∧
    (∑ q∈ocupadas E,tope q.1)≤12*H ∧ (∑ q∈ocupadas E,derecho N q)≤12*H := by
  by_cases vacio : E=∅
  · simp [vacio,ocupadas]
  have ⟨e,he⟩ := nonempty_iff_ne_empty.mpr vacio
  have h := banda e he
  have hp : 0<H := by
    have h1 := (interior e he).1
    by_contra! cero; have : e.1=0 := by omega
    simp [this] at h
  let C := ocupadas E
  have datos (q : Par) (hq : q∈C) : q.1+q.2≤nivel N ∧ nivel N≤q.1+q.2+2 ∧
      q.1≤nivel H ∧ q.2≤nivel H := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    have z := geometria (banda a ha)
    exact ⟨z.1,z.2.1,Nat.log_mono_right (b:=2) (interior a ha).1,Nat.log_mono_right (b:=2) (interior a ha).2⟩
  have tres := fibra C Prod.fst Prod.snd (nivel N) (fun _ _ _ _ => Prod.ext)
    (fun q hq => ⟨(datos q hq).1,(datos q hq).2.1⟩)
  have tres' := fibra C Prod.snd Prod.fst (nivel N) (fun _ _ _ _ a b => Prod.ext b a)
    (fun q hq => by simpa [Nat.add_comm] using (show q.1+q.2≤nivel N ∧ nivel N≤q.1+q.2+2 from
      ⟨(datos q hq).1,(datos q hq).2.1⟩))
  have iz := fun q hq => (datos q hq).2.2.1
  have der := fun q hq => (datos q hq).2.2.2
  refine ⟨?_,caps C Prod.fst H hp iz tres, (sum_le_sum (s:=C) (fun q _ => min_le_left (tope q.2) (N/2^q.1))).trans (caps C Prod.snd H hp der tres')⟩
  have suma := sum_fiberwise_of_maps_to (g:=Prod.fst)
    (fun q hq => mem_range.mpr (Nat.lt_succ_of_le (iz q hq))) (fun _ => (1:ℕ))
  have h3 := sum_le_sum (s:=range (nivel H+1)) (fun i _ => tres i)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at suma h3
  change (∑ i∈range (nivel H+1),(C.filter (fun a=>a.1=i)).card)=C.card at suma
  change C.card≤3*(nivel H+1)
  rw [←suma,Nat.mul_comm 3]
  simpa using h3
end Erdos425.AuditoriaTernas.CoberturaBanda
end
section
namespace Erdos425.AuditoriaTernas.ListasInteriores
open Finset
noncomputable def masa (S : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) :=
  ∑ x∈S.filter (p ∣ ·),f x
noncomputable def lista (S : Finset ℕ) (f : ℕ → ℝ) (Z K : ℝ) :=
  (S.biUnion Nat.primeFactors).filter (fun p : ℕ => Z<(p:ℝ) ∧ (∑ x∈S,f x)/K < masa S f p)
private theorem masa_le (S : Finset ℕ) (f : ℕ → ℝ) (nn : ∀ x∈S,0≤f x) (p : ℕ) :
    masa S f p ≤ ∑ x∈S,f x := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => nn x hx)
theorem lista_de_masa_cero {S : Finset ℕ} {f : ℕ→ℝ} (nn : ∀ x∈S,0≤f x)
    (cero : ∑ x∈S,f x=0) (Z K : ℝ) : lista S f Z K=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := (mem_filter.mp hp).2.2
  rw [cero,zero_div] at h
  exact (not_lt_of_ge ((masa_le S f nn p).trans cero.le)) h
theorem fuera_de_lista {S : Finset ℕ} {f : ℕ→ℝ} (nn : ∀ x∈S,0≤f x)
    (pos : ∀ x∈S,0<x) {Z K : ℝ} (hk : 0<K) {p : ℕ} (pr : p.Prime)
    (alto : Z<p) (fuera : p∉lista S f Z K) : masa S f p ≤ (∑ x∈S,f x)/K := by
  by_contra! h
  apply fuera
  apply mem_filter.mpr
  refine ⟨?_,alto,h⟩
  by_contra no
  have vacio : S.filter (p ∣ ·)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨xs,dvd⟩ := mem_filter.mp hx
    exact no (mem_biUnion.mpr ⟨x,xs,Nat.mem_primeFactors.mpr ⟨pr,dvd,(pos x xs).ne'⟩⟩)
  simp [masa,vacio] at h
  exact (not_lt_of_ge (div_nonneg (sum_nonneg nn) hk.le)) h
theorem cuenta_lista {S : Finset ℕ} {f : ℕ→ℝ} {Z K H : ℝ} (hz : 1<Z) (hk : 0<K)
    (hH : 0≤H) (nn : ∀ x∈S,0≤f x) (pos : ∀ x∈S,0<x) (tope : ∀ x∈S,Real.log x≤H) :
    ((lista S f Z K).card:ℝ)*Real.log Z ≤ K*H := by
  let P := lista S f Z K
  let d := ∑ x∈S,f x
  have dn : 0≤d := sum_nonneg nn
  by_cases cero : d=0
  · rw [lista_de_masa_cero nn cero]; simpa using mul_nonneg hk.le hH
  have dp : 0<d := lt_of_le_of_ne dn (Ne.symm cero)
  have unPrimo (p : ℕ) (hp : p∈P) : p.Prime := by
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    exact (Nat.mem_primeFactors.mp hx).1
  have por_x (x : ℕ) (hx : x∈S) :
      ((P.filter (· ∣ x)).card:ℝ)*Real.log Z ≤ H := by
    apply le_trans _ (tope x hx)
    refine AbsorcionEtapa.cuenta_primos (pos x hx) _ ?_ (by linarith : 0<Z) ?_
    · intro p hp
      obtain ⟨pP,dvd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨unPrimo p pP,dvd,(pos x hx).ne'⟩
    · intro p hp
      exact (mem_filter.mp (mem_filter.mp hp).1).2.1.le
  have identidad : ∑ p∈P,masa S f p = ∑ x∈S,((P.filter (· ∣ x)).card:ℝ)*f x := by
    simp only [masa,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [←sum_filter]; simp
  have inf : (P.card:ℝ)*(d/K) ≤ ∑ p∈P,masa S f p := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=P) (fun p hp => (mem_filter.mp hp).2.2.le)
  have sup : (∑ p∈P,masa S f p)*Real.log Z ≤ d*H := by
    rw [identidad,sum_mul]
    dsimp [d]; rw [sum_mul]
    apply sum_le_sum
    intro x hx
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right (por_x x hx) (nn x hx)
  have h := (mul_le_mul_of_nonneg_right inf (Real.log_pos hz).le).trans sup
  have fin := mul_le_mul_of_nonneg_right h hk.le
  field_simp [hk.ne'] at fin
  change (P.card:ℝ)*Real.log Z ≤ K*H
  exact fin
theorem lista_en_la_banda {S : Finset ℕ} {f : ℕ→ℝ} {B L K : ℝ}
    (hB : 0<B) (hL : 0≤L) (hk : 0<K) (corte : 2*L≤K)
    (nn : ∀ x∈S,0≤f x) (pos : ∀ x∈S,0<x) (tope : ∀ x∈S,Real.log x≤2*L/3) :
    ((lista S f (Real.exp (30*B)) K).card:ℝ) ≤ K^2/(90*B) := by
  have h := cuenta_lista (Z:=Real.exp (30*B)) (K:=K) (Real.one_lt_exp_iff.mpr (by positivity)) hk
    (by positivity) nn pos tope
  rw [Real.log_exp] at h
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [h,mul_le_mul_of_nonneg_left corte hk.le]
theorem incidencias_en_caja (V P : Finset ℕ) (vecinos : ℕ → Finset ℕ)
    (f : ℕ→ℝ) {B L K : ℝ} (hB : 0<B) (hL : 0≤L) (hk : 0<K) (corte : 2*L≤K)
    (nn : ∀ v∈V, ∀ x∈vecinos v,0≤f x) (pos : ∀ v∈V, ∀ x∈vecinos v,0<x)
    (tope : ∀ v∈V, ∀ x∈vecinos v,Real.log x≤2*L/3) :
    (∑ p∈P,((V.filter (fun v => p∈lista (vecinos v) f (Real.exp (30*B)) K)).card:ℝ)) ≤
    V.card*(K^2/(90*B)) := by
  let F := fun v => lista (vecinos v) f (Real.exp (30*B)) K
  have por_v (v : ℕ) (hv : v∈V) : ((P.filter (·∈F v)).card:ℝ) ≤ K^2/(90*B) := by
    have sub : P.filter (·∈F v) ⊆ F v := fun _ hp => (mem_filter.mp hp).2
    exact le_trans (by exact_mod_cast card_le_card sub)
      (lista_en_la_banda hB hL hk corte (nn v hv) (pos v hv) (tope v hv))
  calc
    _ = ∑ p∈P, ∑ v∈V, if p∈F v then (1:ℝ) else 0 := by
      apply sum_congr rfl; intro p _; rw [←sum_filter]; simp [F]
    _ = ∑ v∈V, ((P.filter (·∈F v)).card:ℝ) := by
      rw [sum_comm]; apply sum_congr rfl; intro v _; rw [←sum_filter]; simp
    _ ≤ ∑ _v∈V, K^2/(90*B) := sum_le_sum por_v
    _ = _ := by simp
end Erdos425.AuditoriaTernas.ListasInteriores
end
section
namespace Erdos425.AuditoriaTernas.MarcasPorPrimo
open Finset RectanguloBanda
def divisibles (S : Finset ℕ) (p : ℕ) := S.filter (p ∣ ·)
theorem grado_de_multiplo {S : Finset ℕ} {U p : ℕ} (hp : 0<p)
    (cabe : S ⊆ Icc 1 U) : ((divisibles S p).card:ℝ) ≤ U/(p:ℝ) := by
  let D := divisibles S p
  have exacto (x : ℕ) (hx : x∈D) : x/p*p=x := Nat.div_mul_cancel (mem_filter.mp hx).2
  have iny : Set.InjOn (fun x : ℕ => x/p) (D:Set ℕ) := by
    intro x hx y hy eq
    exact (exacto x hx).symm.trans ((congrArg (·*p) eq).trans (exacto y hy))
  have sub : D.image (fun x => x/p) ⊆ Icc 1 (U/p) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨a,b⟩ := mem_Icc.mp (cabe (mem_filter.mp hx).1)
    have pos : x/p≠0 := by intro z; have h := exacto x hx; simp [z] at h; omega
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero pos,Nat.div_le_div_right b⟩
  have bound := (card_image_of_injOn iny).symm.le.trans (card_le_card sub)
  have bound' : D.card≤U/p := by simpa [Nat.card_Icc] using bound
  have nat : D.card*p≤U := (Nat.mul_le_mul_right p bound').trans (Nat.div_mul_le_self U p)
  apply (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<p)).mpr
  exact_mod_cast nat
private theorem serie (Z n : ℕ) (hz : 0<Z) :
    (∑ i∈range n, 1/((Z:ℝ)+i+1)^2) ≤ 1/(Z:ℝ)-1/((Z:ℝ)+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h : (0:ℝ)<(Z:ℝ)+n := by positivity
    have paso : 1/((Z:ℝ)+n+1)^2 ≤ 1/((Z:ℝ)+n)-1/((Z:ℝ)+n+1) := by
      generalize (Z:ℝ)+n=a at *
      field_simp; nlinarith
    rw [←add_assoc (Z:ℝ) (n:ℝ) 1]; linarith only [ih,paso]
theorem cola_cuadratica (S P : Finset ℕ) (U Z : ℕ) (hz : 0<Z)
    (cabe : S⊆Icc 1 U) (altos : ∀ p∈P,Z<p) :
    ∑ p∈P, ((divisibles S p).card:ℝ)^2 ≤ (U:ℝ)^2/Z := by
  let n := P.sup id
  let indice := fun p : ℕ => p-(Z+1)
  have mas (p : ℕ) (hp : p∈P) : Z+indice p+1=p := by dsimp [indice]; have := altos p hp; omega
  have sub : P.image indice ⊆ range n := by
    intro i hi; obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have h : p≤n := le_sup (f:=id) hp
    have := mas p hp
    apply mem_range.mpr; omega
  have total : ∑ p∈P, 1/(p:ℝ)^2 ≤ 1/(Z:ℝ) := calc
    _ = ∑ i∈P.image indice, 1/((Z:ℝ)+i+1)^2 := by
      rw [sum_image]
      · apply sum_congr rfl; intro p hp; rw [show (Z:ℝ)+indice p+1=p by exact_mod_cast mas p hp]
      · intro a ha b hb eq; have := mas a ha; have := mas b hb; omega
    _ ≤ ∑ i∈range n, 1/((Z:ℝ)+i+1)^2 := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := (serie Z n hz).trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ p∈P, (U:ℝ)^2*(1/(p:ℝ)^2) := by
      apply sum_le_sum; intro p hp
      have m := grado_de_multiplo (hz.trans (altos p hp)) cabe
      calc
        _ ≤ ((U:ℝ)/(p:ℝ))^2 := pow_le_pow_left₀ (by positivity) m 2
        _ = _ := by rw [div_pow]; ring
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left total (sq_nonneg (U:ℝ))
theorem sumar_marcas {A S T : Finset ℕ} {E : Finset Par} {N : ℕ}
    (adm : RProductsDistinct 3 A) (sq : ∀ a∈A, Squarefree a)
    (et : ∀ e∈E,e.1*e.2∈A) (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (P : Finset ℕ) (lista : ℕ → Finset ℕ) (U Z : ℕ) (hz : 0<Z)
    (cabe : S⊆Icc 1 U) (ht : ∀ w∈T,w≠0) (altos : ∀ p∈P,Z<p)
    (f : Par→ℝ) (peso : ∀ e∈E,f e≤1) :
    let s := fun p => divisibles S p
    let t := fun p => T.filter (fun v => p∈lista v)
    let D := fun p => ((s p)×ˢ(t p)).filter (·∈E)
    ∃ R : ℝ, 0≤R ∧
      (∑ e∈P.biUnion D,f e) ≤ (∑ p∈P,((s p).card:ℝ))+(∑ p∈P,((t p).card:ℝ))+R ∧
      R^3 ≤ 16*((U:ℝ)^2/Z)*(∑ p∈P,((t p).card:ℝ))^2 := by
  dsimp only
  let s := fun p => divisibles S p
  let t := fun p => T.filter (fun v => p∈lista v)
  let D := fun p => ((s p)×ˢ(t p)).filter (·∈E)
  let m := fun p => (16*((s p).card:ℝ)^2*((t p).card:ℝ)^2)^(1/3:ℝ)
  have cub (p : ℕ) : (m p)^3=16*((s p).card:ℝ)^2*((t p).card:ℝ)*((t p).card:ℝ) := by
    dsimp [m]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity)]
    norm_num; ring
  have mixto := Caminos.holder_cubico P m (fun p=>16*((s p).card:ℝ)^2)
    (fun p=>((t p).card:ℝ)) (fun p=>((t p).card:ℝ))
    (by intros; positivity) (by intros; positivity) (by intros; positivity) (fun p _ => cub p)
  refine ⟨∑ p∈P,m p,sum_nonneg (fun p _ => Real.rpow_nonneg (by positivity) _),?_,?_⟩
  · have c (p : ℕ) : ((D p).card:ℝ) ≤ (s p).card+(t p).card+m p := by
      obtain ⟨k,hk,ck⟩ := rectangulo_cubico adm sq (E:=D p) (N:=N)
        (fun e he => et e (mem_filter.mp he).2) (fun e he => banda e (mem_filter.mp he).2)
        (filter_subset _ _) (fun x hx => by have := (mem_Icc.mp (cabe (mem_filter.mp hx).1)).1; omega)
        (fun w hw => ht w (mem_filter.mp hw).1)
      have km : (k:ℝ) ≤ m p := by
        by_contra! h
        have z : 0 ≤ m p := Real.rpow_nonneg (by positivity) _
        have := pow_lt_pow_left₀ h z (by decide : 3≠0)
        nlinarith only [this,ck,cub p]
      exact (show ((D p).card:ℝ)≤(s p).card+(t p).card+(k:ℝ) by exact_mod_cast hk).trans
        (add_le_add le_rfl km)
    calc
      _ ≤ ∑ _e∈P.biUnion D,(1:ℝ) := sum_le_sum (fun e he => by
        obtain ⟨p,_,hp⟩ := mem_biUnion.mp he; exact peso e (mem_filter.mp hp).2)
      _ ≤ ∑ p∈P,((D p).card:ℝ) := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_biUnion_le (s:=P) (t:=D)
      _ ≤ _ := by simpa only [sum_add_distrib] using sum_le_sum (s:=P) (fun p _ => c p)
  · rw [←mul_sum] at mixto
    have col := cola_cuadratica S P U Z hz cabe altos
    have top := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left col (by norm_num : (0:ℝ)≤16))
      (sq_nonneg (∑ p∈P,((t p).card:ℝ)))
    change ∑ p∈P,((s p).card:ℝ)^2 ≤ _ at col
    nlinarith only [mixto,top]
theorem incidencias_divisibles (S P : Finset ℕ) {B L : ℝ} (hb : 0<B)
    (pos : ∀ x∈S,0<x) (tam : ∀ x∈S,Real.log x≤2*L/3)
    (pr : ∀ p∈P,p.Prime ∧ Real.exp (30*B)<p) :
    ∑ p∈P,((divisibles S p).card:ℝ) ≤ S.card*(L/(45*B)) := by
  have hx (x : ℕ) (h : x∈S) : ((P.filter (· ∣ x)).card:ℝ) ≤ L/(45*B) := by
    have c := AbsorcionEtapa.cuenta_primos (pos x h) (P.filter (· ∣ x))
      (fun p hp => Nat.mem_primeFactors.mpr ⟨(pr p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,(pos x h).ne'⟩)
      (Real.exp_pos (30*B)) (fun p hp => (pr p (mem_filter.mp hp).1).2.le)
    rw [Real.log_exp] at c
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [tam x h]
  calc
    _ = ∑ p∈P, ∑ x∈S, if p∣x then (1:ℝ) else 0 := by
      apply sum_congr rfl; intro p _; rw [←sum_filter]; simp [divisibles]
    _ = ∑ x∈S,((P.filter (· ∣ x)).card:ℝ) := by
      rw [sum_comm]; apply sum_congr rfl; intro x _; rw [←sum_filter]; simp
    _ ≤ ∑ _x∈S,L/(45*B) := sum_le_sum hx
    _ = _ := by simp
theorem caja_de_listas {A S T : Finset ℕ} {E : Finset Par} {N U : ℕ}
    (adm : RProductsDistinct 3 A) (sq : ∀ a∈A, Squarefree a)
    (et : ∀ e∈E,e.1*e.2∈A) (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (cabe : S⊆Icc 1 U) (ht : ∀ v∈T,v≠0) (vecinos : ℕ → Finset ℕ)
    (f : ℕ→ℝ) (w : Par→ℝ) (peso : ∀ e∈E,w e≤1)
    {B L K : ℝ} (hb : 0<B) (hl : 0≤L) (hk : 0<K) (corte : 2*L≤K)
    (tam : ∀ x∈S,Real.log x≤2*L/3)
    (nn : ∀ v∈T, ∀ x∈vecinos v,0≤f x) (pos : ∀ v∈T, ∀ x∈vecinos v,0<x)
    (tamanos : ∀ v∈T, ∀ x∈vecinos v,Real.log x≤2*L/3) :
    let y := Real.exp (30*B)
    let F := fun v => ListasInteriores.lista (vecinos v) f y K
    let P := T.biUnion F
    let D := fun p => ((divisibles S p) ×ˢ (T.filter (fun v => p∈F v))).filter (·∈E)
    ∃ R : ℝ, 0≤R ∧ (∑ e∈P.biUnion D,w e) ≤
      S.card*(L/(45*B))+T.card*(K^2/(90*B))+R ∧
      R^3 ≤ 16*((U:ℝ)^2/⌊y⌋₊)*(T.card*(K^2/(90*B)))^2 := by
  dsimp only
  let y := Real.exp (30*B)
  let F := fun v => ListasInteriores.lista (vecinos v) f y K
  let P := T.biUnion F
  have pr (p : ℕ) (hp : p∈P) : p.Prime ∧ y<p := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hp
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp (mem_filter.mp hv).1
    exact ⟨(Nat.mem_primeFactors.mp hx).1,(mem_filter.mp hv).2.1⟩
  have hz : 0<⌊y⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
  obtain ⟨r,r0,masa,cubo⟩ := sumar_marcas adm sq et banda P F U ⌊y⌋₊ hz cabe ht
    (fun p hp => (Nat.floor_lt (Real.exp_pos _).le).mpr (pr p hp).2) w peso
  have a := incidencias_divisibles S P hb
    (fun x hx => (mem_Icc.mp (cabe hx)).1) tam pr
  have b := ListasInteriores.incidencias_en_caja T P vecinos f hb hl hk corte nn pos tamanos
  refine ⟨r,r0,masa.trans (add_le_add (add_le_add a b) le_rfl),cubo.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) b 2
end Erdos425.AuditoriaTernas.MarcasPorPrimo
end
section
namespace Erdos425.AuditoriaTernas.GrupoInterior
open Finset CoberturaBanda
private theorem cubo_raiz (x : ℝ) (hx : 0≤x) : (x^(1/3:ℝ))^3=x := by
  rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hx]; norm_num
theorem coste_del_grupo {A : Finset ℕ} (E : Finset Par) (N H : ℕ)
    (adm : RProductsDistinct 3 A) (sq : ∀ a∈A,Squarefree a)
    (et : ∀ e∈E,e.1*e.2∈A) (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (interior : ∀ e∈E,e.1≤H ∧ e.2≤H)
    (vecinos : ℕ→Finset ℕ) (f : ℕ→ℝ) (w : Par→ℝ) (peso : ∀ e∈E,w e≤1)
    {B L K : ℝ} (hb : 0<B) (hl : 0≤L) (hk : 0<K) (corte : 2*L≤K)
    (tam : ∀ e∈E,Real.log e.1≤2*L/3)
    (nn : ∀ v∈E.image Prod.snd, ∀ x∈vecinos v,0≤f x)
    (pos : ∀ v∈E.image Prod.snd, ∀ x∈vecinos v,0<x)
    (tamanos : ∀ v∈E.image Prod.snd, ∀ x∈vecinos v,Real.log x≤2*L/3)
    (marca : ∀ e∈E,∃ p∈ListasInteriores.lista (vecinos e.2) f (Real.exp (30*B)) K,p∣e.1) :
    let Q := K^2/(90*B)
    let R := (64*(N:ℝ)^2/(⌊Real.exp (30*B)⌋₊:ℝ)*Q^2)^(1/3:ℝ)
    ∑ e∈E,w e ≤ 12*H*(L/(45*B)+Q)+3*((nivel H:ℝ)+1)*R := by
  let Q := K^2/(90*B)
  let Z := ⌊Real.exp (30*B)⌋₊
  let R := (64*(N:ℝ)^2/(Z:ℝ)*Q^2)^(1/3:ℝ)
  have q0 : 0≤Q := by dsimp [Q]; positivity
  have z0 : 0<(Z:ℝ) := by exact_mod_cast Nat.floor_pos.mpr (Real.one_le_exp (by positivity : 0≤30*B))
  have r0 : 0≤R := by dsimp [R]; positivity
  let C := ocupadas E
  let cell := fun q => E.filter (fun e=>caja e=q)
  have por_caja (q : Par) (hq : q∈C) : ∑ e∈cell q,w e ≤
      tope q.1*(L/(45*B)) + derecho N q*Q + R := by
    let D := cell q
    let S := D.image Prod.fst
    let T := D.image Prod.snd
    have datos (e : Par) (he : e∈D) :
        e∈E ∧ e.1∈Icc 1 (tope q.1) ∧ e.2∈Icc 1 (derecho N q) := by
      obtain ⟨he',eq⟩ := mem_filter.mp he
      have g := geometria (banda e he')
      have uv := (banda e he').1
      have un : e.1≠0 := by intro ne; simp [ne] at uv
      have vn : e.2≠0 := by intro ne; simp [ne] at uv
      rw [←eq]
      exact ⟨he',mem_Icc.mpr ⟨Nat.pos_of_ne_zero un,g.2.2.1⟩,
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero vn,g.2.2.2.1⟩⟩
    have subS : S⊆Icc 1 (tope q.1) := by
      intro u hu; obtain ⟨e,he,rfl⟩ := mem_image.mp hu; exact (datos e he).2.1
    have subT : T⊆Icc 1 (derecho N q) := by
      intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact (datos e he).2.2
    have subV : T⊆E.image Prod.snd := image_subset_image (filter_subset _ _)
    let F := fun v => ListasInteriores.lista (vecinos v) f (Real.exp (30*B)) K
    let rect := fun p => ((MarcasPorPrimo.divisibles S p)×ˢ(T.filter (fun v=>p∈F v))).filter (·∈D)
    have union : (T.biUnion F).biUnion rect = D := by
      ext e
      constructor
      · intro h; obtain ⟨p,_,h'⟩ := mem_biUnion.mp h; exact (mem_filter.mp h').2
      · intro he
        have vT : e.2∈T := mem_image_of_mem _ he
        obtain ⟨p,hp,dvd⟩ := marca e (datos e he).1
        exact mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨e.2,vT,hp⟩,mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ he,dvd⟩,mem_filter.mpr ⟨vT,hp⟩⟩,he⟩⟩
    obtain ⟨r,rr,masa,cub⟩ := MarcasPorPrimo.caja_de_listas (E:=D) adm sq
      (fun e he=>et e (datos e he).1) (fun e he=>banda e (datos e he).1) subS
      (fun v hv=>(Nat.ne_of_gt (mem_Icc.mp (subT hv)).1)) vecinos f w (fun e he=>peso e (datos e he).1)
      hb hl hk corte (by intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx; exact tam e (datos e he).1)
      (fun v hv=>nn v (subV hv)) (fun v hv=>pos v (subV hv)) (fun v hv=>tamanos v (subV hv))
    change ∑ e∈(T.biUnion F).biUnion rect,w e ≤ S.card*(L/(45*B))+T.card*Q+r at masa
    rw [union] at masa
    have a : (S.card:ℝ)≤tope q.1 := by exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card subS : S.card≤_)
    have b : (T.card:ℝ)≤derecho N q := by exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card subT : T.card≤_)
    have area : (tope q.1:ℝ)*(derecho N q:ℝ) ≤ 2*(N:ℝ) := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hq
      exact_mod_cast (geometria (banda e he)).2.2.2.2
    have ab := (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans area
    have potencia := pow_le_pow_left₀ (by positivity) ab 2
    have pot := mul_le_mul_of_nonneg_right potencia (show 0≤16/(Z:ℝ)*Q^2 by positivity)
    change r^3≤16*((tope q.1:ℝ)^2/(Z:ℝ))*((T.card:ℝ)*Q)^2 at cub
    have menor : r≤R := by
      by_contra! h
      have g := pow_lt_pow_left₀ h r0 (by decide : 3≠0)
      have gr : R^3=64*(N:ℝ)^2/(Z:ℝ)*Q^2 := cubo_raiz _ (by positivity)
      rw [gr] at g
      simp only [div_eq_mul_inv] at g cub pot
      linarith only [g,cub,pot]
    exact masa.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right a (by positivity))
      (mul_le_mul_of_nonneg_right b q0)) menor)
  obtain ⟨n,a,b⟩ := cobertura E N H banda interior
  have cnt : (C.card:ℝ) ≤ 3*((nivel H:ℝ)+1) := by exact_mod_cast n
  have ca : (∑ q∈C,(tope q.1:ℝ))≤12*(H:ℝ) := by exact_mod_cast a
  have cb : (∑ q∈C,(derecho N q:ℝ))≤12*(H:ℝ) := by exact_mod_cast b
  rw [particion E w]
  have h := sum_le_sum por_caja
  simp only [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul] at h
  change ∑ q∈C, ∑ e∈cell q,w e ≤ 12*(H:ℝ)*(L/(45*B)+Q)+3*((nivel H:ℝ)+1)*R
  linarith only [h,mul_le_mul_of_nonneg_right ca (show 0≤L/(45*B) by positivity),
    mul_le_mul_of_nonneg_right cb q0,mul_le_mul_of_nonneg_right cnt r0]
end Erdos425.AuditoriaTernas.GrupoInterior
end
section
namespace Erdos425.AuditoriaTernas.PresupuestoInicial
theorem interior {B L K : ℝ} (hB : 1≤B) (hL : 1≤L) (hK : 1≤K) (kmax : K≤3*L)
    (escala : (1+B)^7≤L) :
    (1+B)^2*K^2/L^40 ≤ 9/L^6 ∧
    (1+B)^2*(1+L)*K^(4/3:ℝ)/L^10 ≤ 18/L^6 := by
  have lp : 0<L := by linarith
  have b2 : (1+B)^2≤L := (pow_le_pow_right₀ (by linarith : 1≤1+B) (by decide : 2≤7)).trans escala
  have k2 := pow_le_pow_left₀ (by linarith : 0≤K) kmax 2
  have k4 : K^(4/3:ℝ)≤(3*L)^2 := by
    calc
      _ ≤ K^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
      _ ≤ _ := by rwa [Real.rpow_two]
  constructor
  · calc
      _ ≤ L*(3*L)^2/L^40 := div_le_div_of_nonneg_right (mul_le_mul b2 k2 (by positivity) lp.le) (by positivity)
      _ = 9/L^37 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hL (by decide : 6≤37))
  · calc
      _ ≤ (L*(2*L))*(3*L)^2/L^10 := div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul b2 (by linarith : 1+L≤2*L) (by positivity) lp.le) k4
          (Real.rpow_nonneg (by linarith) _) (by positivity)) (by positivity)
      _ = _ := by field_simp; ring
theorem arranque {B L M D C : ℝ} (hB : 1≤B) (hL : 0<L) (hM : 0≤M)
    (escala : (1+B)^7≤L) (constante : 900*C≤B)
    (masa : D≤C*M*Real.sqrt (B/L)) : D≤M/(30*B)^2 := by
  let z := Real.sqrt (B/L)
  have hz : 0≤z := Real.sqrt_nonneg _
  have z2 : z^2=B/L := Real.sq_sqrt (div_nonneg (by linarith) hL.le)
  have hp : (1+B)^6*(B/L)≤1 := by
    rw [←mul_div_assoc]
    apply (div_le_one hL).mpr
    calc
      _ ≤ (1+B)^6*(1+B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1+B)^7 := by ring
      _ ≤ _ := escala
  have raiz : (1+B)^3*z≤1 := by
    have h : ((1+B)^3*z)^2≤1 := by
      rw [mul_pow,←pow_mul,z2]; exact hp
    nlinarith
  have prod : C*(30*B)^2 ≤ (1+B)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right constante (sq_nonneg B),sq_nonneg B,hB]
  apply (le_div_iff₀ (by positivity : 0<(30*B)^2)).mpr
  change D≤C*M*z at masa
  calc
    _ ≤ (C*M*z)*(30*B)^2 := mul_le_mul_of_nonneg_right masa (by positivity)
    _ = M*((C*(30*B)^2)*z) := by ring
    _ ≤ M*1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right prod hz).trans raiz) hM
    _ = _ := mul_one _
theorem desde_las_marcas {B L K M D C A H : ℝ} (hB : 1≤B) (hL : 1≤L)
    (hK : 1≤K) (kmax : K≤3*L) (hM : 0≤M) (hA : 0≤A) (hH : 0≤H)
    (escala : (1+B)^7≤L) (umbral : 900*(C+9*A+18*H)≤B)
    (masa : D≤C*M*Real.sqrt (B/L) +
        M*(A*((1+B)^2*K^2/L^40)+H*((1+B)^2*(1+L)*K^(4/3:ℝ)/L^10))) :
    D≤M/(30*B)^2 := by
  obtain ⟨lineal,mixto⟩ := interior hB hL hK kmax escala
  have lp : 0<L := by linarith
  have noNeg : 0≤1/L := by positivity
  have chico : 1/L≤1 := (div_le_one lp).mpr hL
  have ahorro : 1/L^6 ≤ Real.sqrt (B/L) := by
    calc
      _ ≤ 1/L := div_le_div_of_nonneg_left (by norm_num) lp (le_self_pow₀ hL (by decide : 6≠0))
      _ ≤ _ := (Real.le_sqrt noNeg (div_nonneg (by linarith) lp.le)).mpr (by
        have h := mul_le_mul_of_nonneg_left chico noNeg
        have h' := div_le_div_of_nonneg_right hB lp.le
        nlinarith only [h,h'])
  have a : 9/L^6 ≤ 9*Real.sqrt (B/L) := by
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left ahorro (by norm_num : (0:ℝ)≤9)
  have b : 18/L^6 ≤ 18*Real.sqrt (B/L) := by
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left ahorro (by norm_num : (0:ℝ)≤18)
  apply arranque hB lp hM escala umbral
  have resto := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (lineal.trans a) hA) (mul_le_mul_of_nonneg_left (mixto.trans b) hH)) hM
  linarith only [masa,resto]
end Erdos425.AuditoriaTernas.PresupuestoInicial
end
section
namespace Erdos425.AuditoriaTernas.FamiliaInterior
open Finset CoberturaBanda
theorem numero_grupos (G : Finset (Option Par)) {B L : ℝ}
    (hb : 1≤B) (hL : 1≤L) (logL : Real.log L=B)
    (indices : ∀ p : Par, some p∈G → (2:ℝ)^p.1*Real.sqrt L≤L ∧ (2:ℝ)^p.2<256*B) :
    (G.card:ℝ)≤1024*(1+B)^2 := by
  let a := ⌊2*B⌋₊
  let b := ⌊256*B⌋₊
  let caja := range (a+1) ×ˢ range (b+1)
  have sub : G ⊆ insert none (caja.image some) := by
    intro x hx
    cases x with
    | none => exact mem_insert_self _ _
    | some q =>
      obtain ⟨k,j⟩ := indices q hx
      have raiz : 1≤Real.sqrt L := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hL)
      have p : (2:ℝ)^q.1≤L := le_trans (by simpa using (mul_le_mul_of_nonneg_left raiz (by positivity : 0≤(2:ℝ)^q.1))) k
      have lp := Real.log_le_log (by positivity) p
      rw [Real.log_pow,logL] at lp
      have k' : (q.1:ℝ)≤2*B := by
        nlinarith only [lp,mul_le_mul_of_nonneg_left
          (show (1/2:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) q.1)]
      have jn := Nat.lt_two_pow_self (n:=q.2)
      have j' : (q.2:ℝ)≤256*B := (by exact_mod_cast jn.le : (q.2:ℝ)≤2^q.2).trans j.le
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨q,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor k')),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor j'))⟩,rfl⟩
  have ei := (card_le_card sub).trans (card_insert_le _ _)
  have n : G.card≤(a+1)*(b+1)+1 := by
    exact ei.trans (Nat.add_le_add_right (by simpa only [caja,card_product,card_range] using
      (card_image_le (s:=caja) (f:=some))) 1)
  have ar : (a:ℝ)≤2*B := Nat.floor_le (by positivity)
  have br : (b:ℝ)≤256*B := Nat.floor_le (by positivity)
  have p := mul_le_mul (add_le_add ar (le_refl (1:ℝ))) (add_le_add br (le_refl (1:ℝ)))
    (show (0:ℝ)≤(b:ℝ)+1 by positivity) (by positivity)
  have nr : (G.card:ℝ)≤((a:ℝ)+1)*((b:ℝ)+1)+1 := by exact_mod_cast n
  nlinarith only [nr,p,sq_nonneg B,hb]
theorem nivel_real (H N : ℕ) (hn : H≤N) {L : ℝ} (l0 : 0≤L) (ln : Real.log N=L) :
    (nivel H:ℝ)≤2*L := by
  by_cases cero : H=0
  · simp [cero,nivel]; linarith
  have p : (2:ℝ)^(nivel H)≤N := by exact_mod_cast (Nat.pow_log_le_self 2 cero).trans hn
  have lp := Real.log_le_log (by positivity) p
  rw [Real.log_pow,ln] at lp
  nlinarith only [lp,mul_le_mul_of_nonneg_left
    (show (1/2:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) (nivel H))]
theorem resto_normalizado (N : ℕ) {L B M K : ℝ} (hL : 2≤L) (hb : 1≤B)
    (logL : Real.log L=B) (hm : 0≤M) (m3 : M^3=(N:ℝ)^2) (hk : 0<K) :
    (64*(N:ℝ)^2/(⌊Real.exp (30*B)⌋₊:ℝ)*(K^2/(90*B))^2)^(1/3:ℝ)
      ≤ M*K^(4/3:ℝ)/L^10 := by
  have lp : 0<L := by linarith
  have exp : Real.exp (30*B)=L^30 := by
    calc
      _ = (Real.exp B)^30 := Real.exp_nat_mul B 30
      _ = _ := by rw [←logL,Real.exp_log lp]
  let z := (⌊L^30⌋₊:ℝ)
  have high : 2≤L^30 := hL.trans (le_self_pow₀ (by linarith) (by decide : 30≠0))
  have frac := Nat.lt_floor_add_one (L^30)
  have denom : L^30≤2*z := by dsimp [z]; linarith
  have zp : 0<z := by linarith
  rw [exp]
  let Q := K^2/(90*B)
  have q : Q≤K^2/90 := by
    dsimp [Q]; apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num); linarith
  have q0 : 0≤Q := by dsimp [Q]; positivity
  have qt := pow_le_pow_left₀ q0 q 2
  have small : 128*Q^2 ≤ K^4 := by nlinarith only [qt,sq_nonneg (K^2)]
  have num : 64*Q^2*L^30≤K^4*z := by
    nlinarith only [mul_le_mul_of_nonneg_left denom (show 0≤64*Q^2 by positivity),
      mul_le_mul_of_nonneg_right small zp.le]
  have norm : 64*(N:ℝ)^2/z*Q^2 ≤ M^3*K^4/L^30 := by
    rw [m3]; field_simp [ne_of_gt lp,ne_of_gt zp]
    linarith only [mul_le_mul_of_nonneg_left num (sq_nonneg (N:ℝ))]
  have potencia : (K^(4/3:ℝ))^3=K^4 := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hk.le]; norm_num
  let rhs := M*K^(4/3:ℝ)/L^10
  have rep : rhs^3=M^3*K^4/L^30 := by
    dsimp [rhs]; rw [div_pow,mul_pow,potencia,←pow_mul]
  have iz : ((64*(N:ℝ)^2/z*Q^2)^(1/3:ℝ))^3=64*(N:ℝ)^2/z*Q^2 := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity)]; norm_num
  change (64*(N:ℝ)^2/z*Q^2)^(1/3:ℝ)≤rhs
  by_contra! malo
  have g := pow_lt_pow_left₀ malo (show 0≤rhs by dsimp [rhs]; positivity) (by decide : 3≠0)
  linarith only [g,rep,iz,norm]
theorem suma_banda (G : Finset (Option Par)) (N H : ℕ) (d : Option Par→ℝ)
    {L B M K : ℝ} (hL : 2≤L) (hb : 1≤B) (logL : Real.log L=B)
    (ln : Real.log N=L) (hn : H≤N) (hm : 0≤M) (m3 : M^3=(N:ℝ)^2)
    (hH : (H:ℝ)≤M/L^40) (corte : 2*L≤K)
    (idx : ∀ p : Par, some p∈G → (2:ℝ)^p.1*Real.sqrt L≤L ∧ (2:ℝ)^p.2<256*B)
    (por_grupo : ∀ g∈G,d g≤16*H+
      2*(12*H*(L/(45*B)+K^2/(90*B))+3*((nivel H:ℝ)+1)*
      (64*(N:ℝ)^2/(⌊Real.exp (30*B)⌋₊:ℝ)*(K^2/(90*B))^2)^(1/3:ℝ))) :
    ∑ g∈G,d g ≤ M*(5120*((1+B)^2*K^2/L^40)+12288*((1+B)^2*(1+L)*K^(4/3:ℝ)/L^10)) := by
  let R := (64*(N:ℝ)^2/(⌊Real.exp (30*B)⌋₊:ℝ)*(K^2/(90*B))^2)^(1/3:ℝ)
  have hk : 0<K := by linarith
  have rb := resto_normalizado N hL hb logL hm m3 hk
  change R≤_ at rb
  have cnt := numero_grupos G hb (by linarith) logL idx
  have niv := nivel_real H N hn (by linarith) ln
  have q : K^2/(90*B)≤K^2/90 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have ll : L/(45*B)≤L/45 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have k2 : 4≤K^2 := by nlinarith [sq_nonneg (K-2)]
  have l2 : 2*L≤K^2 := by nlinarith [sq_nonneg (K-1)]
  have co : 16+24*(L/(45*B)+K^2/(90*B))≤5*K^2 := by linarith only [q,ll,k2,l2]
  have base : 0≤M*K^(4/3:ℝ)/L^10 := by positivity
  have lino := (mul_le_mul_of_nonneg_left co (Nat.cast_nonneg (α:=ℝ) H)).trans
    (mul_le_mul_of_nonneg_right hH (show 0≤5*K^2 by positivity))
  have mixto := mul_le_mul (a:=6*((nivel H:ℝ)+1)) (b:=12*(1+L))
    (by linarith only [niv]) rb (show 0≤R by dsimp [R]; positivity) (by positivity)
  let unit := 5*K^2*(M/L^40)+12*(1+L)*(M*K^(4/3:ℝ)/L^10)
  have cada (g) (hg : g∈G) : d g≤unit := by
    have pg := por_grupo g hg
    change d g≤16*(H:ℝ)+2*(12*(H:ℝ)*(L/(45*B)+K^2/(90*B))+3*((nivel H:ℝ)+1)*R) at pg
    dsimp [unit]; linarith only [pg,lino,mixto]
  have posU : 0≤unit := by dsimp [unit]; positivity
  have suma := sum_le_sum cada
  simp only [sum_const,nsmul_eq_mul] at suma
  calc
    _ ≤ 1024*(1+B)^2*unit := suma.trans (mul_le_mul_of_nonneg_right cnt posU)
    _ = _ := by dsimp [unit]; ring
end Erdos425.AuditoriaTernas.FamiliaInterior
end
section
namespace Erdos425.AuditoriaTernas.CoberturaBorde
open Finset CoberturaBanda
private theorem cerca (x H : ℕ) {M L B : ℝ} (hh : H≠0) (lp : 0<L)
    (logL : Real.log L=B) (b0 : 0≤B) (hM : (H:ℝ)≤M) (alto : M/L^40<x) :
    (nivel H:ℝ)-(nivel x:ℝ)≤80*B+1 := by
  have xi := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  have ha : (2:ℝ)^(nivel H)≤H := by exact_mod_cast Nat.pow_log_le_self 2 hh
  have cap : (2:ℝ)^(nivel H)<(2:ℝ)^(nivel x+1)*L^40 :=
    (ha.trans hM).trans_lt (((div_lt_iff₀ (by positivity)).mp alto).trans
      (mul_lt_mul_of_pos_right (by exact_mod_cast xi : (x:ℝ)<2^(nivel x+1)) (by positivity)))
  have l := Real.log_lt_log (by positivity) cap
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,logL] at l
  push_cast at l
  by_cases pequena : (nivel H:ℝ)-(nivel x:ℝ)-1≤0
  · linarith
  · nlinarith only [l,mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9])
      (le_of_lt (lt_of_not_ge pequena))]
private theorem cuenta (C : Finset Par) (k m d : ℕ)
    (datos : ∀ q∈C,q.1+q.2≤k ∧ k≤q.1+q.2+2 ∧
      max q.1 q.2 ≤ m ∧ m-max q.1 q.2≤d) : C.card≤6*(d+1) := by
  let codigo (q : Par) : Bool × (ℕ×ℕ) := (decide (q.2≤q.1),m-max q.1 q.2,k-(q.1+q.2))
  have inj : Set.InjOn codigo (C:Set Par) := by
    intro x hx y hy h
    have a := congrArg Prod.fst h
    have b := congrArg (fun t : Bool×(ℕ×ℕ) => t.2.1) h
    have c := congrArg (fun t : Bool×(ℕ×ℕ) => t.2.2) h
    dsimp [codigo] at a b c
    have dx := datos x hx
    have dy := datos y hy
    by_cases x' : x.2≤x.1 <;> by_cases y' : y.2≤y.1 <;>
      simp [x',y'] at a <;> apply Prod.ext <;> omega
  have sub : C.image codigo ⊆ (univ : Finset Bool) ×ˢ (range (d+1) ×ˢ range 3) := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have h := datos q hq
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (by dsimp [codigo]; omega),
      mem_range.mpr (by dsimp [codigo]; omega)⟩⟩
  have h := (card_image_of_injOn inj).symm.le.trans (card_le_card sub)
  simp only [card_product,card_univ,Fintype.card_bool,card_range] at h
  omega
theorem numero_borde (E : Finset Par) (N H : ℕ) {M L B : ℝ} (lp : 1≤L)
    (logL : Real.log L=B) (hM : (H:ℝ)≤M)
    (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N) (topes : ∀ e∈E,e.1≤H ∧ e.2≤H)
    (alto : ∀ e∈E,M/L^40 < max (e.1:ℝ) (e.2:ℝ)) :
    ((ocupadas E).card:ℝ) ≤ 480*(1+B) := by
  have b0 : 0≤B := logL ▸ Real.log_nonneg lp
  let d := ⌊80*B+1⌋₊
  have h := cuenta (ocupadas E) (nivel N) (nivel H) d (by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    have z := geometria (banda e he)
    let x := max e.1 e.2
    have ex : nivel x=max (nivel e.1) (nivel e.2) :=
      (show Monotone nivel from fun _ _ v => Nat.log_mono_right (b:=2) v).map_max
    have xh : x≤H := max_le (topes e he).1 (topes e he).2
    have ep : e.1≠0 := by intro v; have h := (banda e he).1; simp [v] at h
    have xp : x≠0 := Nat.ne_of_gt ((Nat.pos_of_ne_zero ep).trans_le (le_max_left _ _))
    have hh : H≠0 := by omega
    have d1 := cerca x H hh (by linarith) logL b0 hM (by simpa only [x,Nat.cast_max] using alto e he)
    have lim := Nat.log_mono_right (b:=2) xh
    change nivel x≤nivel H at lim
    have bound : nivel H-nivel x≤d := Nat.le_floor (by rwa [Nat.cast_sub lim])
    rw [ex] at lim bound
    exact ⟨z.1,z.2.1,lim,bound⟩)
  have dh : (d:ℝ)≤80*B+1 := Nat.floor_le (by positivity)
  have h' : ((ocupadas E).card:ℝ)≤6*((d:ℝ)+1) := by exact_mod_cast h
  linarith
theorem borde_desde_medias {A : Finset ℕ} (E : Finset Par) (N H a : ℕ) (corte : ℕ→ℕ→ℕ)
    {M L B K : ℝ} (lp : 1≤L) (hb : 256≤B) (logL : Real.log L=B)
    (hM : (H:ℝ)≤M) (mN : M=(N:ℝ)^(2/3:ℝ)) (hk : 0≤K)
    (adm : RProductsDistinct 3 A) (sq : ∀ n∈A,Squarefree n)
    (et : ∀ e∈E,e.1*e.2∈A) (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (t : ∀ e∈E,e.1≤H ∧ e.2≤H) (alto : ∀ e∈E,M/L^40 < max (e.1:ℝ) (e.2:ℝ))
    (com : ∀ e∈E,a≤corte e.1 e.2)
    (media : ∀ q∈ocupadas E,∀ u∈({tope q.1,derecho N q}:Finset ℕ),
      ∑ i∈Icc 1 u,(peso a i:ℝ)≤K*u*Real.sqrt (B/L)) :
    ∑ e∈E,(peso (corte e.1 e.2) e.1:ℝ)*(peso (corte e.1 e.2) e.2:ℝ) ≤
      (3*K*24+3*(K*K)^(2/3:ℝ)*(2:ℝ)^(2/3:ℝ)*480)*M*Real.sqrt (B/L) := by
  let C := ocupadas E
  let cell := fun q => E.filter (fun e=>caja e=q)
  let w := fun e : Par => (peso (corte e.1 e.2) e.1:ℝ)*(peso (corte e.1 e.2) e.2:ℝ)
  have por (q : Par) (hq : q∈C) : ∑ e∈cell q,w e ≤
      3*K*((tope q.1:ℝ)+(derecho N q:ℝ))*Real.sqrt (B/L)+
      (3*(K*K)^(2/3:ℝ)*(2:ℝ)^(2/3:ℝ))*M*(Real.sqrt (B/L))^(4/3:ℝ) := by
    let U := tope q.1
    let V := derecho N q
    have sub : cell q⊆(Icc 1 U)×ˢ(Icc 1 V) := by
      intro e he
      obtain ⟨ee,eq⟩ := mem_filter.mp he
      have g := geometria (banda e ee)
      have uv := (banda e ee).1
      have iz : e.1≠0 := by intro h; simp [h] at uv
      have de : e.2≠0 := by intro h; simp [h] at uv
      dsimp [U,V]; rw [←eq]
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero iz,g.2.2.1⟩,
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero de,g.2.2.2.1⟩⟩
    have area : (U:ℝ)*(V:ℝ)≤2*N := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hq
      exact_mod_cast (geometria (banda e he)).2.2.2.2
    have ar := Real.rpow_le_rpow (show (0:ℝ)≤U*V by positivity) area (by norm_num : (0:ℝ)≤2/3)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg (α:=ℝ) N),←mN] at ar
    have c := RectanguloBanda.caja_del_borde adm sq (E:=cell q)
      (fun e he=>et e (mem_filter.mp he).1) (fun e he=>banda e (mem_filter.mp he).1)
      (fun _ h=>Nat.ne_of_gt (mem_Icc.mp h).1) (fun _ h=>Nat.ne_of_gt (mem_Icc.mp h).1)
      corte a (fun i _ j _ he=>com (i,j) (mem_filter.mp he).1) hk (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _) (media q hq _ (by simp [U]))
      (media q hq _ (by simp [V])) ar
    have igual : (((Icc 1 U)×ˢ(Icc 1 V)).filter (·∈cell q))=cell q := by
      ext e; exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨sub h,h⟩⟩
    have suma : (∑ e∈cell q,w e)=∑ i∈Icc 1 U, ∑ j∈Icc 1 V,
        if (i,j)∈cell q then w (i,j) else 0 := by
      calc
        _ = ∑ e∈(Icc 1 U)×ˢ(Icc 1 V), if e∈cell q then w e else 0 := by rw [←sum_filter,igual]
        _ = _ := sum_product ..
    exact suma.le.trans c
  have cov := cobertura E N H banda t
  have x : (∑ q∈C,(tope q.1:ℝ))≤12*(H:ℝ) := by exact_mod_cast cov.2.1
  have y : (∑ q∈C,(derecho N q:ℝ))≤12*(H:ℝ) := by exact_mod_cast cov.2.2
  have total : ∑ q∈C,((tope q.1:ℝ)+(derecho N q:ℝ))≤24*M := by rw [sum_add_distrib]; linarith
  have escala := (BordeInicial.escala_grande (by linarith : 0<L) (logL.symm ▸ hb)).2.2
  rw [logL] at escala
  rw [particion]
  exact BordeInicial.presupuesto_borde C _ _ (by linarith) (by linarith) escala
    (by positivity) (by positivity) (by norm_num) ((Nat.cast_nonneg H).trans hM)
    por total (numero_borde E N H lp logL hM banda t alto)
end Erdos425.AuditoriaTernas.CoberturaBorde
end
section
namespace Erdos425.AuditoriaTernas.DescarteAgregado
open Finset CoberturaBanda DescartesDeLista PrimerCorteDeLista
open scoped Classical
noncomputable section
def fibra (E : Finset Par) (q : Par) := E.filter (fun e => caja e=q)
def izq (E : Finset Par) (q : Par) := (fibra E q).image Prod.fst
def der (E : Finset Par) (q : Par) := (fibra E q).image Prod.snd
private theorem geo {E : Finset Par} {N : ℕ} (band : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (q : Par) {e : Par} (he : e∈fibra E q) :
    e.1∈Icc 1 (tope q.1) ∧ e.2∈Icc 1 (derecho N q) ∧
    tope q.1*derecho N q≤2*N ∧ 2^q.1≤e.1 := by
  obtain ⟨inE,rfl⟩ := mem_filter.mp he
  have h := band e inE
  have nz : 0<e.1*e.2 := by omega
  have u := Nat.pos_of_ne_zero (left_ne_zero_of_mul nz.ne')
  have v := Nat.pos_of_ne_zero (right_ne_zero_of_mul nz.ne')
  have g := geometria h
  exact ⟨mem_Icc.mpr ⟨u,g.2.2.1⟩,mem_Icc.mpr ⟨v,g.2.2.2.1⟩,g.2.2.2.2,Nat.pow_log_le_self 2 u.ne'⟩
private theorem suma {A : Finset ℕ} (adm : RProductsDistinct 3 A) (sq : ∀ m∈A,Squarefree m)
    (E : Finset Par) (N H : ℕ) (et : ∀ e∈E,e.1*e.2∈A)
    (band : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N) (top : ∀ e∈E,e.1≤H ∧ e.2≤H)
    {R : ℝ} (mix : ∀ q∈ocupadas E,((izq E q).card:ℝ)*(der E q).card≤R) :
    (E.card:ℝ)≤24*H+((ocupadas E).card:ℝ)*((16:ℝ)^(1/3:ℝ)*R^(2/3:ℝ)) := by
  have row (q : Par) (hq : q∈ocupadas E) :
      ((fibra E q).card:ℝ)≤tope q.1+derecho N q+(16:ℝ)^(1/3:ℝ)*R^(2/3:ℝ) := by
    have xs : izq E q ⊆ Icc 1 (tope q.1) := by
      rintro _ h; obtain ⟨e,he,rfl⟩ := mem_image.mp h; exact (geo band q he).1
    have ys : der E q ⊆ Icc 1 (derecho N q) := by
      rintro _ h; obtain ⟨e,he,rfl⟩ := mem_image.mp h; exact (geo band q he).2.1
    have r := RectanguloBanda.cota_rectangulo (S:=izq E q) (T:=der E q) (E:=fibra E q)
      adm sq (fun e he => et _ (mem_filter.mp he).1) (fun e he => band _ (mem_filter.mp he).1)
      (fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩)
      (fun e he => by have := (mem_Icc.mp (xs he)).1; omega)
      (fun e he => by have := (mem_Icc.mp (ys he)).1; omega)
    have x : ((izq E q).card:ℝ)≤tope q.1 := by exact_mod_cast (by simpa using card_le_card xs : (izq E q).card≤tope q.1)
    have y : ((der E q).card:ℝ)≤derecho N q := by exact_mod_cast (by simpa using card_le_card ys : (der E q).card≤derecho N q)
    exact r.trans (add_le_add (add_le_add x y) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (mix q hq) (by norm_num)) (by positivity)))
  have parts := particion E (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at parts
  have z := sum_le_sum row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at z
  have b := cobertura E N H band top
  have x : (∑ q∈ocupadas E,((tope q.1):ℝ))≤12*H := by exact_mod_cast b.2.1
  have y : (∑ q∈ocupadas E,((derecho N q):ℝ))≤12*H := by exact_mod_cast b.2.2
  change (E.card:ℝ)=∑ q∈ocupadas E,((fibra E q).card:ℝ) at parts
  linarith only [x,y,z,parts]
theorem cerca {A : Finset ℕ} (adm : RProductsDistinct 3 A) (sq : ∀ m∈A,Squarefree m)
    (E : Finset Par) (N H : ℕ) (et : ∀ e∈E,e.1*e.2∈A)
    (band : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N) (top : ∀ e∈E,e.1≤H ∧ e.2≤H)
    {L M : ℝ} (lp : 1≤L) (hm : (H:ℝ)≤M)
    (pr : ∀ e∈E,e.1.Prime ∧ L/3≤Real.log e.1 ∧ M*Real.exp (-Real.sqrt L)<e.1) :
    (E.card:ℝ) ≤ 24*H+480*(1+Real.sqrt L)*((16:ℝ)^(1/3:ℝ)*((6*Real.log 4)*(2*N)/L)^(2/3:ℝ)) := by
  have ll : 0<L := by linarith
  have r := suma adm sq E N H et band top (R:=(6*Real.log 4)*(2*N)/L) (by
    intro q hq
    obtain ⟨w,hw,cq⟩ := mem_image.mp hq
    have witness : w∈fibra E q := mem_filter.mpr ⟨hw,cq⟩
    have area := (geo band q witness).2.2.1
    have x := cuenta_primos (izq E q) (U:=tope q.1) (L:=L) (by unfold tope; positivity) ll (by
      intro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have h := pr e (mem_filter.mp he).1
      have g := geo band q he
      refine ⟨h.1,by exact_mod_cast (mem_Icc.mp g.1).2,?_,h.2.1⟩
      exact_mod_cast (by simpa [tope,pow_succ,mul_comm] using Nat.mul_le_mul_left 2 g.2.2.2 : tope q.1≤2*e.1))
    have ys : der E q⊆Icc 1 (derecho N q) := by
      intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact (geo band q he).2.1
    have y : ((der E q).card:ℝ)≤derecho N q := by exact_mod_cast (by simpa using card_le_card ys : (der E q).card≤derecho N q)
    have a : (tope q.1:ℝ)*derecho N q≤2*N := by exact_mod_cast area
    calc
      _ ≤ ((6*Real.log 4)*(tope q.1)/L)*(derecho N q) := mul_le_mul x y (by positivity) (by positivity)
      _ = (6*Real.log 4)*((tope q.1:ℝ)*derecho N q)/L := by ring
      _ ≤ _ := by gcongr)
  have root := Real.sqrt_nonneg L
  have near := CoberturaBorde.numero_borde E N H (L:=Real.exp (Real.sqrt L/40)) (B:=Real.sqrt L/40)
    (Real.one_le_exp (by positivity)) (Real.log_exp _) hm band top (fun e he => by
      apply lt_of_lt_of_le _ (le_max_left _ _)
      rw [←Real.exp_nat_mul]; push_cast; rw [show (40:ℝ)*(Real.sqrt L/40)=Real.sqrt L by ring,div_eq_mul_inv,←Real.exp_neg]
      exact (pr e he).2.2)
  apply r.trans
  gcongr
  linarith
theorem ultimo {A : Finset ℕ} (adm : RProductsDistinct 3 A) (sq : ∀ m∈A,Squarefree m)
    (E : Finset Par) (N H J : ℕ) (et : ∀ e∈E,e.1*e.2∈A)
    (band : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N) (top : ∀ e∈E,e.1≤H ∧ e.2≤H)
    {M L : ℝ} (mp : 0<M) (lp : 0<L) (last : 128*Real.log L≤(2:ℝ)^J)
    (fail : ∀ e∈E,e.1=grande (e.1*e.2) ∧ ∃ t : ℝ,1≤t ∧ 4*(2:ℝ)^J≤t ∧
      t≤Real.log (M/e.1) ∧ Real.log (M/e.1)<2*t ∧ ¬cumple (e.1*e.2) t J) :
    (E.card:ℝ)≤24*H+(3*((nivel H:ℝ)+1))*((16:ℝ)^(1/3:ℝ)*((2*N)*coste/L^16)^(2/3:ℝ)) := by
  have r := suma adm sq E N H et band top (R:=(2*N)*coste/L^16) (by
    intro q hq
    obtain ⟨w,hw,cq⟩ := mem_image.mp hq
    have witness : w∈fibra E q := mem_filter.mpr ⟨hw,cq⟩
    let P := (2:ℝ)^q.1
    let G := Real.log (M/P)
    have info (e : Par) (he : e∈fibra E q) :
        4≤G/(2:ℝ)^J ∧ e.2∈raros (max 2 (derecho N q)) G J := by
      obtain ⟨pe,t,t1,bot,lo,hi,f⟩ := fail e (mem_filter.mp he).1
      have z := geo band q he
      have bounds := escala_comun mp (by dsimp [P]; positivity : 0<P)
        (by dsimp [P]; exact_mod_cast z.2.2.2 : P≤(e.1:ℝ))
        (by simpa [P,tope,pow_succ,mul_comm] using (show (e.1:ℝ)≤tope q.1 by exact_mod_cast (mem_Icc.mp z.1).2))
        t1 lo hi
      have ep : 0<e.1 := (mem_Icc.mp z.1).1
      have co : e.1*e.2/grande (e.1*e.2)=e.2 := by rw [←pe,Nat.mul_div_cancel_left _ ep]
      refine ⟨(le_div_iff₀ (by positivity)).mpr (bot.trans bounds.1),?_⟩
      rw [←co]
      apply cubierto _ f bounds.1 bounds.2
      rw [co]
      exact mem_Icc.mpr ⟨(mem_Icc.mp z.2.1).1,((mem_Icc.mp z.2.1).2).trans (le_max_right _ _)⟩
    have v2 : 2≤derecho N q := by
      by_contra! small
      obtain ⟨pe,t,t1,_,_,_,f⟩ := fail w hw
      have g := geo band q witness
      have one : w.2=1 := by have := mem_Icc.mp g.2.1; omega
      have pos := (mem_Icc.mp g.1).1
      apply f
      unfold cumple
      rw [←pe,Nat.mul_div_cancel_left _ pos,one]
      simp only [MediaGirada.parte,Nat.factorization_one,
        Finsupp.coe_zero,Pi.zero_apply,pow_zero,prod_const_one,Nat.cast_one]
      exact Real.one_le_exp (by linarith)
    have ys : der E q⊆raros (derecho N q) G J := by
      intro b hb; obtain ⟨e,he,rfl⟩ := mem_image.mp hb; simpa [max_eq_right v2] using (info e he).2
    have y := (show ((der E q).card:ℝ)≤(raros (derecho N q) G J).card by exact_mod_cast card_le_card ys).trans
      (ahorro _ _ v2 lp (info w witness).1 last)
    have xs : izq E q⊆Icc 1 (tope q.1) := by
      intro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact (geo band q he).1
    have x : ((izq E q).card:ℝ)≤tope q.1 := by exact_mod_cast (by simpa using card_le_card xs : (izq E q).card≤tope q.1)
    have a : (tope q.1:ℝ)*derecho N q≤2*N := by exact_mod_cast (geo band q witness).2.2.1
    calc
      _ ≤ (tope q.1:ℝ)*(coste*derecho N q/L^16) := mul_le_mul x y (by positivity) (by positivity)
      _ = ((tope q.1:ℝ)*derecho N q)*coste/L^16 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a (by unfold coste; positivity)) (by positivity))
  have costpos : 0≤coste := by unfold coste; positivity
  have count : ((ocupadas E).card:ℝ)≤3*((nivel H:ℝ)+1) := by exact_mod_cast (cobertura E N H band top).1
  apply r.trans
  gcongr
end
end Erdos425.AuditoriaTernas.DescarteAgregado
end
section
namespace Erdos425.AuditoriaTernas.MasaInicialDeLista
open Finset PesoCociente CruceExcepciones TrasladosDelGrupo PrimerCorteDeLista
noncomputable section
def fibra (m p y : ℕ) := (m.divisors.filter fun u => p∣u ∧ u∣p*suave y m).image (fun u => (u,m/u))
private theorem etiqueta {m p y : ℕ} {e : ℕ×ℕ} (h : e∈fibra m p y) : e.1*e.2=m := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp hu).1).1
theorem unidad {m p y : ℕ} (sq : Squarefree m) (pm : p∈m.primeFactors) (yp : y<p) :
    masaDe (fibra m p y) y=1 := by
  let S := hasta y m
  let U := m.divisors.filter fun u => p∣u ∧ u∣p*suave y m
  let v := fun D : Finset ℕ => p*D.prod id
  have pp := (Nat.mem_primeFactors.mp pm).1
  have hs : S⊆m.primeFactors := filter_subset _ _
  have notp : p∉S := fun h => (not_le.mpr yp) (mem_filter.mp h).2
  have ps (D : Finset ℕ) (sub : D⊆S) : (D.prod id).primeFactors=D :=
    Nat.primeFactors_prod (fun q h => (Nat.mem_primeFactors.mp (hs (sub h))).1)
  have ui : U=S.powerset.image v := by
    ext u; constructor
    · intro h
      obtain ⟨div,pd,lim⟩ := mem_filter.mp h
      obtain ⟨d,eq⟩ := pd
      have dsu : d∣suave y m := Nat.dvd_of_mul_dvd_mul_left pp.pos (eq ▸ lim)
      have dm : d∣m := (show d∣u from ⟨p,eq.trans (mul_comm ..)⟩).trans (Nat.mem_divisors.mp div).1
      have sd := sq.squarefree_of_dvd dm
      have spos : 0<suave y m := prod_pos (fun q h => (Nat.mem_primeFactors.mp (hs h)).1.pos)
      have rd : (suave y m).primeFactors=S := ps S Subset.rfl
      exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr (rd ▸ Nat.primeFactors_mono dsu spos.ne'),
        by dsimp only [v]; exact (congrArg (p*·) (Nat.prod_primeFactors_of_squarefree sd)).trans eq.symm⟩
    · intro h; obtain ⟨D,hh,rfl⟩ := mem_image.mp h
      have sub := mem_powerset.mp hh
      have ins : insert p D⊆m.primeFactors := insert_subset pm (sub.trans hs)
      have h1 := (prod_dvd_prod_of_subset _ _ id ins).trans m.prod_primeFactors_dvd
      rw [prod_insert (fun h => notp (sub h)),id_eq] at h1
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h1,sq.ne_zero⟩,dvd_mul_right ..,
        Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ id sub)⟩
  have n : (fibra m p y).card=2^S.card := by
    change (U.image _).card=_
    rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h),ui,card_image_of_injOn,card_powerset]
    intro D h K k eq
    have same : D.prod id=K.prod id := Nat.eq_of_mul_eq_mul_left pp.pos eq
    exact (ps D (mem_powerset.mp h)).symm.trans ((congrArg Nat.primeFactors same).trans (ps K (mem_powerset.mp k)))
  have w (e : ℕ×ℕ) (he : e∈fibra m p y) : PreimagenesEtapa.masa y e=1/(2:ℝ)^S.card := by
    have eq := etiqueta he
    have uv : Squarefree (e.1*e.2) := eq ▸ sq
    have h := peso_extremos y e.1 e.2 uv.of_mul_left uv.of_mul_right
    rw [eq,Omega_libre _ _ sq,div_pow,one_pow] at h
    have hr := congrArg (fun q : ℚ => (q:ℝ)) h
    simpa only [PreimagenesEtapa.masa,S,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using hr
  unfold masaDe; rw [sum_congr rfl w,sum_const,nsmul_eq_mul,n]; push_cast; field_simp
theorem grupo (A : Finset ℕ) (P : ℕ→ℕ) (y : ℕ) (sq : ∀ m∈A,Squarefree m)
    (val : ∀ m∈A,P m∈m.primeFactors ∧ y<P m) :
    masaDe (adaptativo A P y) y=A.card := by
  change (∑ e∈A.biUnion (fun m => fibra m (P m) y),PreimagenesEtapa.masa y e)=_
  rw [sum_biUnion]
  · calc
      _ = ∑ _m∈A,(1:ℝ) := sum_congr rfl (fun m hm => unidad (sq m hm) (val m hm).1 (val m hm).2)
      _ = _ := by simp
  · intro m _ n _ ne; apply disjoint_left.mpr; intro e h k
    exact ne ((etiqueta h).symm.trans (etiqueta k))
end
end Erdos425.AuditoriaTernas.MasaInicialDeLista
end
section
namespace Erdos425.AuditoriaTernas.EntradaDesdeLaLista
open Finset PrimerCorteDeLista AltasDesdeLaLista DescarteAgregado
open scoped Classical
noncomputable section
def asignadas (G : Finset ℕ) (L : ℝ) (K J : ℕ) :=
  ((range (K+1)) ×ˢ (Icc 4 J)).biUnion fun i =>
    grupo G (Real.exp (2*L/3)) ((2:ℝ)^i.1*Real.sqrt L) i.2
def costeCerca := 24+960*(16:ℝ)^(1/3:ℝ)*(12*Real.log 4)^(2/3:ℝ)
def costeRara := 24+9*(16:ℝ)^(1/3:ℝ)*(2*DescartesDeLista.coste)^(2/3:ℝ)
theorem descartadas (A : Finset ℕ) (adm : RProductsDistinct 3 A) (N K J : ℕ)
    (np : 0<N) (lp : 3≤Real.log N) (larga : 2048≤Real.log (Real.log N))
    (kt : Real.log N/3<(2:ℝ)^(K+1)*Real.sqrt (Real.log N))
    (jb : 128*Real.log (Real.log N)≤(2:ℝ)^J) (jt : (2:ℝ)^J≤256*Real.log (Real.log N)) :
    let L := Real.log (N:ℝ)
    let M := Real.exp (2*L/3)
    let B := banda A N
    let G := (grandes B L).filter (fun m => (grande m:ℝ)≤M)
    ((G \ asignadas G L K J).card:ℝ) ≤ (costeCerca+costeRara)*(N:ℝ)^(2/3:ℝ) := by
  dsimp only
  let L := Real.log (N:ℝ)
  let M := Real.exp (2*L/3)
  let H := ⌊M⌋₊
  let B := banda A N
  let G := (grandes B L).filter (fun m => (grande m:ℝ)≤M)
  let D := G \ asignadas G L K J
  let f := fun m : ℕ => (grande m,m/grande m)
  let g := fun m : ℕ => Real.log (M/(grande m))
  let C := D.filter (fun m => g m<Real.sqrt L)
  let F := D.filter (fun m => Real.sqrt L≤g m)
  have l3 : 3≤L := lp
  have lpos : 0<L := by linarith
  have mp : 0<M := Real.exp_pos _
  have nn : 0<(N:ℝ) := by exact_mod_cast np
  have nr : Real.exp L=N := Real.exp_log nn
  have mm : M=(N:ℝ)^(2/3:ℝ) := by rw [Real.rpow_def_of_pos nn]; dsimp [M,L]; congr 1; ring
  have hH : (H:ℝ)≤M := Nat.floor_le mp.le
  have hn : H≤N := by
    have cap := Real.exp_le_exp.mpr (by linarith : 2*L/3≤L)
    exact_mod_cast hH.trans (cap.trans_eq nr)
  have root := Real.sqrt_nonneg L
  have r1 : 1≤Real.sqrt L := by nlinarith [Real.sq_sqrt lpos.le]
  have j4 : 4≤J := by
    by_contra! hj
    have s := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show J≤3 by omega)
    norm_num at s; linarith
  have datum {m : ℕ} (h : m∈D) :
      m∈B ∧ 1 < m ∧ L/3<Real.log (grande m) ∧ (grande m:ℝ)≤M := by
    have h1 := mem_filter.mp (mem_sdiff.mp h).1
    have h2 := mem_filter.mp h1.1
    exact ⟨h2.1,h2.2.1,h2.2.2,h1.2⟩
  have ident {m : ℕ} (h : m∈D) : (f m).1*(f m).2=m := by
    obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr (datum h).2.1) (id : ℕ→ℕ)
    exact Nat.mul_div_cancel' ((Nat.mem_primeFactors.mp (by simpa [grande,eq] using hp : grande m∈m.primeFactors)).2.1)
  have square (m : ℕ) (hm : m∈B) := (mem_filter.mp hm).2.1
  have band (m : ℕ) (hm : m∈B) := (mem_filter.mp hm).2.2
  have jn : RProductsDistinct 3 B := fun _ _ hs ht => adm (hs.trans (filter_subset _ _)) (ht.trans (filter_subset _ _))
  have props (Z : Finset ℕ) (zs : Z⊆D) :
      (Z.image f).card=Z.card ∧ (∀ e∈Z.image f,e.1*e.2∈B) ∧
      (∀ e∈Z.image f,N<2*(e.1*e.2) ∧ e.1*e.2≤N) ∧ (∀ e∈Z.image f,e.1≤H ∧ e.2≤H) := by
    have lab (e : ℕ×ℕ) (he : e∈Z.image f) : e.1*e.2∈B := by
      obtain ⟨m,hm,rfl⟩ := mem_image.mp he; rw [ident (zs hm)]; exact (datum (zs hm)).1
    refine ⟨card_image_of_injOn (fun a ha b hb h => (ident (zs ha)).symm.trans
      ((congrArg (fun e : ℕ×ℕ => e.1*e.2) h).trans (ident (zs hb)))),lab,fun e he => band _ (lab e he),?_⟩
    intro e he; obtain ⟨m,hm,rfl⟩ := mem_image.mp he
    obtain ⟨mb,m1,logp,big⟩ := datum (zs hm)
    have gp := grande_primo m1
    have pp : 0<(grande m:ℝ) := by exact_mod_cast gp.pos
    have pmin := (Real.exp_le_exp.mpr logp.le).trans_eq (Real.exp_log pp)
    have pr : (grande m:ℝ)*(m/grande m:ℕ)=(m:ℝ) := by exact_mod_cast ident (zs hm)
    have nmax : (m:ℝ)≤N := by exact_mod_cast (band m mb).2
    have eq : Real.exp (L/3)*M=(N:ℝ) := by dsimp [M]; rw [←Real.exp_add,show L/3+2*L/3=L by ring,nr]
    refine ⟨Nat.le_floor big,Nat.le_floor ?_⟩
    change ((m/grande m:ℕ):ℝ)≤M
    apply le_of_mul_le_mul_left _ (Real.exp_pos (L/3))
    exact (mul_le_mul_of_nonneg_right pmin (Nat.cast_nonneg _)).trans (pr.le.trans (nmax.trans eq.ge))
  have hc := props C (filter_subset _ _)
  have hf := props F (filter_subset _ _)
  have near := cerca jn square (C.image f) N H hc.2.1 hc.2.2.1 hc.2.2.2 (by linarith : 1≤L) hH (by
    intro e he; obtain ⟨m,hm,rfl⟩ := mem_image.mp he
    obtain ⟨h,gl⟩ := mem_filter.mp hm
    obtain ⟨_,m1,low,_⟩ := datum h
    have pp : 0<(grande m:ℝ) := by exact_mod_cast (grande_primo m1).pos
    have gform : g m=2*L/3-Real.log (grande m) := by simp [g,M,Real.log_div mp.ne' pp.ne']
    refine ⟨grande_primo m1,low.le,?_⟩
    change Real.exp (2*L/3)*Real.exp (-Real.sqrt L)<(grande m:ℝ)
    rw [←Real.exp_add,←Real.exp_log pp]; apply Real.exp_lt_exp.mpr; linarith)
  have far := ultimo jn square (F.image f) N H J hf.2.1 hf.2.2.1 hf.2.2.2 mp lpos jb (by
    intro e he; obtain ⟨m,hm,rfl⟩ := mem_image.mp he
    obtain ⟨h,gl⟩ := mem_filter.mp hm
    have idm := ident h
    rw [idm]
    obtain ⟨_,m1,low,_⟩ := datum h
    have pp : 0<(grande m:ℝ) := by exact_mod_cast (grande_primo m1).pos
    have gform : g m=2*L/3-Real.log (grande m) := by simp [g,M,Real.log_div mp.ne' pp.ne']
    obtain ⟨k,kk,lo,hi⟩ := escala_de_etiqueta lpos gl (by linarith : g m≤L/3) K kt
    let t := (2:ℝ)^k*Real.sqrt L
    have bot : Real.sqrt L≤t := le_mul_of_one_le_left root (one_le_pow₀ (by norm_num))
    have deep : 4*(2:ℝ)^J≤Real.sqrt L := by nlinarith only [amplitud lpos larga,jt,show (2048:ℝ)≤Real.log L from larga,sq_nonneg (Real.log L-1)]
    refine ⟨rfl,t,r1.trans bot,deep.trans bot,lo,hi,?_⟩
    intro ok
    have esc : M*Real.exp (-2*t)<(grande m:ℝ) ∧ (grande m:ℝ)≤M*Real.exp (-t) := by
      change Real.exp (2*L/3)*_< _ ∧ _≤Real.exp (2*L/3)*_
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_log pp]
      constructor
      · apply Real.exp_lt_exp.mpr; change g m<2*t at hi; linarith
      · apply Real.exp_le_exp.mpr; change t≤g m at lo; linarith
    obtain ⟨j,ju,inc⟩ := cobertura (mem_sdiff.mp h).1 j4 esc ok
    apply (mem_sdiff.mp h).2
    exact mem_biUnion.mpr ⟨(k,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_Icc.mpr ⟨(mem_filter.mp inc).2.2.2.1,ju⟩⟩,inc⟩)
  have union : D⊆C∪F := by
    intro m hm; rcases lt_or_ge (g m) (Real.sqrt L) with q|q
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,q⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,q⟩)
  have all : (D.card:ℝ)≤C.card+F.card := by exact_mod_cast (card_le_card union).trans (card_union_le ..)
  rw [hc.1] at near; rw [hf.1] at far
  have niv := FamiliaInterior.nivel_real H N hn lpos.le (rfl : Real.log N=L)
  let a : ℝ := 2/3
  have npos : 0≤(N:ℝ) := nn.le
  have cose : 0≤DescartesDeLista.coste := by unfold DescartesDeLista.coste; positivity
  have ex1 : ((6*Real.log 4)*(2*N)/L)^a=(12*Real.log 4)^a*(N:ℝ)^a/L^a := by
    rw [show (6*Real.log 4)*(2*(N:ℝ))=(12*Real.log 4)*N by ring,Real.div_rpow (by positivity) lpos.le,Real.mul_rpow (by positivity) npos]
  have ex2 : ((2*N:ℝ)*DescartesDeLista.coste/L^16)^a=(2*DescartesDeLista.coste)^a*(N:ℝ)^a/(L^16)^a := by
    rw [show (2*(N:ℝ))*DescartesDeLista.coste=(2*DescartesDeLista.coste)*N by ring,Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) npos]
  change _≤24*H+480*(1+Real.sqrt L)*((16:ℝ)^(1/3:ℝ)*((6*Real.log 4)*(2*(N:ℝ))/L)^a) at near
  rw [ex1] at near; rw [show (2/3:ℝ)=a from rfl,ex2] at far
  have cap1 : (1+Real.sqrt L)/L^a≤2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have lr : Real.sqrt L≤L^a := by rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le (by linarith); norm_num [a]
    linarith
  have cap2 : (3*((CoberturaBanda.nivel H:ℝ)+1))/(L^16)^a≤9 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have lr : L≤(L^16)^a := by
      rw [←Real.rpow_natCast_mul lpos.le]
      calc
        L = L^(1:ℝ) := (Real.rpow_one L).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [a])
    linarith
  let Z := (16:ℝ)^(1/3:ℝ)*(N:ℝ)^a
  have c1 := mul_le_mul_of_nonneg_right cap1 (show 0≤480*Z*(12*Real.log 4)^a by dsimp [Z,a]; positivity)
  have c2 := mul_le_mul_of_nonneg_right cap2 (show 0≤Z*(2*DescartesDeLista.coste)^a by dsimp [Z,a]; positivity)
  rw [mm] at hH
  change (D.card:ℝ)≤_
  dsimp only [costeCerca,costeRara,Z,a] at *
  ring_nf at near far c1 c2 hH ⊢
  linarith only [all,near,far,c1,c2,hH]
end
end Erdos425.AuditoriaTernas.EntradaDesdeLaLista
end
section
namespace Erdos425.AuditoriaTernas.BordeDesdeFactores
open Finset CoberturaBanda
noncomputable def constante : ℝ :=
  (Real.exp 1)^2*(2+1/Real.log 2)*(Real.exp 1*Real.log 4+9/Real.exp 1)
noncomputable def umbral (L B : ℝ) := ⌊Real.exp (L/(3072*B))⌋₊
private theorem corte_geometrico {N x v : ℕ} {L B : ℝ} (Lpos : 1≤L) (B0 : 256≤B)
    (logN : Real.log N=L) (logL : Real.log L=B)
    (banda : N<2*(x*v) ∧ x*v≤N) (tope : (v:ℝ)≤(N:ℝ)^(2/3:ℝ)) :
    2≤umbral L B ∧ umbral L B ≤ x := by
  have lpos : 0<L := by linarith
  have bpos : 0<B := by linarith
  have esc := BordeInicial.escala_grande lpos (logL.symm ▸ B0)
  rw [logL] at esc
  have base : 3072*B ≤ (1+B)^7 := by
    calc
      _ ≤ (256:ℝ)^2*B := by nlinarith
      _ ≤ B^2*B := by gcongr
      _ = B^3 := by ring
      _ ≤ (1+B)^3 := by gcongr; linarith
      _ ≤ (1+B)^7 := pow_le_pow_right₀ (by linarith) (by decide)
  have uno : 1≤L/(3072*B) := (one_le_div (by positivity)).mpr (base.trans esc.2.2)
  have inferior : 2≤umbral L B := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by have := Real.add_one_le_exp (L/(3072*B)); push_cast; linarith)
  have npos : (0:ℝ)<N := by exact_mod_cast (by nlinarith only [banda.1,banda.2] : 0<N)
  have xpos : (0:ℝ)<x := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => by simp [h] at banda) : 0<x)
  have vpos : (0:ℝ)<v := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => by simp [h] at banda) : 0<v)
  have hlog := Real.log_le_log vpos tope
  rw [Real.log_rpow npos,logN] at hlog
  have b := Real.log_lt_log npos (by exact_mod_cast banda.1 : (N:ℝ)<2*((x:ℝ)*v))
  rw [Real.log_mul (by norm_num) (mul_pos xpos vpos).ne',Real.log_mul xpos.ne' vpos.ne',logN] at b
  have fr : L/(3072*B)≤L/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr B0) lpos.le])
  have small := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have lx : L/(3072*B)≤Real.log x := by linarith [esc.1]
  have realle := Real.exp_le_exp.mpr lx
  rw [Real.exp_log xpos] at realle
  exact ⟨inferior, Nat.floor_le_of_le realle⟩
private theorem media_segmento {u : ℕ} {L B : ℝ} (l : 0<L) (b : 0<B)
    (a2 : 2≤umbral L B) (au : umbral L B≤u) :
    ∑ i∈Icc 1 u,(peso (umbral L B) i:ℝ) ≤ (constante*Real.sqrt 3072)*u*Real.sqrt (B/L) := by
  let a := umbral L B
  have c := ArmonicaUmbral.media u a (a2.trans au) a2 (z:=1/2) (by norm_num) (by norm_num)
  rw [min_eq_right au,show (1/2:ℝ)-1=-(1/2) by norm_num] at c
  have flo : Real.exp (L/(3072*B)) < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ell := Real.log_lt_log (Real.exp_pos _) flo
  rw [Real.log_exp] at ell
  have pos : 0<Real.log ((a:ℝ)+1) := (div_pos l (by positivity : 0<3072*B)).trans ell
  have ratio : (Real.log ((a:ℝ)+1))⁻¹ ≤ 3072*(B/L) := by
    rw [←one_div,div_le_iff₀ pos]
    have h := (div_le_iff₀ (by positivity : 0<3072*B)).mp ell.le
    field_simp [l.ne']
    linarith
  have root := Real.sqrt_le_sqrt ratio
  rw [Real.sqrt_inv,Real.sqrt_mul (by norm_num : (0:ℝ)≤3072)] at root
  have posC : 0≤constante := by unfold constante; positivity
  have eq (i : ℕ) : (peso a i:ℝ) = MediaEuler.pesoUmbral (1/2) a i := by
    unfold peso MediaEuler.pesoUmbral; push_cast; rfl
  change ∑ i∈Icc 1 u,(peso a i:ℝ) ≤ _
  simp_rw [eq]
  rw [Real.rpow_neg pos.le,← Real.sqrt_eq_rpow] at c
  calc
    _ ≤ constante*u*(Real.sqrt (Real.log ((a:ℝ)+1)))⁻¹ := c
    _ ≤ constante*u*(Real.sqrt 3072*Real.sqrt (B/L)) :=
      mul_le_mul_of_nonneg_left root (mul_nonneg posC (Nat.cast_nonneg _))
    _ = _ := by ring
theorem borde {A : Finset ℕ} (E : Finset Par) (N H : ℕ) (corte : ℕ→ℕ→ℕ)
    {M L B : ℝ} (lp : 1≤L) (hb : 256≤B) (logL : Real.log L=B) (logN : Real.log N=L)
    (hM : (H:ℝ)≤M) (mN : M=(N:ℝ)^(2/3:ℝ))
    (adm : RProductsDistinct 3 A) (sq : ∀ n∈A,Squarefree n)
    (et : ∀ e∈E,e.1*e.2∈A) (banda : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (t : ∀ e∈E,e.1≤H ∧ e.2≤H) (alto : ∀ e∈E,M/L^40 < max (e.1:ℝ) (e.2:ℝ))
    (com : ∀ e∈E,umbral L B≤corte e.1 e.2) :
    let K := constante * Real.sqrt 3072
    ∑ e∈E,(peso (corte e.1 e.2) e.1:ℝ)*(peso (corte e.1 e.2) e.2:ℝ) ≤
      (3*K*24+3*(K*K)^(2/3:ℝ)*(2:ℝ)^(2/3:ℝ)*480)*M*Real.sqrt (B/L) := by
  apply CoberturaBorde.borde_desde_medias E N H (umbral L B) corte lp hb logL hM mN
    (by unfold constante; positivity) adm sq et banda t alto com
  intro q hq u hu
  obtain ⟨⟨x,v⟩,he,rfl⟩ := mem_image.mp hq
  have b := banda (x,v) he
  have tx := t (x,v) he
  have hh := hM.trans mN.le
  have hx := corte_geometrico lp hb logN logL b ((by exact_mod_cast tx.2 : (v:ℝ)≤H).trans hh)
  have hv := corte_geometrico lp hb logN logL (x:=v) (v:=x) (by simpa [mul_comm] using b)
    ((by exact_mod_cast tx.1 : (x:ℝ)≤H).trans hh)
  have g := geometria b
  apply media_segmento (by linarith) (by linarith) hx.1
  rcases mem_insert.mp hu with rfl | h
  · exact hx.2.trans g.2.2.1
  · obtain rfl := mem_singleton.mp h
    exact hv.2.trans g.2.2.2.1
end Erdos425.AuditoriaTernas.BordeDesdeFactores
end
section
namespace Erdos425.AuditoriaTernas.MarcasInicialesReales
open Finset GrafoBanda CruceExcepciones CoberturaBanda
open scoped Classical
noncomputable section
def transpuesta (E : Aristas) := E.image Prod.swap
def lista (E : Aristas) (y : ℕ) (B K : ℝ) (v : ℕ) :=
  ListasInteriores.lista (U E v) (fun x => (peso y x:ℝ)) (Real.exp (30*B)) K
def bajas (E : Aristas) (y H : ℕ) := E.filter (fun e =>
  e.1≤H ∧ e.2≤H ∧ gradoU E y e.2<8)
def divisibles (E : Aristas) (y H : ℕ) (B K : ℝ) := E.filter (fun e =>
  e.1≤H ∧ e.2≤H ∧ ∃ p∈lista E y B K e.2,p∣e.1)
def orientadas (E : Aristas) (y H : ℕ) (B K : ℝ) := bajas E y H ∪ divisibles E y H B K
def interior (E : Aristas) (y H : ℕ) (B K : ℝ) := orientadas E y H B K ∪
  transpuesta (orientadas (transpuesta E) y H B K)
def borde (E : Aristas) (H : ℕ) := E.filter (fun e => H < max e.1 e.2)
def marcas (E : Aristas) (y H : ℕ) (B K : ℝ) := borde E H ∪ interior E y H B K
theorem peso_unidad (y n : ℕ) : 0≤(peso y n:ℝ) ∧ (peso y n:ℝ)≤1 := by
  constructor
  · exact_mod_cast (show (0:ℚ)≤peso y n by unfold peso; positivity)
  · exact_mod_cast (show peso y n≤1 by unfold peso; apply pow_le_one₀ <;> norm_num)
theorem subaditiva (F E : Aristas) (y : ℕ) : masaDe (F∪E) y ≤ masaDe F y+masaDe E y := by
  have zz : 0 ≤ masaDe (F∩E) y := sum_nonneg (fun e _ => mul_nonneg (peso_unidad _ _).1 (peso_unidad _ _).1)
  unfold masaDe at *; linarith only [zz,sum_union_inter (s₁:=F) (s₂:=E) (f:=PreimagenesEtapa.masa y)]
@[simp] theorem peso_transpuesta (E : Aristas) (y : ℕ) : masaDe (transpuesta E) y=masaDe E y := by
  unfold transpuesta masaDe
  rw [sum_image (fun a _ b _ h => Prod.swap_injective h)]
  apply sum_congr rfl; rintro ⟨a,b⟩ _; exact mul_comm _ _
private theorem por_grado (E : Aristas) (y H : ℕ) (pos : ∀ e∈E,0<e.2) :
    masaDe (bajas E y H) y≤8*H := by
  let D := bajas E y H
  have sub : D⊆E := filter_subset _ _
  have cap (e) (he : e∈D) : e.2∈Icc 1 H := mem_Icc.mpr ⟨pos _ (sub he),(mem_filter.mp he).2.2.1⟩
  have per (v : ℕ) (_ : v∈Icc 1 H) :
      ∑ e∈D.filter (fun e => e.2=v),PreimagenesEtapa.masa y e ≤ 8 := by
    by_cases h : gradoU E y v<8
    · have li := sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun e : ℕ×ℕ => e.2=v) sub)
          (f:=PreimagenesEtapa.masa y) (fun e _ _ => mul_nonneg (peso_unidad _ _).1 (peso_unidad _ _).1)
      change _≤ReferenciasObservadas.carga E y Prod.snd v at li
      rw [ReferenciasObservadas.carga_derecha] at li
      have r := mul_le_mul_of_nonneg_left h.le (peso_unidad y v).1
      linarith only [li,r,(peso_unidad y v).2]
    · have emp : D.filter (fun e => e.2=v)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro e he
        obtain ⟨hd,eq⟩ := mem_filter.mp he
        exact h (eq ▸ (mem_filter.mp hd).2.2.2)
      simp [emp]
  have s := sum_le_sum per
  rw [sum_fiberwise_of_maps_to cap] at s
  simpa [D,masaDe,mul_comm] using s
def unitario (H N : ℕ) (B L K : ℝ) := 12*H*(L/(45*B)+K^2/(90*B))+
  3*((nivel H:ℝ)+1)*(64*(N:ℝ)^2/(⌊Real.exp (30*B)⌋₊:ℝ)*(K^2/(90*B))^2)^(1/3:ℝ)
private theorem por_lado {A : Finset ℕ} (adm : RProductsDistinct 3 A) (sq : ∀ m∈A,Squarefree m)
    (E : Aristas) (N y H : ℕ) (et : ∀ e∈E,e.1*e.2∈A)
    (band : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    {L B K : ℝ} (hb : 0<B) (hl : 0<L) (hk : 2*L≤K)
    (tam : ∀ e∈E,Real.log e.1≤2*L/3) : masaDe (orientadas E y H B K) y≤8*H+unitario H N B L K := by
  let D := divisibles E y H B K
  have sub : D⊆E := filter_subset _ _
  have pos (e) (he : e∈E) : 0<e.1 ∧ 0<e.2 := by
    have h := (band e he).1; have n : 0<e.1*e.2 := by omega
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul n.ne'),Nat.pos_of_ne_zero (right_ne_zero_of_mul n.ne')⟩
  have h := GrupoInterior.coste_del_grupo D N H adm sq (fun e he => et _ (sub he))
    (fun e he => band _ (sub he)) (fun e he => ⟨(mem_filter.mp he).2.1,(mem_filter.mp he).2.2.1⟩)
    (U E) (fun x => (peso y x:ℝ)) (PreimagenesEtapa.masa y) (fun e _ =>
      (mul_le_mul (peso_unidad y e.1).2 (peso_unidad y e.2).2 (peso_unidad y e.2).1 (by norm_num)).trans_eq (one_mul _))
    hb hl.le (by linarith) hk (fun e he => tam e (sub he)) (fun v _ x _ => (peso_unidad y x).1)
    (fun v _ x hx => (pos (x,v) (mem_U.mp hx)).1) (fun v _ x hx => tam (x,v) (mem_U.mp hx))
    (fun e he => (mem_filter.mp he).2.2.2)
  exact (subaditiva _ _ y).trans (add_le_add (por_grado E y H (fun e he => (pos e he).2)) h)
theorem coste_interior {A : Finset ℕ} (adm : RProductsDistinct 3 A) (sq : ∀ m∈A,Squarefree m)
    (E : Aristas) (N y H : ℕ) (et : ∀ e∈E,e.1*e.2∈A)
    (band : ∀ e∈E,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    {L B K : ℝ} (hb : 0<B) (hl : 0<L) (hk : 2*L≤K)
    (tam : ∀ e∈E,Real.log e.1≤2*L/3 ∧ Real.log e.2≤2*L/3) :
    masaDe (interior E y H B K) y≤16*H+2*unitario H N B L K := by
  have r := por_lado adm sq E N y H et band hb hl hk (fun e he => (tam _ he).1)
  have t := por_lado adm sq (transpuesta E) N y H (by
    intro e he; change e∈E.image Prod.swap at he; obtain ⟨a,ha,rfl⟩ := mem_image.mp he; simpa [mul_comm] using et a ha) (by
    intro e he; change e∈E.image Prod.swap at he; obtain ⟨a,ha,rfl⟩ := mem_image.mp he; simpa [mul_comm] using band a ha)
    hb hl hk (by intro e he; change e∈E.image Prod.swap at he; obtain ⟨a,ha,rfl⟩ := mem_image.mp he; exact (tam a ha).2)
  have z := subaditiva (orientadas E y H B K) (transpuesta (orientadas (transpuesta E) y H B K)) y
  rw [peso_transpuesta] at z
  unfold interior; linarith only [r,t,z]
@[simp] theorem mem_transpuesta {E : Aristas} {u v : ℕ} : (u,v)∈transpuesta E ↔ (v,u)∈E := by
  constructor
  · intro h; obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
    have e : (b,a)=(u,v) := eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact hab
  · intro h; exact mem_image.mpr ⟨(v,u),h,rfl⟩
@[simp] theorem vecinos_transpuestos (E : Aristas) (u : ℕ) : U (transpuesta E) u=V E u := by
  ext v; rw [mem_U,mem_transpuesta,mem_V]
theorem superviviente {E : Aristas} {y H u v : ℕ} {B K : ℝ} (hk : 0<K)
    (pos : ∀ e∈E,0<e.1 ∧ 0<e.2) (eE : (u,v)∈E) (vive : (u,v)∉marcas E y H B K) :
    (u≤H ∧ v≤H) ∧ (8≤gradoU E y v ∧ 8≤gradoV E y u) ∧
    ∀ p∈PesoCociente.mayores (DescensoGrafo.nivel (30*B)) (u*v),
      (p∣u → masaDiv (U E v) y p≤gradoU E y v/K) ∧ (p∣v → masaDiv (V E u) y p≤gradoV E y u/K) := by
  have nb : ¬H < max u v := fun h => vive (mem_union_left _ (mem_filter.mpr ⟨eE,h⟩))
  have both := max_le_iff.mp (le_of_not_gt nb)
  have dir : (u,v)∉orientadas E y H B K := fun h => vive (mem_union_right _ (mem_union_left _ h))
  have rev : (v,u)∉orientadas (transpuesta E) y H B K := fun h =>
    vive (mem_union_right _ (mem_union_right _ (mem_transpuesta.mpr h)))
  have one {E' : Aristas} {a b : ℕ} (e : (a,b)∈E') (hh : a≤H ∧ b≤H)
      (alive : (a,b)∉orientadas E' y H B K) :
      8≤gradoU E' y b ∧ ∀ p∈lista E' y B K b,¬p∣a := by
    refine ⟨le_of_not_gt (fun low => alive (mem_union_left _ (mem_filter.mpr ⟨e,hh.1,hh.2,low⟩))),?_⟩
    intro p listed dv; exact alive (mem_union_right _ (mem_filter.mpr ⟨e,hh.1,hh.2,p,listed,dv⟩))
  have a := one eE both dir
  have b := one (mem_transpuesta.mpr eE) ⟨both.2,both.1⟩ rev
  have eq : gradoU (transpuesta E) y u=gradoV E y u := by simp [gradoU,gradoV]
  refine ⟨both,⟨a.1,eq ▸ b.1⟩,?_⟩
  intro p hp
  have pr := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have z : Real.exp (30*B)<p := Nat.lt_of_floor_lt (mem_filter.mp hp).2
  constructor
  · intro dv
    exact ListasInteriores.fuera_de_lista (fun _ _ => (peso_unidad _ _).1) (fun _ hx => (pos _ (mem_U.mp hx)).1)
      hk pr z (fun h => a.2 _ h dv)
  · intro dv
    have h : p∉ListasInteriores.lista (V E u) (fun x => (peso y x:ℝ)) (Real.exp (30*B)) K := by
      intro h; apply b.2 p _ dv; simpa [lista] using h
    exact ListasInteriores.fuera_de_lista (fun _ _ => (peso_unidad _ _).1) (fun _ hx => (pos _ (mem_V.mp hx)).2) hk pr z h
end
end Erdos425.AuditoriaTernas.MarcasInicialesReales
end
section
namespace Erdos425.AuditoriaTernas.BordeDeLista
open Finset CruceExcepciones PrimerCorteDeLista AltasDesdeLaLista MarcasInicialesReales
open scoped Classical
noncomputable section
structure Datos (A : Finset ℕ) (E : Aristas) (N y : ℕ) (L : ℝ) : Prop where
  etiquetas : ∀ e∈E,e.1*e.2∈A
  topes : ∀ e∈E,(e.1:ℝ)≤Real.exp (2*L/3) ∧ (e.2:ℝ)≤Real.exp (2*L/3)
  corte : ∀ e∈E,Real.exp (2*L/3)/L^40 < max (e.1:ℝ) (e.2:ℝ) →
    BordeDesdeFactores.umbral L (Real.log L)≤y
theorem adaptativo (G : Finset ℕ) (N : ℕ) {t L : ℝ} (j : ℕ)
    (eqN : Real.exp L=N) (lp : 0<L) (largo : 2048≤Real.log L)
    (bt : Real.sqrt L≤t) (tp : t≤L/3) (dj : (2:ℝ)^j≤256*Real.log L) (bot : 4≤j)
    (sq : ∀ m∈G,Squarefree m) (band : ∀ m∈G,m≤N)
    (pr : ∀ m∈G,1 < m ∧ L/3<Real.log (grande m)) :
    let A := grupo G (Real.exp (2*L/3)) t j
    Datos G (TrasladosDelGrupo.adaptativo A grande (y t j)) N (y t j) L := by
  dsimp only
  let M := Real.exp (2*L/3)
  let A := grupo G M t j
  let Y := y t j
  let E := TrasladosDelGrupo.adaptativo A grande Y
  let B := Real.log L
  have bs (m : ℕ) (h : m∈A) := sq _ (mem_filter.mp h).1
  have t0 : 0≤t := (Real.sqrt_nonneg L).trans bt
  have dp : 0<(2:ℝ)^j := by positivity
  have low : t/(2:ℝ)^j≤L/3 := (div_le_self t0 (one_le_pow₀ (by norm_num))).trans tp
  have params (m : ℕ) (h : m∈A) : (grande m).Prime ∧ Y<grande m := by
    obtain ⟨n,gt⟩ := pr _ (mem_filter.mp h).1
    have pp := grande_primo n
    have pos : 0<(grande m:ℝ) := by exact_mod_cast pp.pos
    refine ⟨pp,?_⟩; by_contra! bad
    have less : (grande m:ℝ)≤Y := by exact_mod_cast bad
    have u := less.trans (Nat.floor_le (Real.exp_pos _).le)
    have logu := Real.log_le_log pos u
    rw [Real.log_exp] at logu
    linarith
  have sc (m : ℕ) (h : m∈A) : M*Real.exp (-2*t)≤grande m ∧ (grande m:ℝ)≤M*Real.exp (-t) :=
    ⟨(mem_filter.mp h).2.1.le,(mem_filter.mp h).2.2.1⟩
  have co (m : ℕ) (h : m∈A) : (MediaGirada.parte Y (m/grande m):ℝ)≤Real.exp (t/2) :=
    (mem_filter.mp h).2.2.2.2.1
  have info (e : ℕ×ℕ) (he : e∈E) :
      e.1*e.2∈G ∧ (0<(e.1:ℝ) ∧ 0<(e.2:ℝ)) ∧ Real.log e.1+Real.log e.2≤L ∧
      (2*L/3-2*t≤Real.log e.1 ∧ Real.log e.1≤2*L/3-t/2) ∧ L/3≤Real.log e.1 := by
    have f := CortesAdaptativos.factores bs params he
    have g := CortesAdaptativos.geometria bs params (Real.exp_pos _).le sc co he
    have lab := (mem_filter.mp f.1).1
    have sn := (sq _ lab).ne_zero
    have posU : 0<(e.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (left_ne_zero_of_mul sn)
    have posV : 0<(e.2:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul sn)
    have nmax : (e.1:ℝ)*e.2≤Real.exp L := by rw [eqN]; exact_mod_cast band _ lab
    have mlog := Real.log_le_log (mul_pos posU posV) nmax
    rw [Real.log_mul posU.ne' posV.ne',Real.log_exp] at mlog
    have refl := (pr _ lab).2
    have pdiv := ((TrasladosDelGrupo.mem_adaptativo bs).mp he)
    obtain ⟨m,hm,em,dv,_⟩ := pdiv
    subst m
    have pl : (grande (e.1*e.2):ℝ)≤e.1 := by exact_mod_cast Nat.le_of_dvd (by exact_mod_cast posU) dv
    have gt := Real.log_le_log (by exact_mod_cast (params _ hm).1.pos) pl
    change Real.exp (2*L/3)*Real.exp (-2*t)≤(e.1:ℝ) ∧ (e.1:ℝ)≤Real.exp (2*L/3)*Real.exp (-t/2) at g
    rw [←Real.exp_add,←Real.exp_add] at g
    have a := Real.log_le_log (Real.exp_pos _) g.1
    have b := Real.log_le_log posU g.2
    rw [Real.log_exp] at a b
    exact ⟨lab,⟨posU,posV⟩,mlog,⟨by linarith,by linarith⟩,refl.le.trans gt⟩
  refine ⟨fun e he => (info e he).1,?_,?_⟩
  · intro e he
    obtain ⟨_,⟨u,v⟩,sum,⟨_,high⟩,low⟩ := info e he
    constructor
    · exact ((Real.exp_log u).symm.le.trans (Real.exp_le_exp.mpr (by linarith)))
    · exact ((Real.exp_log v).symm.le.trans (Real.exp_le_exp.mpr (by linarith)))
  · intro e he edge
    obtain ⟨_,⟨u,v⟩,sum,⟨lower,upper⟩,_⟩ := info e he
    have eq : Real.exp (2*L/3)/L^40=Real.exp (2*L/3-40*B) := by
      rw [Real.exp_sub,show 40*B=B*40 by ring,Real.exp_mul]; dsimp [B]; rw [Real.exp_log lp]; norm_num
    rw [eq,lt_max_iff] at edge
    have h (x : ℝ) (xp : 0<x) (cut : Real.exp (2*L/3-40*B)<x) : 2*L/3-40*B<Real.log x := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) cut
    have z := BordeInicial.escala_grande lp (by linarith : 256≤Real.log L)
    have depth := BordeInicial.escala_adaptativa (L:=L) (B:=B) (a:=Real.log e.1) (b:=Real.log e.2)
      (r:=Real.log e.1) (t:=t) (J:=(2:ℝ)^j) (ell:=t/(2:ℝ)^j) (by dsimp [B]; linarith)
      z.1 (z.2.1.trans bt) upper sum le_rfl (by linarith) dp dj rfl
      (edge.imp (h _ u) (h _ v))
    exact Nat.floor_mono (Real.exp_le_exp.mpr depth.2.2)
theorem equilibrado (G : Finset ℕ) (N : ℕ) {L : ℝ} (eqN : Real.exp L=N) (lp : 0<L)
    (large : 2048≤Real.log L) (sq : ∀ m∈G,Squarefree m) :
    Datos G (TrasladosDelGrupo.equilibrado G N) N (2*N) L := by
  have bounds (e : ℕ×ℕ) (he : e∈TrasladosDelGrupo.equilibrado G N) := (TrasladosDelGrupo.mem_equilibrado sq).mp he
  have m3 : (Real.exp (2*L/3))^3=(N:ℝ)^2 := by
    rw [←Real.exp_nat_mul,←eqN,←Real.exp_nat_mul]; congr 1; push_cast; ring
  have low (u : ℕ) (pow : u^3≤N^2) : (u:ℝ)≤Real.exp (2*L/3) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (Real.exp_pos _).le
    rw [m3]; exact_mod_cast pow
  refine ⟨fun e he => (bounds e he).1,fun e he => ⟨low _ (bounds e he).2.1,low _ (bounds e he).2.2⟩,?_⟩
  intro _ _ _
  have div : L/(3072*Real.log L)≤L := div_le_self lp.le (by linarith)
  have bot : (BordeDesdeFactores.umbral L (Real.log L):ℝ)≤N :=
    (Nat.floor_le (Real.exp_pos _).le).trans ((Real.exp_le_exp.mpr div).trans_eq eqN)
  exact (by exact_mod_cast bot : BordeDesdeFactores.umbral L (Real.log L)≤N).trans (by omega)
def coef := let K := BordeDesdeFactores.constante*Real.sqrt 3072
  3*K*24+3*(K*K)^(2/3:ℝ)*(2:ℝ)^(2/3:ℝ)*480
theorem coste {G : Finset ℕ} {E : Aristas} {N y : ℕ} {L : ℝ} (lp : 1≤L)
    (large : 256≤Real.log L) (logN : Real.log N=L) (h : Datos G E N y L)
    (adm : RProductsDistinct 3 G) (sq : ∀ m∈G,Squarefree m) (band : ∀ m∈G,N<2*m ∧ m≤N) :
    let M := (N:ℝ)^(2/3:ℝ)
    masaDe (borde E ⌊M/L^40⌋₊) y ≤ coef*M*Real.sqrt (Real.log L/L) := by
  dsimp only
  let M := (N:ℝ)^(2/3:ℝ)
  have nn : 0<(N:ℝ) := by
    by_contra! bad; have z : N=0 := by exact_mod_cast (le_antisymm bad (Nat.cast_nonneg N))
    simp [z] at logN; linarith
  have id : Real.exp (2*L/3)=M := by dsimp [M]; rw [Real.rpow_def_of_pos nn,logN]; congr 1; ring
  let F := borde E ⌊M/L^40⌋₊
  have sub : F⊆E := filter_subset _ _
  have edge (e : ℕ×ℕ) (he : e∈F) : M/L^40 < max (e.1:ℝ) (e.2:ℝ) := by
    have z := Nat.lt_of_floor_lt (mem_filter.mp he).2
    exact_mod_cast z
  apply BordeDesdeFactores.borde F N ⌊M⌋₊ (fun _ _ => y) lp large rfl logN (Nat.floor_le (by dsimp [M]; positivity)) rfl
    adm sq (fun e he => h.etiquetas _ (sub he)) (fun e he => band _ (h.etiquetas _ (sub he)))
    (fun e he => ⟨Nat.le_floor ((h.topes _ (sub he)).1.trans_eq id),Nat.le_floor ((h.topes _ (sub he)).2.trans_eq id)⟩)
    edge (fun e he => h.corte _ (sub he) (id.symm ▸ edge e he))
end
end Erdos425.AuditoriaTernas.BordeDeLista
end
section
namespace Erdos425.AuditoriaTernas.ArranqueDesdeLaLista
open Finset CruceExcepciones PrimerCorteDeLista AltasDesdeLaLista BordeDeLista MarcasInicialesReales
open scoped Classical
noncomputable section
def indices (K J : ℕ) := insert none ((range (K+1) ×ˢ Icc 4 J).image some)
def escala (L : ℝ) (K i : ℕ) := (2:ℝ)^(K-i)*Real.sqrt L
def grafo (A : Finset ℕ) (N K : ℕ) : Option (ℕ×ℕ)→Aristas
  | none => TrasladosDelGrupo.equilibrado (equilibradas (banda A N) (Real.log N)) N
  | some (i,j) => let L := Real.log (N:ℝ)
                   let t := escala L K i
                   TrasladosDelGrupo.adaptativo (grupo (grandes (banda A N) L) (Real.exp (2*L/3)) t j) grande (y t j)
def corte (N K : ℕ) : Option (ℕ×ℕ)→ℕ
  | none => 2*N
  | some (i,j) => y (escala (Real.log N) K i) j
def umbral := max 2048 (max (900*(9*10240+18*24576)) (7200*1024*(64*720)*coef))
private theorem absorbe_borde {B L : ℝ} (lp : 0<L) (logL : Real.log L=B)
    (hb : 1≤B) (h : 7200*1024*(64*720)*coef≤B) :
    (2*1024*(1+B)^2*coef*Real.sqrt (B/L))*(30*B)^2≤1 := by
  have bp : 0<B := by linarith
  have cn : 0≤coef := by unfold coef BordeDesdeFactores.constante; positivity
  have sB : Real.sqrt B≤B := (Real.sqrt_le_iff.mpr ⟨bp.le,by nlinarith [mul_nonneg bp.le (sub_nonneg.mpr hb)]⟩)
  have x : Real.sqrt L=Real.exp (B/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos lp,logL]; congr 1; ring
  have z := Real.pow_div_factorial_le_exp (B/2) (by positivity) 6
  norm_num [Nat.factorial] at z
  have a := mul_le_mul_of_nonneg_right h (show 0≤ B^5 by positivity)
  have upper : 2*1024*(1+B)^2*coef*Real.sqrt B*(30*B)^2 ≤ 7200*1024*coef*B^5 := by
    calc
      _ ≤ 2*1024*(2*B)^2*coef*B*(30*B)^2 := by gcongr <;> linarith
      _ = _ := by ring
  rw [Real.sqrt_div bp.le,x]
  have pos := Real.exp_pos (B/2)
  field_simp
  nlinarith only [a,upper,z]
theorem datos (A : Finset ℕ) (N K J : ℕ) (np : 0<N) (lp : 3≤Real.log N)
    (larga : 2048≤Real.log (Real.log N)) (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J<256*Real.log (Real.log N)) :
    ∀ g∈indices K J,Datos (banda A N) (grafo A N K g) N (corte N K g) (Real.log N) := by
  let L := Real.log (N:ℝ)
  let B := banda A N
  have ll : 0<L := by dsimp [L]; linarith
  have eqN : Real.exp L=N := Real.exp_log (by exact_mod_cast np)
  have sq (m : ℕ) (hm : m∈B) := (mem_filter.mp hm).2.1
  intro g hg
  cases g with
  | none =>
    have sub : equilibradas B L⊆B := filter_subset _ _
    have h := equilibrado (equilibradas B L) N eqN ll larga (fun m hm => sq _ (sub hm))
    exact ⟨fun e he => sub (h.etiquetas e he),h.topes,h.corte⟩
  | some g =>
    obtain ⟨i,j⟩ := g
    have mem : (i,j)∈range (K+1) ×ˢ Icc 4 J := by simpa [indices] using hg
    have jl := mem_Icc.mp (mem_product.mp mem).2
    have t1 : Real.sqrt L≤escala L K i := le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))
    have t2 : escala L K i≤L/3 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le K i)) (Real.sqrt_nonneg _)).trans kt
    have jd := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) jl.2).trans jt.le
    have sub : grandes B L⊆B := filter_subset _ _
    have h := adaptativo (grandes B L) N j eqN ll larga t1 t2 jd jl.1
      (fun m hm => sq _ (sub hm)) (fun m hm => (mem_filter.mp (sub hm)).2.2.2)
      (fun m hm => (mem_filter.mp hm).2)
    exact ⟨fun e he => sub (h.etiquetas e he),h.topes,h.corte⟩
theorem presupuesto (A : Finset ℕ) (adm : RProductsDistinct 3 A) (N K J : ℕ) (np : 0<N)
    (lp : 3≤Real.log N) (grande : umbral≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J<256*Real.log (Real.log N)) :
    let L := Real.log (N:ℝ)
    let B := Real.log L
    let M := (N:ℝ)^(2/3:ℝ)
    let H := ⌊M/L^40⌋₊
    let k : ℝ := ⌈2*L⌉₊
    ∑ g∈indices K J,masaDe (marcas (grafo A N K g) (corte N K g) H B k) (corte N K g) ≤ M/(30*B)^2 := by
  dsimp only
  let L := Real.log (N:ℝ)
  let B := Real.log L
  let M := (N:ℝ)^(2/3:ℝ)
  let H := ⌊M/L^40⌋₊
  let k : ℝ := ⌈2*L⌉₊
  let G := indices K J
  let E := grafo A N K
  let Y := corte N K
  let I := fun g => masaDe (interior (E g) (Y g) H B k) (Y g)
  let D := fun g => masaDe (borde (E g) H) (Y g)
  have lp3 : 3≤L := lp
  have ll : 0<L := by linarith
  have large : 2048≤B := (le_max_left ..).trans grande
  have coef1 : 900*(9*10240+18*24576:ℝ)≤B := ((le_max_left ..).trans (le_max_right ..)).trans grande
  have coef2 : 7200*1024*(64*720)*coef≤B := ((le_max_right ..).trans (le_max_right ..)).trans grande
  have scales := BordeInicial.escala_grande ll (by linarith : 256≤B)
  have sq (m : ℕ) (hm : m∈banda A N) := (mem_filter.mp hm).2.1
  have bb (m : ℕ) (hm : m∈banda A N) := (mem_filter.mp hm).2.2
  have inj : RProductsDistinct 3 (banda A N) := fun _ _ ha hb => adm (ha.trans (filter_subset _ _)) (hb.trans (filter_subset _ _))
  have np' : 0<(N:ℝ) := by exact_mod_cast np
  have mp : 0≤M := by dsimp [M]; positivity
  have hK : 2*L≤k := Nat.le_ceil _
  have kmax : k≤3*L := (Nat.ceil_lt_add_one (by positivity : 0≤2*L)).le.trans (by linarith)
  have hx : (H:ℝ)≤M/L^40 := Nat.floor_le (by positivity)
  have m3 : M^3=(N:ℝ)^2 := by dsimp [M]; rw [←Real.rpow_mul_natCast np'.le]; norm_num
  have hN : H≤N := by
    have n1 : 1≤(N:ℝ) := by exact_mod_cast np
    have h : M≤(N:ℝ) := (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (2/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
    exact_mod_cast hx.trans ((div_le_self mp (one_le_pow₀ (by linarith))).trans h)
  have idx (p : ℕ×ℕ) (hp : some p∈G) :
      (2:ℝ)^p.1*Real.sqrt L≤L ∧ (2:ℝ)^p.2<256*B := by
    have mem : p∈range (K+1) ×ˢ Icc 4 J := by simpa [G,indices] using hp
    have i := mem_range.mp (mem_product.mp mem).1
    exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : p.1≤K)) (Real.sqrt_nonneg _)).trans
      (kt.trans (by linarith : L/3≤L)), (pow_le_pow_right₀ (by norm_num) (mem_Icc.mp (mem_product.mp mem).2).2).trans_lt jt⟩
  have obs := datos A N K J np lp large kt jt
  have interior_le (g) (hg : g∈G) : I g≤16*H+2*unitario H N B L k := by
    let z := obs g hg
    apply coste_interior inj sq _ N _ _ z.etiquetas (fun e he => bb _ (z.etiquetas _ he)) (by linarith) ll hK
    intro e he
    have caps := z.topes e he
    have nz := (sq _ (z.etiquetas e he)).ne_zero
    have up : 0<(e.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (left_ne_zero_of_mul nz)
    have vp : 0<(e.2:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul nz)
    exact ⟨(Real.log_le_log up caps.1).trans_eq (Real.log_exp _),(Real.log_le_log vp caps.2).trans_eq (Real.log_exp _)⟩
  have sint := FamiliaInterior.suma_banda G N H I (by linarith : 2≤L) (by linarith : 1≤B) rfl rfl hN mp m3 hx hK idx interior_le
  have halfI : 2*(∑ g∈G,I g)≤M/(30*B)^2 := by
    apply PresupuestoInicial.desde_las_marcas (C:=0) (A:=10240) (H:=24576) (by linarith) (by linarith)
      (by linarith : 1≤k) kmax mp (by norm_num) (by norm_num) scales.2.2 (by simpa only [zero_add] using coef1)
    linarith only [sint]
  have count := FamiliaInterior.numero_grupos G (by linarith : 1≤B) (by linarith : 1≤L) rfl idx
  have each (g) (hg : g∈G) : D g≤coef*M*Real.sqrt (B/L) :=
    coste (by linarith) (by linarith) rfl (obs g hg) inj sq bb
  have border := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at border
  have cn : 0≤coef := by unfold coef BordeDesdeFactores.constante; positivity
  have d := border.trans (mul_le_mul_of_nonneg_right count (by positivity))
  have scalar := absorbe_borde ll rfl (by linarith : 1≤B) coef2
  have halfD : 2*(∑ g∈G,D g)≤M/(30*B)^2 := by
    apply (le_div_iff₀ (by positivity : 0<(30*B)^2)).mpr
    have a := mul_le_mul_of_nonneg_right d (show 0≤2*(30*B)^2 by positivity)
    have c := mul_le_mul_of_nonneg_right scalar mp
    linarith only [a,c]
  have union := sum_le_sum (s:=G) (fun g _ => subaditiva (borde (E g) H) (interior (E g) (Y g) H B k) (Y g))
  change (∑ g∈G,masaDe (marcas (E g) (Y g) H B k) (Y g))≤∑ g∈G,(D g+I g) at union
  rw [sum_add_distrib] at union
  change (∑ g∈G,masaDe (marcas (E g) (Y g) H B k) (Y g))≤_
  linarith only [union,halfI,halfD]
end
end Erdos425.AuditoriaTernas.ArranqueDesdeLaLista
end
section
namespace Erdos425.AuditoriaTernas.MasaAbundante
open Finset CruceExcepciones AltasAgregadas CortesAdaptativos MomentosMarcados ReferenciasObservadas
noncomputable section
def recargo (X : ℝ) := Real.exp 1*((3*Real.exp 1)*X)^(1/4:ℝ)
def perdida (X : ℝ) (k : ℕ) := recargo X/(2:ℝ)^(k/2+1)
def ricas (C : Aristas) (Y k : ℕ) := C.filter (fun e => k < (PesoCociente.hasta Y (e.1*e.2)).card)
private theorem interseccion (E C F : Aristas) (y N : ℕ) (a m : Marca) {P Z r b : ℝ}
    (pn : 0≤P) (zn : 0≤Z) (rn : 0≤r) (bn : 0≤b)
    (sub : C⊆E) (banda : ∀ e∈C,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (gu : ∀ e∈C,0 < GrafoBanda.gradoU E y e.2) (gv : ∀ e∈C,0 < GrafoBanda.gradoV E y e.1)
    (fc : F⊆C) (ca : ∀ e∈F,pasa a e) (cm : ∀ e∈F,pasa m e) (cp : caminosDe E C y ≤ P)
    (cr : productoMarcado E y a ≤ Z*r)
    (cb : productoMarcado E y m ≤ Z*b) :
    masaDe F y ≤ factor P Z N*r^(1/6:ℝ)*b^(1/6:ℝ) := by
  have id : seleccion F a m=F := filter_eq_self.mpr (fun e he => ⟨ca e he,cm e he⟩)
  have h := caminos_compartidos E F N y a m (fc.trans sub) (fun e he => banda e (fc he))
    (fun e he => gu e (fc he)) (fun e he => gv e (fc he))
  dsimp only at h
  rw [id] at h
  have d : ((claves F a m).card:ℝ)≤4 := by exact_mod_cast numero_clases F a m
  have ns := (pow_le_pow_left₀ (Nat.cast_nonneg _) d 2).trans_eq (by norm_num : (4:ℝ)^2=16)
  have nn (e : PreimagenesEtapa.Arista) : 0≤GrafoBanda.gradoU E y e.2*GrafoBanda.gradoV E y e.1 := by
    unfold GrafoBanda.gradoU GrafoBanda.gradoV peso; positivity
  have path : caminosDe E F y≤P := (sum_le_sum_of_subset_of_nonneg fc (fun e _ _ => nn e)).trans cp
  have marked (v : Marca) : 0≤productoMarcado E y v := by
    apply le_trans _ (le_max_left ..)
    apply mul_nonneg <;> apply sum_nonneg <;> intro x _ <;> exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have base (p : ℝ) (cap : min (productoMarcado E y a) (productoMarcado E y m)≤Z*p) :
      (masaDe F y)^3≤(factor P Z N)^3*p := by
    apply h.trans
    rw [factor,←Real.rpow_mul_natCast (by positivity : 0≤16*P*N*Z)]; norm_num
    calc
      _ ≤ (16*P)*(N*(Z*p)) := mul_le_mul (mul_le_mul ns path (sum_nonneg (fun e _ => nn e)) (by norm_num))
        (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg N)) (mul_nonneg (Nat.cast_nonneg _) (le_min (marked _) (marked _))) (by positivity)
      _ = _ := by ring
  exact SumaExcepciones.dos_cotas (sum_nonneg (fun e _ => by unfold PreimagenesEtapa.masa peso; positivity))
    (by unfold factor; positivity) rn bn (base r ((min_le_left ..).trans cr)) (base b ((min_le_right ..).trans cb))
theorem cota (E C : Aristas) (y N Y k : ℕ) (a : Marca) {P Z r b : ℝ}
    (pn : 0≤P) (zn : 0≤Z) (rn : 0≤r) (bn : 0≤b)
    (sub : C⊆E) (banda : ∀ e∈C,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (gu : ∀ e∈C,0 < GrafoBanda.gradoU E y e.2) (gv : ∀ e∈C,0 < GrafoBanda.gradoV E y e.1)
    (ca : ∀ e∈C,pasa a e) (cp : caminosDe E C y ≤ P)
    (cr : productoMarcado E y a ≤ Z*r)
    (cb : productoMarcado E y (abundantes E Y k) ≤ Z*b) :
    masaDe (ricas C Y k) y ≤ factor P Z N*r^(1/6:ℝ)*b^(1/6:ℝ) := by
  have fc : ricas C Y k⊆C := filter_subset _ _
  apply interseccion E C _ y N a (abundantes E Y k) pn zn rn bn sub banda gu gv fc
    (fun e he => ca e (fc he)) _ cp cr cb
  intro e he
  have ne : e.1*e.2≠0 := by have h := (banda e (fc he)).1; omega
  exact cubre_abundantes E (sub (fc he)) ne (mem_filter.mp he).2
def seleccionEtapa (todas : Bool) (C : Aristas) (Y k : ℕ) := if todas then C else ricas C Y k
def fraccion (todas : Bool) (X : ℝ) (k : ℕ) := if todas then 1 else perdida X k
theorem etapa (todas : Bool) (E C : Aristas) (y N Y k : ℕ) (a : Marca) {P Z r b : ℝ}
    (pn : 0≤P) (zn : 0≤Z) (rn : 0≤r) (bn : 0≤b)
    (sub : C⊆E) (banda : ∀ e∈C,N<2*(e.1*e.2) ∧ e.1*e.2≤N)
    (gu : ∀ e∈C,0 < GrafoBanda.gradoU E y e.2) (gv : ∀ e∈C,0 < GrafoBanda.gradoV E y e.1)
    (ca : ∀ e∈C,pasa a e) (cp : caminosDe E C y ≤ P)
    (cr : productoMarcado E y a ≤ Z*r)
    (ct : total E y Prod.snd*total E y Prod.fst ≤ Z) (cb : productoMarcado E y (abundantes E Y k) ≤ Z*b) :
    masaDe (seleccionEtapa todas C Y k) y ≤ factor P Z N*r^(1/6:ℝ)*(if todas then 1 else b)^(1/6:ℝ) := by
  cases todas
  · exact cota E C y N Y k a pn zn rn bn sub banda gu gv ca cp cr cb
  · let full := AltasDeLista.todos E
    have eq : productoMarcado E y full=total E y Prod.snd*total E y Prod.fst := by
      simp [full,AltasDeLista.todos,productoMarcado,marcado,total]
    exact interseccion E C C y N a full pn zn rn (by norm_num : (0:ℝ)≤1)
      sub banda gu gv Subset.rfl ca (fun e he => Or.inl (mem_image_of_mem _ (sub he))) cp cr (by simpa [eq] using ct)
theorem producto_mixto (E : Aristas) (y Y k : ℕ) {T S d : ℝ}
    (t0 : total E y Prod.snd≤T) (s0 : total E y Prod.fst≤S) (dn : 0≤d)
    (ti : ponderado E y Prod.snd (MediaEuler.pesoUmbral 2 Y) ≤T*d)
    (si : ponderado E y Prod.fst (MediaEuler.pesoUmbral 2 Y) ≤S*d) :
    productoMarcado E y (abundantes E Y k) ≤ (T*S)*(d/(2:ℝ)^(k/2+1)) := by
  have tn (v : PreimagenesEtapa.Arista→ℕ) : 0≤total E y v := sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have pos : 0≤ponderado E y Prod.fst (MediaEuler.pesoUmbral 2 Y) :=
    sum_nonneg (fun x _ => mul_nonneg (pow_nonneg (by norm_num) _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  apply (abundancia_mixta E y Y k).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact max_le ((mul_le_mul t0 si pos ((tn _).trans t0)).trans_eq (by ring))
    ((mul_le_mul ti s0 (tn _) (mul_nonneg ((tn _).trans t0) dn)).trans_eq (by ring))
theorem euler {Y : ℕ} {X : ℝ} (hy : 2≤Y) (hx : 1≤X) (h : Real.log Y≤X) :
    (ProductoEuler.producto Y)^(1/4:ℝ)≤((3*Real.exp 1)*X)^(1/4:ℝ) := by
  apply Real.rpow_le_rpow _ _ (by norm_num)
  · apply prod_nonneg; intro p hp
    have hp' : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp').le)
  · apply (ProductoEuler.techo _ hy).trans
    nlinarith [mul_le_mul_of_nonneg_left (show 1+2*Real.log Y≤3*X by linarith) (Real.exp_pos 1).le]
end
end Erdos425.AuditoriaTernas.MasaAbundante
end
section
namespace Erdos425.AuditoriaTernas.VentanasAbundantes
open Finset CortesAdaptativos MediaGirada MomentosMarcados MasaAbundante MomentosDeAltas
noncomputable section
theorem izquierdo {A : Finset ℕ} {P : ℕ→ℕ} {y Y : ℕ} {M t L a X : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0<M) (lp : 0<L) (gr : ∀ m∈A,L/3 ≤ Real.log (P m))
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (hy : 2≤y) (ht : 1≤t) (ha : 1≤a) (logy : Real.log y ≤ a)
    (hY : 2≤Y) (Yy : Y≤y) (hx : 1≤X) (logY : Real.log Y≤X) :
    ponderado (TrasladosDelGrupo.adaptativo A P y) y Prod.fst (MediaEuler.pesoUmbral 2 Y) ≤
      cI*(t/L)*a^(1/4:ℝ)*recargo X := by
  let S := (TrasladosDelGrupo.adaptativo A P y).image Prod.fst
  have m := momento_izquierdo_mixto sq pr mp (div_pos lp (by norm_num : (0:ℝ)<3)) gr escala corte Yy
    (by norm_num : (0:ℝ)≤1/4) S Subset.rfl
  have lp2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have win : 2+max 0 (3*t/2)/Real.log 2 ≤ (2+3/2/Real.log 2)*t := by
    rw [max_eq_right (by linarith)]; field_simp; nlinarith [mul_le_mul_of_nonneg_left ht lp2.le]
  have pn : 0 ≤ ProductoEuler.producto y := by
    apply prod_nonneg; intro p hp
    have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
  have eu : ProductoEuler.producto y ≤ (3*Real.exp 1)*a := by
    apply (ProductoEuler.techo y hy).trans
    calc
      _ ≤ Real.exp 1*(3*a) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  have ycap := euler hY hx logY
  have nonY : 0≤ProductoEuler.producto Y := by
    apply prod_nonneg; intro p hp
    have h : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le)
  change (∑ u∈S, _ * ReferenciasObservadas.momento y u) ≤ _
  calc
    _ = ∑ u∈S,MediaEuler.pesoUmbral 2 Y u*MediaEuler.pesoUmbral (1/4) y u/u := by
      apply sum_congr rfl; intro u _; rw [identidad_momento]; ring
    _ ≤ _ := m
    _ ≤ ((2+3/2/Real.log 2)*t)*((2*Real.log 4/(L/3))*(((3*Real.exp 1)*a)^(1/4:ℝ)*((3*Real.exp 1)*X)^(1/4:ℝ))) := by
      gcongr
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (by linarith : 0≤a)]
      unfold cI MasaAbundante.recargo
      have h1 : 1≤Real.exp (Real.exp 1/2) := Real.one_le_exp (by positivity)
      have h2 : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
      have xp : 0<X := by linarith
      calc
        _ = ((2+3/2/Real.log 2)*(6*Real.log 4)*(3*Real.exp 1)^(1/4:ℝ)*(t/L)*a^(1/4:ℝ)*((3*Real.exp 1)*X)^(1/4:ℝ))*1 := by ring
        _ ≤ _ * (Real.exp (Real.exp 1/2)*Real.exp 1) := by gcongr; exact one_le_mul_of_one_le_of_one_le h1 h2
        _ = _ := by ring
theorem derecho {A : Finset ℕ} {P : ℕ→ℕ} {y Y N : ℕ} {M t a X : ℝ}
    (sq : ∀ m∈A,Squarefree m) (pr : ∀ m∈A,(P m).Prime ∧ y < P m)
    (mp : 0<M) (hN : 0<N) (hy : 2≤y) (ht : 1≤t) (ap : 0<a)
    (base : (2:ℝ)*y*(M*Real.exp (-t/2)) ≤ N)
    (banda : ∀ m∈A,N<2*m ∧ m≤N)
    (escala : ∀ m∈A,M*Real.exp (-2*t) ≤ P m ∧ (P m:ℝ) ≤ M*Real.exp (-t))
    (corte : ∀ m∈A,(parte y (m/P m):ℝ) ≤ Real.exp (t/2))
    (ay : a ≤ Real.log ((y:ℝ)+1)) (hY : 2≤Y) (Yy : Y≤y) (hx : 1≤X) (logY : Real.log Y≤X) :
    ponderado (TrasladosDelGrupo.adaptativo A P y) y Prod.snd (MediaEuler.pesoUmbral 2 Y) ≤
      cD*t*a^(-(3/4):ℝ)*recargo X := by
  let S := (TrasladosDelGrupo.adaptativo A P y).image Prod.snd
  have m := momento_derecho_mixto sq pr mp hN hy le_rfl base banda escala corte hY Yy (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤1/2) S Subset.rfl
  have lp2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have win : 2+max 0 (3*t/2+Real.log 2)/Real.log 2 ≤ (3+3/2/Real.log 2)*t := by
    rw [max_eq_right (by linarith)]; field_simp; nlinarith [mul_le_mul_of_nonneg_left ht lp2.le]
  have saving : VentanasMomentos.ahorro y (1/4) ≤ a^(-(3/4):ℝ) := by
    unfold VentanasMomentos.ahorro; norm_num
    exact Real.rpow_le_rpow_of_nonpos ap ay (by norm_num)
  have sn : 0 ≤ VentanasMomentos.ahorro y (1/4) := by unfold VentanasMomentos.ahorro; exact Real.rpow_nonneg ((by linarith : 0≤a).trans ay) _
  have kn : 0≤VentanasMomentos.K := by unfold VentanasMomentos.K; positivity
  change (∑ v∈S, _ * ReferenciasObservadas.momento y v) ≤ _
  calc
    _ = ∑ v∈S,MediaEuler.pesoUmbral 2 Y v*MediaEuler.pesoUmbral (1/4) y v/v := by
      apply sum_congr rfl; intro v _; rw [identidad_momento]; ring
    _ ≤ _ := m
    _ ≤ ((3+3/2/Real.log 2)*t)*(2*((Real.exp 1*((3*Real.exp 1)*X)^(1/4:ℝ))*VentanasMomentos.K*a^(-(3/4):ℝ))) := by
      have lY : 0≤Real.log (Y:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤Y))
      have cap : Real.exp 1*(1+2*Real.log Y)≤(3*Real.exp 1)*X := by nlinarith [mul_le_mul_of_nonneg_left (show 1+2*Real.log Y≤3*X by linarith) (Real.exp_pos 1).le]
      gcongr
    _ ≤ _ := by
      unfold cD MasaAbundante.recargo
      have xp : 0<X := by linarith
      calc
        _ = ((3+3/2/Real.log 2)*(2*VentanasMomentos.K)*t*a^(-(3/4):ℝ)*(Real.exp 1*((3*Real.exp 1)*X)^(1/4:ℝ)))*1 := by ring
        _ ≤ _ * Real.exp (4*Real.exp 1) := by gcongr; exact Real.one_le_exp (by positivity)
        _ = _ := by ring
end
end Erdos425.AuditoriaTernas.VentanasAbundantes
end
section
namespace Erdos425.AuditoriaTernas.AbundantesAdaptativas
open Finset CruceExcepciones AltasAgregadas EscalaDeAltas CortesAdaptativos
open MomentosMarcados ReferenciasObservadas PrimerCorteDeLista MomentosDeAltas
open scoped Classical
noncomputable section
open AltasDeLista MasaAbundante
private theorem tn (E : Aristas) (y : ℕ) (v : PreimagenesEtapa.Arista→ℕ) : 0≤total E y v :=
  sum_nonneg (fun x _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
private theorem completo (E : Aristas) (y : ℕ) :
    productoMarcado E y (todos E)=total E y Prod.snd*total E y Prod.fst := by
  simp [productoMarcado,todos,marcado,total]
theorem adaptativo (todas : Bool) {A : Finset ℕ} (inj : RProductsDistinct 3 A) {N : ℕ} {t L X : ℝ} (k : ℕ)
    (np : 0<N) (lp : 3≤L) (eqN : Real.exp L=N) (tt : 1≤t) (j : ℕ) (hj : 4≤j)
    (ax : 2≤X) (xa : X≤t/(2:ℝ)^j) (cL : t/(2:ℝ)^j<L/3) (tL : t≤L)
    (sq : ∀ m∈A,Squarefree m) (band : ∀ m∈A,N<2*m ∧ m≤N)
    (pmin : ∀ m∈A,1 < m ∧ L/3≤Real.log (grande m))
    (C : Aristas)
    (sub : C⊆TrasladosDelGrupo.adaptativo (grupo A (Real.exp (2*L/3)) t j) grande (y t j))
    (good : let E := TrasladosDelGrupo.adaptativo (grupo A (Real.exp (2*L/3)) t j) grande (y t j)
      ∀ e∈C,8≤GrafoBanda.gradoU E (y t j) e.2 ∧ 8≤GrafoBanda.gradoV E (y t j) e.1 ∧
      GrafoBanda.momento E (umbral X) (y t j) e≤4*(GrafoBanda.gradoU E (y t j) e.2*GrafoBanda.gradoV E (y t j) e.1)) :
    let E := TrasladosDelGrupo.adaptativo (grupo A (Real.exp (2*L/3)) t j) grande (y t j)
    masaDe (seleccionEtapa todas C (umbral X) k) (y t j) ≤
      absoluto*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(t/L)^(11/36:ℝ)*SerieDelCruce.termino j*
        (fraccion todas X k)^(1/6:ℝ) := by
  let D := (2:ℝ)^j
  let a := t/D
  let M := Real.exp (2*L/3)
  let B := grupo A M t j
  let Y := y t j
  let q := umbral (2*a)
  let E := TrasladosDelGrupo.adaptativo B grande Y
  let l := 1/(2*a)
  have tp : 0<t := by linarith
  have Lp : 0<L := by linarith
  have ap : 2≤a := ax.trans xa
  have apos : 0<a := by linarith
  have dp : 0<D := by dsimp [D]; positivity
  have yr := redondeo ap
  have qr := redondeo (show 2≤2*a by linarith)
  have xr := redondeo ax
  have sy : Y ≤ q := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith : a≤2*a))
  have yx : umbral X≤Y := Nat.floor_mono (Real.exp_le_exp.mpr xa)
  have logy : Real.log (Y:ℝ)≤a := yr.2.1
  have logq : Real.log (q:ℝ)≤2*a := qr.2.1
  have parent (m : ℕ) (hm : m∈B) : m∈A := (mem_filter.mp hm).1
  have bs (m : ℕ) (hm : m∈B) := sq m (parent m hm)
  have big (m : ℕ) (hm : m∈B) := (pmin m (parent m hm)).2
  have pr (m : ℕ) (hm : m∈B) : (grande m).Prime ∧ Y<grande m := by
    refine ⟨grande_primo (pmin m (parent m hm)).1,?_⟩
    by_contra! h
    have hlog := Real.log_le_log (by exact_mod_cast (grande_primo (pmin m (parent m hm)).1).pos)
      (by exact_mod_cast h : (grande m:ℝ)≤Y)
    linarith [big m hm]
  have bnd (m : ℕ) (hm : m∈B) := band m (parent m hm)
  have sc (m : ℕ) (hm : m∈B) : M*Real.exp (-2*t)≤grande m ∧ (grande m:ℝ)≤M*Real.exp (-t) :=
    ⟨(mem_filter.mp hm).2.1.le,(mem_filter.mp hm).2.2.1⟩
  have ct (m : ℕ) (hm : m∈B) : (MediaGirada.parte Y (m/grande m):ℝ)≤Real.exp (t/2) :=
    (mem_filter.mp hm).2.2.2.2.1
  have at2 : a≤t/2 := by
    apply (div_le_iff₀ dp).mpr
    have dd : (2:ℝ)≤D := by
      simpa [D] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : 1≤j)
    nlinarith [mul_le_mul_of_nonneg_left dd tp.le]
  have br := base_derecha at2 lp
  rw [eqN] at br
  have et (e : PreimagenesEtapa.Arista) (he : e∈E) : e.1*e.2∈A := parent _ (factores bs pr he).1
  have yn : Y≤2*N := by
    have less := (Nat.floor_le (Real.exp_pos a).le).trans (Real.exp_le_exp.mpr (show a≤L by linarith))
    rw [eqN] at less
    have h : Y≤N := by exact_mod_cast less
    omega
  have pc := PresupuestoDeLista.caminos inj E C yn xr.1 yx ax xr.2.1 apos yr.2.2 sub et sq band
    (fun e h => (good e h).1) (fun e h => (good e h).2.1) (fun e h => (good e h).2.2)
  let S := cI*(t/L)*a^(1/4:ℝ)
  let T := cD*t*a^(-(3/4):ℝ)
  have lk : 0≤l := by dsimp [l]; positivity
  have l4 : l≤1/4 := by dsimp [l]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
  have lq : l*Real.log q≤1 := by dsimp [l]; rw [one_div_mul_eq_div]; exact (div_le_one (by positivity)).mpr logq
  have ly : l*Real.log Y≤1 := by
    apply (mul_le_mul_of_nonneg_left (logy.trans (by linarith : a≤2*a)) lk).trans
    dsimp [l]; rw [one_div_mul_eq_div,div_self (by positivity)]
  have si (v : ℝ) (vp : 0≤v) (vy : v*Real.log Y≤1) := izquierdo bs pr (Real.exp_pos _) Lp big sc ct yr.1 tt
    (by linarith : 1≤a) logy vp vy
  have td (v : ℝ) (vp : 0≤v) (v4 : v≤1/4) (vq : v*Real.log q≤1) := derecho bs pr (Real.exp_pos _) np yr.1 tt
    apos br bnd sc ct yr.2.2 qr.1 vp v4 vq
  have s0 : total E Y Prod.fst≤S := by simpa [ponderado,total,S,T,E] using si 0 le_rfl (by simp)
  have t0 : total E Y Prod.snd≤T := by simpa [ponderado,total,S,T,E] using td 0 le_rfl (by norm_num) (by simp)
  have sn := (tn E Y Prod.fst).trans s0
  have tn' := (tn E Y Prod.snd).trans t0
  have z0 := mul_le_mul t0 s0 (tn E Y Prod.fst) tn'
  let mark := if j=4 then todos E else cola E Y q (Real.exp (t/4))
  have cover : ∀ e∈C,pasa mark e := by
    by_cases eq : j=4
    · intro e he; simpa [mark,eq] using (show pasa (todos E) e from Or.inl (mem_image_of_mem _ (sub he)))
    · have prev (m : ℕ) (hm : m∈B) : Real.exp (t/4)^2 < (MediaGirada.parte q (m/grande m):ℝ) := by
        rw [←Real.exp_nat_mul]; norm_num; rw [show 2*(t/4)=t/2 by ring]
        cases j with
        | zero => omega
        | succ k => exact anterior hm (by omega)
      intro e he; simpa [mark,eq] using cubre_cola (Real.exp_pos _).le bs pr sy prev e (sub he)
  have z1 : productoMarcado E Y mark≤(T*S)*retencion j := by
    by_cases eq : j=4
    · simpa [mark,retencion,eq,completo] using z0
    · have maxb : maximo E Y (fun u => (suave Y u:ℝ)^l) (fun v => (MediaGirada.parte q v:ℝ)^l) ≤ T*S :=
        max_le (mul_le_mul t0 (si l lk ly) (sum_nonneg (fun x _ => by dsimp [momento]; positivity)) tn')
          (mul_le_mul (td l lk l4 lq) s0 (tn E Y Prod.fst) tn')
      have h := (cola_girada E Y q (Real.exp_pos (t/4)) lk).trans
        (div_le_div_of_nonneg_right maxb (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
      have gg : (Real.exp (t/4))^l=Real.exp (D/8) := giro tp dp
      rw [gg] at h
      simp only [mark,retencion,if_neg eq]
      apply h.trans_eq
      rw [div_eq_mul_inv (T*S) (Real.exp (D/8)),←Real.exp_neg]
      congr 2; dsimp only [D]; ring
  have cIp : 0<cI := by unfold cI; positivity
  have cDp : 0<cD := by unfold cD VentanasMomentos.K; positivity
  have cPp : 0<PresupuestoDeLista.cP := by unfold PresupuestoDeLista.cP VentanasMomentos.K; positivity
  have nz : 0<(N:ℝ) := by exact_mod_cast np
  have wp : 0 < inverso t L j := by unfold inverso; positivity
  have rp : 0<retencion j := by unfold retencion; split_ifs <;> positivity
  have rx : 0≤recargo X := by unfold MasaAbundante.recargo; positivity
  have mi := VentanasAbundantes.izquierdo bs pr (Real.exp_pos _) Lp big sc ct yr.1 tt
    (by linarith : 1≤a) logy xr.1 yx (by linarith : 1≤X) xr.2.1
  have md := VentanasAbundantes.derecho bs pr (Real.exp_pos _) np yr.1 tt apos br bnd sc ct
    yr.2.2 xr.1 yx (by linarith : 1≤X) xr.2.1
  have rich := producto_mixto E Y (umbral X) k t0 s0 rx md mi
  have hs := etapa todas E C Y N (umbral X) k mark (by positivity) (mul_nonneg tn' sn) rp.le
    (div_nonneg rx (by positivity)) sub (fun e he => band _ (et e (sub he))) (fun e h => by linarith [(good e h).1])
    (fun e h => by linarith [(good e h).2.1]) cover pc z1 z0 rich
  apply hs.trans
  let F := factor (PresupuestoDeLista.cP*N*X^(1/2:ℝ)*a^(-(1/2):ℝ)) (T*S) N
  have fn : 0≤F := by dsimp [F,factor]; positivity
  have wo : inverso t L j≤1 := by
    unfold inverso
    apply (div_le_one (by positivity)).mpr
    exact (Real.rpow_le_one (div_nonneg tp.le Lp.le) ((div_le_one Lp).mpr tL) (by norm_num)).trans
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  have root := Real.rpow_le_one wp.le wo (by norm_num : (0:ℝ)≤1/6)
  have fw : F≤F/(inverso t L j)^(1/6:ℝ) := (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right fn root)
  have bn : 0≤fraccion todas X k := by unfold fraccion; split_ifs; exact zero_le_one; exact div_nonneg rx (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fw (Real.rpow_nonneg rp.le _)) (Real.rpow_nonneg bn (1/6))).trans_eq
  have zprod : T*S=cD*cI*(t/L)*t*a^(-(1/2):ℝ) := by
    have eq : a^(-(3/4):ℝ)*a^(1/4:ℝ)=a^(-(1/2):ℝ) := by rw [←Real.rpow_add apos]; norm_num
    unfold T S; rw [←eq]; ring
  have alg := identidad nz tp Lp (by linarith : 0<X) dp (by positivity : 0<(1+j:ℝ)) cPp (mul_pos cDp cIp)
  have rt : (D*(1+j:ℝ))^(1/3:ℝ)*(retencion j)^(1/6:ℝ)=SerieDelCruce.termino j := by
    by_cases eq : j=4
    · simp [eq,D,retencion,SerieDelCruce.termino,SerieDelCruce.base]
    · simp only [retencion,SerieDelCruce.termino,if_neg eq,if_pos (show 5≤j by omega),SerieDelCruce.base,SerieDelCruce.x]
      exact congrArg (fun z : ℝ => (D*(1+j:ℝ))^(1/3:ℝ)*z) (by simpa only [neg_div] using sexto D)
  rw [←rt]
  dsimp only [F,factor]
  rw [zprod]
  dsimp only [a,D,inverso,absoluto] at *
  linear_combination (norm := ring) (retencion j)^(1/6:ℝ)*(fraccion todas X k)^(1/6:ℝ)*alg
end
end Erdos425.AuditoriaTernas.AbundantesAdaptativas
end
section
namespace Erdos425.AuditoriaTernas.AbundantesEquilibradas
open Finset CruceExcepciones AltasAgregadas ReferenciasObservadas EscalaDeAltas
noncomputable section
open MasaAbundante MomentosMarcados
private theorem mixto {N Y : ℕ} (h : Y≤2*N) (S : Finset ℕ) (hs : ∀ x∈S,Squarefree x ∧ x≤2*N) :
    (∑ x∈S,MediaEuler.pesoUmbral 2 Y x*momento (2*N) x) ≤ (ProductoEuler.producto (2*N))^(1/4:ℝ)*(ProductoEuler.producto Y)^(1/4:ℝ) := by
  have pr (x : ℕ) (hx : x∈S) : x.primeFactors ⊆ Nat.primesLE (2*N) := by
    intro p hp; obtain ⟨prime,div,nz⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd nz.bot_lt div).trans (hs x hx).2,prime⟩
  apply le_trans _ (CofactoresIzquierdos.suave_mixto S (2*N) Y h (by norm_num : (0:ℝ)≤1/4) (fun x hx => (hs x hx).1) pr)
  apply sum_le_sum; intro x hx
  have id : x.primeFactors.filter (·≤2*N)=x.primeFactors := filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp (pr x hx hp)).1)
  simp only [identidad_momento,MediaEuler.pesoUmbral,id]; exact (mul_div_assoc ..).symm.le
theorem desde_banda (todas : Bool) {A : Finset ℕ} (inj : RProductsDistinct 3 A) {N : ℕ} {X : ℝ} (k : ℕ)
    (np : 0<N) (L3 : 3≤Real.log N) (xp : 2≤X) (xl : X≤Real.log N)
    (sq : ∀ m∈A,Squarefree m) (band : ∀ m∈A,N<2*m ∧ m≤N) (C : Aristas)
    (sub : C⊆TrasladosDelGrupo.equilibrado A N)
    (good : let E := TrasladosDelGrupo.equilibrado A N
      ∀ e∈C,8≤GrafoBanda.gradoU E (2*N) e.2 ∧ 8≤GrafoBanda.gradoV E (2*N) e.1 ∧
      GrafoBanda.momento E (umbral X) (2*N) e≤4*(GrafoBanda.gradoU E (2*N) e.2*GrafoBanda.gradoV E (2*N) e.1)) :
    let E := TrasladosDelGrupo.equilibrado A N
    masaDe (seleccionEtapa todas C (umbral X) k) (2*N) ≤
      AltasEquilibradas.cB*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(fraccion todas X k)^(1/6:ℝ) := by
  let L := Real.log (N:ℝ)
  let E := TrasladosDelGrupo.equilibrado A N
  let y := 2*N
  let S := (5*Real.exp 1*L)^(1/4:ℝ)
  have nz : 0<(N:ℝ) := by exact_mod_cast np
  have lp : 0<L := by dsimp [L]; linarith
  have et (e : PreimagenesEtapa.Arista) (he : e∈E) : e.1*e.2∈A := ((TrasladosDelGrupo.mem_equilibrado sq).mp he).1
  have xy (e : PreimagenesEtapa.Arista) (he : e∈E) :
      (Squarefree e.1 ∧ e.1≤y) ∧ (Squarefree e.2 ∧ e.2≤y) := by
    have a := sq _ (et e he)
    have b := (band _ (et e he)).2
    have u := Nat.le_of_dvd a.ne_zero.bot_lt (dvd_mul_right e.1 e.2)
    have v := Nat.le_of_dvd a.ne_zero.bot_lt (dvd_mul_left e.2 e.1)
    exact ⟨⟨a.of_mul_left,by dsimp [y]; omega⟩,⟨a.of_mul_right,by dsimp [y]; omega⟩⟩
  have ye : Real.log (y:ℝ) ≤ 2*L := by
    dsimp [y,L]; push_cast; rw [Real.log_mul (by norm_num) nz.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have eu : (ProductoEuler.producto y)^(1/4:ℝ) ≤ S := by
    apply Real.rpow_le_rpow _ _ (by norm_num)
    · apply prod_nonneg; intro p hp
      have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
    · apply (ProductoEuler.techo y (by dsimp [y]; omega)).trans
      have ll : 1≤L := by dsimp [L]; linarith
      nlinarith [mul_le_mul_of_nonneg_left (show 1+2*Real.log y≤5*L by linarith) (Real.exp_pos 1).le]
  have tt (v : PreimagenesEtapa.Arista→ℕ) (hv : ∀ e∈E,Squarefree (v e) ∧ v e≤y) :
      total E y v≤S := by
    apply (PresupuestoDeLista.equilibrado np (E.image v) _).trans eu
    intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx; exact hv e he
  have tt0 := tt Prod.snd (fun e he => (xy e he).2)
  have ss0 := tt Prod.fst (fun e he => (xy e he).1)
  have sn : 0≤S := by dsimp [S]; positivity
  have z := mul_le_mul tt0 ss0 (by apply sum_nonneg; intro u _; exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg u)) sn
  have xr := redondeo xp
  have yx : umbral X≤y := by
    have h := (Nat.floor_le (Real.exp_pos X).le).trans (Real.exp_le_exp.mpr xl)
    rw [Real.exp_log nz] at h
    have k : umbral X≤N := by exact_mod_cast h
    dsimp [y]; omega
  have ly : L≤Real.log ((y:ℝ)+1) := by apply Real.log_le_log nz; dsimp [y]; push_cast; linarith
  have pc := PresupuestoDeLista.caminos inj E C (le_refl y) xr.1 yx xp xr.2.1 lp ly sub et sq band
    (fun e h => (good e h).1) (fun e h => (good e h).2.1) (fun e h => (good e h).2.2)
  let mark : Marca := ⟨E.image Prod.fst,E.image Prod.snd⟩
  have zm : productoMarcado E y mark ≤ S*S*1 := by simpa [productoMarcado,marcado,mark,total] using z
  have cpos : 0<PresupuestoDeLista.cP := by unfold PresupuestoDeLista.cP VentanasMomentos.K; positivity
  have rx : 0≤recargo X := by unfold MasaAbundante.recargo; positivity
  have sm (v : PreimagenesEtapa.Arista→ℕ) (hv : ∀ e∈E,Squarefree (v e) ∧ v e≤y) :
      ponderado E y v (MediaEuler.pesoUmbral 2 (umbral X))≤S*recargo X := by
    have h := mixto yx (E.image v) (by intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx; exact hv e he)
    apply h.trans
    apply mul_le_mul eu _ _ sn
    · apply (MasaAbundante.euler xr.1 (by linarith : 1≤X) xr.2.1).trans
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
    · apply Real.rpow_nonneg; apply prod_nonneg; intro p hp
      have pr : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ pr).le)
  have zb := producto_mixto E y (umbral X) k tt0 ss0 rx (sm _ (fun e he => (xy e he).2)) (sm _ (fun e he => (xy e he).1))
  have hs := etapa todas E C y N (umbral X) k mark (by positivity) (mul_nonneg sn sn) (by norm_num : (0:ℝ)≤1)
    (div_nonneg rx (by positivity)) sub (fun e he => band _ (et e (sub he))) (fun e h => by linarith [(good e h).1])
    (fun e h => by linarith [(good e h).2.1]) (fun e he => Or.inl (mem_image_of_mem _ (sub he))) pc zm z zb
  rw [Real.one_rpow,mul_one] at hs
  apply hs.trans_eq
  congr 1
  unfold factor AltasEquilibradas.cB S
  have xx : 0<X := by linarith
  apply Real.log_injOn_pos (by apply Set.mem_Ioi.mpr; positivity) (by apply Set.mem_Ioi.mpr; positivity)
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_rpow (by positivity)]
  ring
end
end Erdos425.AuditoriaTernas.AbundantesEquilibradas
end
section
namespace Erdos425.AuditoriaTernas.AbundanciaDesdeLaLista
open Finset PrimerCorteDeLista CruceExcepciones AltasDeLista EscalaDeAltas AltasDesdeLaLista MasaAbundante
open scoped Classical
noncomputable section
def masa (todas : Bool) (E : Aristas) (y : ℕ) (X : ℝ) (k : ℕ) := masaDe (seleccionEtapa todas (buenas E y X) (umbral X) k) y
private theorem hereda {A B : Finset ℕ} (h : RProductsDistinct 3 A) (sub : B⊆A) :
    RProductsDistinct 3 B := fun s t ss ts cs ct eq => h (ss.trans sub) (ts.trans sub) cs ct eq
theorem presupuesto (todas : Bool) (A : Finset ℕ) (inj : RProductsDistinct 3 A) (N K J : ℕ)
    (np : 0<N) (lp : 3≤Real.log N) (larga : 2048≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J≤256*Real.log (Real.log N)) {X : ℝ} (k : ℕ)
    (xp : 2≤X) (xB : X≤30*Real.log (Real.log N)) :
    let L := Real.log (N:ℝ)
    let B := banda A N
    let E₀ := TrasladosDelGrupo.equilibrado (equilibradas B L) N
    let I := range (K+1) ×ˢ Icc 4 J
    let t := fun i : ℕ => (2:ℝ)^(K-i)*Real.sqrt L
    let Y := fun g : ℕ×ℕ => y (t g.1) g.2
    let E := fun g : ℕ×ℕ => TrasladosDelGrupo.adaptativo
      (grupo (grandes B L) (Real.exp (2*L/3)) (t g.1) g.2) grande (Y g)
    masa todas E₀ (2*N) X k + (∑ g∈I,masa todas (E g) (Y g) X k) ≤
      constante*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(fraccion todas X k)^(1/6:ℝ) := by
  dsimp only
  let L := Real.log (N:ℝ)
  let B := banda A N
  let G := grandes B L
  let F := equilibradas B L
  let E₀ := TrasladosDelGrupo.equilibrado F N
  let I := range (K+1) ×ˢ Icc 4 J
  let t := fun i : ℕ => (2:ℝ)^(K-i)*Real.sqrt L
  let Y := fun g : ℕ×ℕ => y (t g.1) g.2
  let E := fun g : ℕ×ℕ => TrasladosDelGrupo.adaptativo
    (grupo G (Real.exp (2*L/3)) (t g.1) g.2) grande (Y g)
  let τ := fun g : ℕ×ℕ => t g.1/L
  have Lp : 0<L := by dsimp [L]; linarith
  have Xp : 0<X := by linarith
  have eqN : Real.exp L=N := Real.exp_log (by exact_mod_cast np)
  have bn : 0≤Real.log L := by linarith
  have sqL := Real.sqrt_nonneg L
  have root : (1:ℝ)≤Real.sqrt L := by nlinarith [Real.sq_sqrt Lp.le,show 3≤L from lp]
  have lg : Real.sqrt L ≤ L/3 := by
    apply le_trans _ kt
    exact le_mul_of_one_le_left sqL (one_le_pow₀ (by norm_num))
  have x0 : X≤L := by
    have h := amplitud Lp larga
    nlinarith only [xB,h,lg,mul_self_nonneg (Real.log L-1),larga,Lp.le]
  have sb : B⊆A := filter_subset _ _
  have gb : G⊆B := filter_subset _ _
  have fb : F⊆B := filter_subset _ _
  have square (m : ℕ) (hm : m∈B) : Squarefree m := (mem_filter.mp hm).2.1
  have bd (m : ℕ) (hm : m∈B) : N<2*m ∧ m≤N := (mem_filter.mp hm).2.2
  have b0 := AbundantesEquilibradas.desde_banda todas (hereda inj (fb.trans sb)) k np lp xp x0
    (fun m hm => square m (fb hm)) (fun m hm => bd m (fb hm)) (buenas E₀ (2*N) X)
    (filter_subset _ _) (fun e he => (mem_filter.mp he).2)
  let Z := (N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(fraccion todas X k)^(1/6:ℝ)
  have pn : 0≤fraccion todas X k := by unfold fraccion; split_ifs; exact zero_le_one; unfold perdida recargo; positivity
  have zn : 0≤Z := by dsimp [Z]; positivity
  have cbn : 0≤AltasEquilibradas.cB := by unfold AltasEquilibradas.cB PresupuestoDeLista.cP VentanasMomentos.K; positivity
  have can : 0≤absoluto := by unfold absoluto PresupuestoDeLista.cP MomentosDeAltas.cD MomentosDeAltas.cI VentanasMomentos.K; positivity
  have balanced : masa todas E₀ (2*N) X k≤AltasEquilibradas.cB*Z := by
    apply b0.trans_eq; unfold Z; ring
  have ti (i : ℕ) : Real.sqrt L ≤ t i := le_mul_of_one_le_left sqL (one_le_pow₀ (by norm_num))
  have top (g : ℕ×ℕ) (hg : g∈I) : t g.1*(2:ℝ)^g.1 ≤ L/3 := by
    have hi := mem_range.mp (mem_product.mp hg).1
    calc
      _ = (2:ℝ)^K*Real.sqrt L := by
        dsimp [t]; rw [mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega : g.1≤K)]
      _ ≤ _ := kt
  have tof (g : ℕ×ℕ) (hg : g∈I) : t g.1 ≤ L/3 :=
    (le_mul_of_one_le_right (sqL.trans (ti _)) (one_le_pow₀ (by norm_num))).trans (top g hg)
  have term (g : ℕ×ℕ) (hg : g∈I) :
      masa todas (E g) (Y g) X k≤
        (absoluto*Z)*((τ g)^(11/36:ℝ)*SerieDelCruce.termino g.2) := by
    obtain ⟨j4,jj⟩ := mem_Icc.mp (mem_product.mp hg).2
    have du : (2:ℝ)^g.2≤256*Real.log L := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) jj).trans jt
    have down : X≤t g.1/(2:ℝ)^g.2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul xB du (by positivity) (by positivity)).trans
        (by nlinarith only [amplitud Lp larga,ti g.1])
    have up : t g.1/(2:ℝ)^g.2<L/3 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have d : (1:ℝ)<(2:ℝ)^g.2 := one_lt_pow₀ (by norm_num) (by omega)
      nlinarith [tof g hg,mul_pos Lp (sub_pos.mpr d)]
    have h := AbundantesAdaptativas.adaptativo todas (hereda inj (gb.trans sb)) k np lp eqN (root.trans (ti _))
      g.2 j4 xp down up ((tof g hg).trans (by linarith)) (fun m hm => square m (gb hm)) (fun m hm => bd m (gb hm))
      (fun m hm => ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2.le⟩)
      (buenas (E g) (Y g) X) (filter_subset _ _) (fun e he => (mem_filter.mp he).2)
    apply h.trans_eq; unfold Z; ring
  have grid : I⊆range (K+1) ×ˢ range (J+1) := by
    intro g hg; have h := mem_product.mp hg
    exact mem_product.mpr ⟨h.1,mem_range.mpr (by have := (mem_Icc.mp h.2).2; omega)⟩
  have series := SerieDelCruce.uniforme I τ (K+1) (J+1) grid (fun g hg => ⟨div_nonneg (sqL.trans (ti _)) Lp.le,
    SerieDelCruce.tau_del_tope _ Lp ((top g hg).trans (by linarith))⟩)
  have s := sum_le_sum term
  rw [←mul_sum] at s
  have fin := mul_le_mul_of_nonneg_left (show (∑ g∈I,(τ g)^(11/36:ℝ)*SerieDelCruce.termino g.2)≤847/5 by linarith)
    (mul_nonneg can zn)
  apply (add_le_add balanced (s.trans fin)).trans_eq
  change _ = constante*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ)*(fraccion todas X k)^(1/6:ℝ)
  unfold constante Z; ring
def cPrima := (Real.exp 1*(3*Real.exp 1)^(1/4:ℝ))^(1/6:ℝ)
theorem ahorro {X : ℝ} (hx : 1≤X) :
    X^(1/6:ℝ)*(perdida X ⌈200*Real.log X⌉₊)^(1/6:ℝ) ≤ cPrima*X^(-89/8:ℝ) := by
  let k := ⌈200*Real.log X⌉₊
  have xp : 0<X := by linarith
  have eq : k/2+1 ≥ (k+1)/2 := by omega
  have half : (k:ℝ)/2≤((k/2+1:ℕ):ℝ) := by
    have h : k ≤ 2*(k/2+1) := by omega
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : k≤(k/2+1)*2))
  have exp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) half
  rw [Real.rpow_natCast] at exp
  let c := Real.exp 1*(3*Real.exp 1)^(1/4:ℝ)
  have cn : 0≤c := by unfold c; positivity
  have u : perdida X k ≤ c*((2:ℝ)^(-(k:ℝ)/2)*X^(1/4:ℝ)) := by
    unfold perdida recargo
    rw [Real.mul_rpow (by positivity) xp.le]
    calc
      _ ≤ (Real.exp 1*((3*Real.exp 1)^(1/4:ℝ)*X^(1/4:ℝ)))/(2:ℝ)^((k:ℝ)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) exp
      _ = _ := by rw [neg_div,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]; unfold c; ring
  have p : 0≤perdida X k := by unfold perdida recargo; positivity
  calc
    _ ≤ X^(1/6:ℝ)*(c*((2:ℝ)^(-(k:ℝ)/2)*X^(1/4:ℝ)))^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow p u (by norm_num)) (by positivity)
    _ = cPrima*(X^(1/6:ℝ)*((2:ℝ)^(-(k:ℝ)/2)*X^(1/4:ℝ))^(1/6:ℝ)) := by
      rw [Real.mul_rpow cn (by positivity)]; unfold c cPrima; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (CosteDirecto.ahorro_abundantes hx) (by unfold cPrima; positivity)
theorem presupuesto_de_etapa (A : Finset ℕ) (inj : RProductsDistinct 3 A) (N K J : ℕ)
    (np : 0<N) (lp : 3≤Real.log N) (larga : 2048≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J≤256*Real.log (Real.log N)) {X : ℝ}
    (xp : 2≤X) (xB : X≤30*Real.log (Real.log N)) :
    let k := ⌈200*Real.log X⌉₊
    let L := Real.log (N:ℝ)
    let B := banda A N
    let E₀ := TrasladosDelGrupo.equilibrado (equilibradas B L) N
    let I := range (K+1) ×ˢ Icc 4 J
    let t := fun i : ℕ => (2:ℝ)^(K-i)*Real.sqrt L
    let Y := fun g : ℕ×ℕ => y (t g.1) g.2
    let E := fun g : ℕ×ℕ => TrasladosDelGrupo.adaptativo
      (grupo (grandes B L) (Real.exp (2*L/3)) (t g.1) g.2) grande (Y g)
    masa false E₀ (2*N) X k + (∑ g∈I,masa false (E g) (Y g) X k) ≤
      (constante*cPrima)*(N:ℝ)^(2/3:ℝ)*X^(-89/8:ℝ) := by
  dsimp only
  have h := presupuesto false A inj N K J np lp larga kt jt ⌈200*Real.log X⌉₊ xp xB
  dsimp only [fraccion,Bool.false_eq_true,if_false] at h
  apply h.trans
  have cn : 0≤constante := by unfold constante AltasEquilibradas.cB absoluto PresupuestoDeLista.cP MomentosDeAltas.cD MomentosDeAltas.cI VentanasMomentos.K; positivity
  have b := mul_le_mul_of_nonneg_left (ahorro (by linarith : 1≤X)) (mul_nonneg cn (Real.rpow_nonneg (Nat.cast_nonneg N) (2/3)))
  simpa only [fraccion, if_false, Bool.false_eq_true, mul_assoc, mul_left_comm, mul_comm] using b
theorem masa_buena (A : Finset ℕ) (inj : RProductsDistinct 3 A) (N K J : ℕ)
    (np : 0<N) (lp : 3≤Real.log N) (larga : 2048≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J≤256*Real.log (Real.log N)) {X : ℝ}
    (xp : 2≤X) (xB : X≤30*Real.log (Real.log N)) :
    let L := Real.log (N:ℝ)
    let B := banda A N
    let E₀ := TrasladosDelGrupo.equilibrado (equilibradas B L) N
    let I := range (K+1) ×ˢ Icc 4 J
    let t := fun i : ℕ => (2:ℝ)^(K-i)*Real.sqrt L
    let Y := fun g : ℕ×ℕ => y (t g.1) g.2
    let E := fun g : ℕ×ℕ => TrasladosDelGrupo.adaptativo
      (grupo (grandes B L) (Real.exp (2*L/3)) (t g.1) g.2) grande (Y g)
    masaDe (buenas E₀ (2*N) X) (2*N) + (∑ g∈I,masaDe (buenas (E g) (Y g) X) (Y g)) ≤
      constante*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ) := by
  simpa only [masa,seleccionEtapa,fraccion,if_true,Real.one_rpow,mul_one] using
    presupuesto true A inj N K J np lp larga kt jt 0 xp xB
end
end Erdos425.AuditoriaTernas.AbundanciaDesdeLaLista
end
section
namespace Erdos425.AuditoriaTernas.EtapaIntrinseca
open Finset GrafoBanda CruceExcepciones AltasDesdeLaLista ReferenciasObservadas AltasAgregadas
open scoped Classical
noncomputable section
def regular (E : Aristas) (y H : ℕ) (X : ℝ) (e : ℕ×ℕ) : Prop :=
  (e.1≤H ∧ e.2≤H) ∧ (8≤gradoU E y e.2 ∧ 8≤gradoV E y e.1) ∧
  GrafoBanda.momento E (DescensoGrafo.nivel X) y e ≤
  (1/(2*X))*(gradoU E y e.2*gradoV E y e.1)
def malas (E : Aristas) (y H : ℕ) (X : ℝ) := E.filter (fun e => ¬regular E y H X e)
def ricas (E : Aristas) (y : ℕ) (X : ℝ) :=
  MasaAbundante.seleccionEtapa false (buenas E y X) (DescensoGrafo.nivel X) ⌈200*Real.log X⌉₊
def altas (E : Aristas) (y : ℕ) (q : ℝ) := E.filter (pasa (marcaAlta E y q))
def directas (E : Aristas) (y : ℕ) (X q : ℝ) :=
  (bajasGrupo E y (q/X^100) ∪ (buenas E y X).filter (pasa (marcaAlta E y (X^100*q)))) ∪ ricas E y X
def fuentes (E : Aristas) (X : ℝ) :=
  E.filter (fun e => (PesoCociente.hasta (DescensoGrafo.nivel X) (e.1*e.2)).card≤⌈200*Real.log X⌉₊)
theorem primeras {E : Aristas} {N y H : ℕ} {L B K : ℝ} (lp : 0<L) (bp : 0<B)
    (logN : Real.log N=L) (hk : 2*L≤K) (sq : ∀ e∈E,Squarefree (e.1*e.2))
    (bd : ∀ e∈E,e.1*e.2≤N) : malas E y H (30*B) ⊆ MarcasInicialesReales.marcas E y H B K := by
  intro e he; obtain ⟨u,v⟩ := e; obtain ⟨eE,bad⟩ := mem_filter.mp he
  by_contra alive
  have hp (e) (h : e∈E) : 0<e.1 ∧ 0<e.2 := ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul (sq _ h).ne_zero),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul (sq _ h).ne_zero)⟩
  obtain ⟨m,gr,lists⟩ := MarcasInicialesReales.superviviente (by linarith : 0<K) hp eE alive
  have pos : 0<gradoU E y v*gradoV E y u := mul_pos (by linarith [gr.1]) (by linarith [gr.2])
  have q := GrafoBanda.momento_inicial (by linarith : 0<K) eE sq (fun p h => (lists _ h).1) (fun p h => (lists _ h).2)
  have hl := (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (sq _ eE).ne_zero :
    (0:ℝ)<((u*v:ℕ):ℝ)) (by exact_mod_cast bd _ eE : ((u*v:ℕ):ℝ)≤N)).trans_eq logN
  have t := AbsorcionEtapa.momento_inicial (Nat.pos_of_ne_zero (sq _ eE).ne_zero)
    (by positivity : 0<30*B) lp hl hk ((div_le_iff₀ pos).mpr q)
  exact bad ⟨m,gr,(div_le_iff₀ pos).mp t⟩
private theorem cuenta_buena {E : Aristas} {y H : ℕ} {X : ℝ} (xp : 2≤X) {e : ℕ×ℕ}
    (he : e∈E) (ok : regular E y H X e) : e∈buenas E y X := by
  have g := ok.2.1
  have fa : 1/(2*X)≤4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact mem_filter.mpr ⟨he,g.1,g.2,ok.2.2.trans (mul_le_mul_of_nonneg_right fa
    (mul_nonneg (by linarith [g.1]) (by linarith [g.2])))⟩
theorem total (E : Aristas) (y H : ℕ) {X : ℝ} (xp : 2≤X) :
    masaDe E y ≤ masaDe (malas E y H X) y+masaDe (buenas E y X) y := by
  have sub : E⊆malas E y H X ∪ buenas E y X := by
    intro e he; by_cases h : regular E y H X e
    · exact mem_union_right _ (cuenta_buena xp he h)
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
  apply (le_trans _ (MarcasInicialesReales.subaditiva _ _ y))
  exact sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => mul_nonneg (MarcasInicialesReales.peso_unidad _ _).1
    (MarcasInicialesReales.peso_unidad _ _).1)
private theorem referencia (E : Aristas) (y : ℕ) (v : PreimagenesEtapa.Arista→ℕ) (x : ℕ) (q : ℝ) :
    q*proporcion E y v x = (peso y x:ℝ)*((q/ReferenciasObservadas.total E y v)*(peso y x:ℝ)/x) := by
  unfold proporcion ReferenciasObservadas.momento; ring
private theorem positivo (y x : ℕ) : 0<(peso y x:ℝ) := by exact_mod_cast (show (0:ℚ)<peso y x by unfold peso; positivity)
theorem paso {E : Aristas} {y H : ℕ} {X X' C q : ℝ}
    (hc : 0≤C) (act : AbsorcionEtapa.umbral C≤X) (sig : X'=205*Real.log X)
    (cut : DescensoGrafo.nivel X≤y) (sq : ∀ e∈E,Squarefree (e.1*e.2))
    (brazos : ∀ e∈E,e.1≤H → e.2≤H → TrasladosDelGrupo.Brazos E
      (DescensoGrafo.nivel X') (DescensoGrafo.nivel X) e.1 e.2) :
    masaDe (malas E y H X') y ≤ (1+(⌈200*Real.log X⌉₊:ℝ))*
      (masaDe (malas E y H X) y+masaDe (directas E y X q) y) := by
  let P := malas E y H X
  let D := directas E y X q
  let F := fuentes E X
  let T := altas E y (X^100*q)
  let z := DescensoGrafo.nivel X'
  let b := DescensoGrafo.nivel X
  let k := ⌈200*Real.log X⌉₊
  let γu := q/ReferenciasObservadas.total E y Prod.snd
  let γv := q/ReferenciasObservadas.total E y Prod.fst
  have xx := AbsorcionEtapa.controles hc act
  rw [←sig] at xx
  have xp : 2≤X := by linarith [xx.1,xx.2.1]
  have xp' : 0<X := by linarith
  have incl : TrasladosDelGrupo.altas E y (X^100) γu γv ⊆T := by
    intro e he
    obtain ⟨hE,h⟩ := mem_filter.mp he
    apply mem_filter.mpr ⟨hE,?_⟩
    rcases h with ru|rv
    · apply Or.inr; apply mem_filter.mpr ⟨mem_image_of_mem _ hE,?_⟩
      rw [carga_derecha,referencia]
      have oh := mul_lt_mul_of_pos_left ru (positivo y e.2)
      dsimp only [γu] at oh
      simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using oh
    · apply Or.inl; apply mem_filter.mpr ⟨mem_image_of_mem _ hE,?_⟩
      rw [carga_izquierda,referencia]
      have oh := mul_lt_mul_of_pos_left rv (positivo y e.1)
      dsimp only [γv] at oh
      simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using oh
  have cover : T⊆P∪D := by
    intro e ht; obtain ⟨he,h⟩ := mem_filter.mp ht
    by_cases r : regular E y H X e
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨cuenta_buena xp he r,h⟩)))
    · exact mem_union_left _ (mem_filter.mpr ⟨he,r⟩)
  have sub : malas E y H X' ⊆ (P∪D)∪PreimagenesEtapa.marcas F T z b := by
    intro e h
    obtain ⟨eE,bad⟩ := mem_filter.mp h
    by_contra out
    have noP : e∉P := fun p => out (mem_union_left _ (mem_union_left _ p))
    have noD : e∉D := fun p => out (mem_union_left _ (mem_union_right _ p))
    have vive : e∉PreimagenesEtapa.marcas F T z b := fun p => out (mem_union_right _ p)
    have ok : regular E y H X e := by by_contra h; exact noP (mem_filter.mpr ⟨eE,h⟩)
    have good := cuenta_buena xp eE ok
    have ab : (PesoCociente.hasta b (e.1*e.2)).card≤k := by
      by_contra! many
      exact noD (mem_union_right _ (mem_filter.mpr ⟨good,many⟩))
    have nb : e∉bajasGrupo E y (q/X^100) := fun p => noD (mem_union_left _ (mem_union_left _ p))
    have low (v : PreimagenesEtapa.Arista→ℕ) (out : e∉bajas E y v (q/X^100)) :
        (q/X^100)*proporcion E y v (v e)≤carga E y v (v e) :=
      le_of_not_gt (fun h => out (mem_filter.mpr ⟨eE,h⟩))
    have gu := low Prod.snd (fun h => nb (mem_union_right _ h))
    have gv := low Prod.fst (fun h => nb (mem_union_left _ h))
    rw [referencia,carga_derecha] at gu
    rw [referencia,carga_izquierda] at gv
    have bu : (γu*(peso y e.2:ℝ)/e.2)/X^100 ≤ gradoU E y e.2 := by
      apply le_of_mul_le_mul_left _ (positivo y e.2); dsimp only [γu]; simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using gu
    have bv : (γv*(peso y e.1:ℝ)/e.1)/X^100 ≤ gradoV E y e.1 := by
      apply le_of_mul_le_mul_left _ (positivo y e.1); dsimp only [γv]; simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using gv
    have reg := TrasladosDelGrupo.regular_de_marcas (mem_filter.mpr ⟨eE,ab⟩ : e∈F)
      eE (sq e eE) cut ab bu bv (brazos e eE ok.1.1 ok.1.2) incl vive
    have gr := ok.2.1
    have inc := DescensoGrafo.paso_de_central hc act sig cut eE sq (by linarith [gr.1]) (by linarith [gr.2]) reg
    have ds := DescensoGrafo.incremento_medio act
    have small : 1/(2*X)+1/(2*X)≤1/(2*X') := by
      rw [show 1/(2*X)+1/(2*X)=1/X by ring]
      exact one_div_le_one_div_of_le (by linarith [xx.1]) xx.2.1
    have s := mul_le_mul_of_nonneg_right (add_le_add_left ds (1/(2*X))) (show 0≤gradoU E y e.2*gradoV E y e.1 from
      mul_nonneg (by linarith [gr.1]) (by linarith [gr.2]))
    have s' := mul_le_mul_of_nonneg_right small (show 0≤gradoU E y e.2*gradoV E y e.1 from
      mul_nonneg (by linarith [gr.1]) (by linarith [gr.2]))
    apply bad ⟨ok.1,gr,?_⟩
    linarith only [inc,ok.2.2,s,s']
  have cost := PreimagenesEtapa.coste_union F T (P∪D) z b y k
    (fun e he => sq _ (mem_filter.mp he).1) (fun e he => (mem_filter.mp he).2) cover
  have m := sum_le_sum_of_subset_of_nonneg (f:=PreimagenesEtapa.masa y) sub (fun e _ _ =>
    mul_nonneg (MarcasInicialesReales.peso_unidad _ _).1 (MarcasInicialesReales.peso_unidad _ _).1)
  exact m.trans (cost.trans (mul_le_mul_of_nonneg_left (MarcasInicialesReales.subaditiva P D y) (by positivity)))
end
end Erdos425.AuditoriaTernas.EtapaIntrinseca
end
section
namespace Erdos425.AuditoriaTernas.EstimacionesDeEtapa
open Finset CruceExcepciones ArranqueDesdeLaLista AltasDesdeLaLista
open scoped Classical
noncomputable section
abbrev Id := Option (ℕ×ℕ)
def pesoGrupo (N K : ℕ) : Id→ℝ
  | none => 1
  | some (i,j) => AltasDeLista.inverso (escala (Real.log N) K i) (Real.log N) j
theorem suma_indices (K J : ℕ) (F : Id→ℝ) :
    ∑ g∈indices K J,F g = F none + ∑ g∈range (K+1) ×ˢ Icc 4 J,F (some g) := by
  rw [indices,sum_insert (by simp)]
  congr 1
  exact sum_image (fun _ _ _ _ h => Option.some.inj h)
private theorem suma_decae (n : ℕ) : ∑ j∈range n,(1:ℝ)/(1+j:ℝ)^2≤2-2/(1+n:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]; push_cast
    apply (add_le_add_left ih _).trans
    have p := Nat.cast_nonneg (α:=ℝ) n
    field_simp <;> nlinarith
theorem pesos (N K J : ℕ) {L : ℝ} (nl : Real.log N=L) (lp : 0<L)
    (kt : (2:ℝ)^K*Real.sqrt L≤L/3) : ∑ g∈indices K J,pesoGrupo N K g≤21 := by
  rw [suma_indices]
  let I := range (K+1) ×ˢ Icc 4 J
  have wt (g : ℕ×ℕ) (hg : g∈I) : pesoGrupo N K (some g) ≤ (9/10:ℝ)^g.1*(1/(1+g.2:ℝ)^2) := by
    have i := mem_range.mp (mem_product.mp hg).1
    have t : escala L K g.1*(2:ℝ)^g.1≤L := by
      unfold escala; rw [mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega : g.1≤K)]; linarith
    have r := SerieDelCruce.tau_del_tope _ lp t
    have pos : 0≤escala L K g.1/L := div_nonneg (by unfold escala; positivity) lp.le
    have base : (1/2:ℝ)^(1/6:ℝ) ≤ 9/10 := by
      apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤1/2)]; norm_num
    have v := Real.rpow_le_rpow pos r (by norm_num : 0≤(1/6:ℝ))
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤1/2),mul_comm (g.1:ℝ),Real.rpow_mul_natCast (by norm_num)] at v
    change AltasDeLista.inverso (escala (Real.log N) K g.1) (Real.log N) g.2≤_
    rw [nl]; unfold AltasDeLista.inverso; rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (v.trans (pow_le_pow_left₀ (by positivity) base _)) (by positivity)
  have sel : Icc 4 J⊆range (J+1) := fun x h => mem_range.mpr (by have := (mem_Icc.mp h).2; omega)
  have sumj : ∑ j∈Icc 4 J,1/(1+j:ℝ)^2≤2 :=
    (sum_le_sum_of_subset_of_nonneg sel (fun _ _ _ => by positivity)).trans ((suma_decae _).trans (sub_le_self _ (by positivity)))
  have sumi : ∑ i∈range (K+1),(9/10:ℝ)^i≤10 := by
    have g := geom_sum_mul (9/10:ℝ) (K+1)
    have z : 0≤(9/10:ℝ)^(K+1) := by positivity
    linarith
  have w := sum_le_sum wt
  change _≤∑ g∈range (K+1) ×ˢ Icc 4 J,(9/10:ℝ)^g.1*(1/(1+g.2:ℝ)^2) at w
  have fac : (∑ g∈range (K+1) ×ˢ Icc 4 J,(9/10:ℝ)^g.1*(1/(1+g.2:ℝ)^2)) =
      (∑ i∈range (K+1),(9/10:ℝ)^i)*(∑ j∈Icc 4 J,1/(1+j:ℝ)^2) := by
    rw [sum_product,sum_mul]; simp only [mul_sum]
  rw [fac] at w
  have z := mul_le_mul sumi sumj (sum_nonneg (fun j _ => by positivity)) (by norm_num)
  change 1+_≤21; dsimp [I] at w; linarith
def S (N K J : ℕ) (F : Id→Aristas) := ∑ g∈indices K J,masaDe (F g) (corte N K g)
def todas (A : Finset ℕ) (N K J : ℕ) := S N K J (grafo A N K)
def malas (A : Finset ℕ) (N K J : ℕ) (X : ℝ) :=
  S N K J (fun g => EtapaIntrinseca.malas (grafo A N K g) (corte N K g) ⌊(N:ℝ)^(2/3:ℝ)/(Real.log N)^40⌋₊ X)
def directas (A : Finset ℕ) (N K J : ℕ) (X : ℝ) :=
  S N K J (fun g => EtapaIntrinseca.directas (grafo A N K g) (corte N K g) X ((N:ℝ)^(2/3:ℝ)*pesoGrupo N K g))
def c := 1+AltasDesdeLaLista.constante
def perdida := 42+AltasDesdeLaLista.constante*c^(1/6:ℝ)+AltasDesdeLaLista.constante*AbundanciaDesdeLaLista.cPrima
theorem costes (A : Finset ℕ) (adm : RProductsDistinct 3 A) (N K J : ℕ) (np : 0<N)
    (lp : 3≤Real.log N) (large : 2048≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3) (jt : (2:ℝ)^J≤256*Real.log (Real.log N))
    {X : ℝ} (xp : 2≤X) (xt : X≤30*Real.log (Real.log N))
    (prev : malas A N K J X≤(N:ℝ)^(2/3:ℝ)/X^2) :
    todas A N K J ≤ c*(N:ℝ)^(2/3:ℝ)*X^(1/6:ℝ) ∧
    directas A N K J X ≤ perdida*((N:ℝ)^(2/3:ℝ)/X^5) := by
  let E := grafo A N K
  let Y := corte N K
  let M := (N:ℝ)^(2/3:ℝ)
  let H := ⌊M/(Real.log N)^40⌋₊
  let w := pesoGrupo N K
  let I := indices K J
  let W := todas A N K J
  let G := fun g => buenas (E g) (Y g) X
  let D := fun g => EtapaIntrinseca.malas (E g) (Y g) H X
  let R := fun g => EtapaIntrinseca.ricas (E g) (Y g) X
  let B := fun g => ReferenciasObservadas.bajasGrupo (E g) (Y g) ((M*w g)/X^100)
  let T := fun g => (G g).filter (pasa (AltasAgregadas.marcaAlta (E g) (Y g) (X^100*(M*w g))))
  have mp : 0<M := by dsimp [M]; positivity
  have xp1 : 1≤X := by linarith
  have x0 : 0<X := by linarith
  have x6 := Real.one_le_rpow xp1 (by norm_num : 0≤(1/6:ℝ))
  have cn : 0≤AltasDesdeLaLista.constante := by
    unfold AltasDesdeLaLista.constante AltasEquilibradas.cB AltasDeLista.absoluto PresupuestoDeLista.cP
      MomentosDeAltas.cD MomentosDeAltas.cI VentanasMomentos.K; positivity
  have wn : 0≤W := sum_nonneg (fun g _ => sum_nonneg (fun e _ =>
    mul_nonneg (MarcasInicialesReales.peso_unidad _ _).1 (MarcasInicialesReales.peso_unidad _ _).1))
  have good : S N K J G≤AltasDesdeLaLista.constante*M*X^(1/6:ℝ) := by
    unfold S; rw [suma_indices]
    exact AbundanciaDesdeLaLista.masa_buena A adm N K J np lp large kt jt xp xt
  have a := sum_le_sum (s:=I) (fun g _ => EtapaIntrinseca.total (E g) (Y g) H xp)
  rw [sum_add_distrib] at a
  change W ≤ malas A N K J X+S N K J G at a
  have m1 : M/X^2≤M*X^(1/6:ℝ) := (div_le_self mp.le (one_le_pow₀ xp1)).trans (le_mul_of_one_le_right mp.le x6)
  have wc : W≤c*M*X^(1/6:ℝ) := by unfold c; linarith only [a,prev.trans m1,good]
  refine ⟨wc,?_⟩
  have high : S N K J T≤AltasDesdeLaLista.constante*M*(X^(1/6:ℝ)*(W/(X^100*M))^(1/6:ℝ)) := by
    have h := presupuesto_total A adm N K J np lp large kt jt xp xt (mul_pos (pow_pos x0 100) mp)
    have eqg (g : Id) : masaDe (T g) (Y g)=altasBuenas (E g) (Y g) X ((X^100*M)*w g) := by
      apply congrArg (fun F => masaDe F (Y g))
      ext e; simp only [T,G,mem_filter,mul_assoc]
    have eqsum : S N K J T=∑ g∈indices K J,altasBuenas (E g) (Y g) X ((X^100*M)*w g) := sum_congr rfl (fun g _ => eqg g)
    rw [eqsum,suma_indices]
    dsimp only [W,todas,S] at h ⊢
    rw [suma_indices]
    simpa only [E,Y,w,M,pesoGrupo,grafo,corte,escala,mul_one,mul_assoc] using h
  have rich : S N K J R ≤ (AltasDesdeLaLista.constante*AbundanciaDesdeLaLista.cPrima)*M*X^(-89/8:ℝ) := by
    unfold S; rw [suma_indices]
    exact AbundanciaDesdeLaLista.presupuesto_de_etapa A adm N K J np lp large kt jt xp xt
  have weight (g) (_ : g∈I) : 0≤w g := by
    cases g with
    | none => norm_num [w,pesoGrupo]
    | some p => dsimp [w,pesoGrupo,AltasDeLista.inverso,escala]; positivity
  have low := ReferenciasObservadas.bajas_total I E Y w mp.le (pow_pos x0 100) weight
  have wx := pesos N K J rfl (by linarith : 0<Real.log N) kt
  have low' : S N K J B≤42*(M/X^100) := by
    have z := low.trans (mul_le_mul_of_nonneg_left wx (by positivity))
    have eq : S N K J B=MarcasGrupos.masaTotal I Y (fun g => ReferenciasObservadas.bajasGrupo (E g) (Y g) (M/X^100*w g)) := by
      unfold S MarcasGrupos.masaTotal B masaDe
      apply sum_congr rfl; intro g _; rw [show M*w g/X^100=M/X^100*w g by ring]
    rw [eq]; exact z.trans_eq (by ring)
  have high' := high.trans (mul_le_mul_of_nonneg_left
    (CosteDirecto.ahorro_altos xp1 wn mp (by unfold c; linarith) wc) (mul_nonneg cn mp.le))
  have xx (a : ℝ) (less : a≤ -5) : X^a≤1/X^5 := by
    apply (Real.rpow_le_rpow_of_exponent_le xp1 less).trans_eq
    rw [show (-5:ℝ) = -(5:ℕ) by norm_num,Real.rpow_neg x0.le,Real.rpow_natCast,one_div]
  have cp : 0≤AbundanciaDesdeLaLista.cPrima := by unfold AbundanciaDesdeLaLista.cPrima; positivity
  have ch : 0≤c^(1/6:ℝ) := by unfold c; positivity
  have ha := mul_le_mul_of_nonneg_left (xx _ (by norm_num : (-593/36:ℝ)≤ -5))
    (mul_nonneg (mul_nonneg cn mp.le) ch)
  have ra := mul_le_mul_of_nonneg_left (xx _ (by norm_num : (-89/8:ℝ)≤ -5))
    (mul_nonneg (mul_nonneg cn cp) mp.le)
  have la := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left mp.le (pow_pos x0 5)
    (pow_le_pow_right₀ xp1 (by decide : 5≤100))) (by norm_num : (0:ℝ)≤42)
  have direct := sum_le_sum (s:=I) (fun g _ => (MarcasInicialesReales.subaditiva (B g∪T g) (R g) (Y g)).trans
    (add_le_add_left (MarcasInicialesReales.subaditiva (B g) (T g) (Y g)) _))
  simp only [sum_add_distrib] at direct
  change directas A N K J X≤S N K J B+S N K J T+S N K J R at direct
  unfold perdida
  change _≤_* (M/X^5)
  ring_nf at high' ha rich ra la low' ⊢
  linarith only [direct,low',la,high',ha,rich,ra]
end
end Erdos425.AuditoriaTernas.EstimacionesDeEtapa
end
section
namespace Erdos425.AuditoriaTernas.DescensoDesdeLaLista
open Finset CruceExcepciones ArranqueDesdeLaLista EstimacionesDeEtapa PrimerCorteDeLista AltasDesdeLaLista
open scoped Classical
noncomputable section
def C := max 1 perdida
def tope := AbsorcionEtapa.umbral C
private theorem positivo : 0≤C := le_trans (by norm_num : (0:ℝ)≤1) (le_max_left ..)
theorem brazos (A : Finset ℕ) (N K J : ℕ) (np : 0<N) (lp : 3≤Real.log N)
    (large : 2048≤Real.log (Real.log N)) (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3)
    (jt : (2:ℝ)^J≤256*Real.log (Real.log N)) {X X' : ℝ} (xp : 2≤X) (xB : X≤30*Real.log (Real.log N)) :
    let L := Real.log (N:ℝ)
    let H := ⌊(N:ℝ)^(2/3:ℝ)/L^40⌋₊
    ∀ g∈indices K J,DescensoGrafo.nivel X≤corte N K g ∧
      ∀ e∈grafo A N K g,e.1≤H → e.2≤H → TrasladosDelGrupo.Brazos (grafo A N K g)
        (DescensoGrafo.nivel X') (DescensoGrafo.nivel X) e.1 e.2 := by
  dsimp only
  let L := Real.log (N:ℝ)
  let B := Real.log L
  let M := (N:ℝ)^(2/3:ℝ)
  let Z := DescensoGrafo.nivel X
  have ll : 3≤L := lp
  have lpos : 0<L := by linarith
  have sq (m : ℕ) (hm : m∈banda A N) := (mem_filter.mp hm).2.1
  have depth := amplitud lpos large
  have hB : 2048≤B := large
  have eq : Real.exp L=N := Real.exp_log (by exact_mod_cast np)
  have root : Real.sqrt L≤L/3 := (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans kt
  have xn : X≤L := by nlinarith only [depth,root,xB,hB,sq_nonneg (B-1)]
  have hz : (Z:ℝ)≤Real.exp X := Nat.floor_le (Real.exp_pos _).le
  intro g hg; cases g with
  | none =>
    refine ⟨(by exact_mod_cast hz.trans ((Real.exp_le_exp.mpr xn).trans_eq eq) : Z≤N).trans (by omega : N≤2*N),?_⟩
    have pow30 : (Z:ℝ)≤L^30 := by
      have lt := hz.trans (Real.exp_le_exp.mpr xB)
      rw [show (30:ℝ)*Real.log (Real.log N)=(30:ℕ)*Real.log L by norm_num [L],Real.exp_nat_mul,Real.exp_log lpos] at lt
      exact lt
    have cap (u : ℕ) (hu : u≤⌊M/L^40⌋₊) : (Z*u)^3≤N^2 := by
      have hi : (u:ℝ)≤M/L^40 := (by exact_mod_cast hu : (u:ℝ)≤(⌊M/L^40⌋₊:ℕ)).trans (Nat.floor_le (by dsimp [M]; positivity))
      have ztop := pow30.trans (pow_le_pow_right₀ (by linarith : 1≤L) (by decide : 30≤40))
      have m : (Z:ℝ)*u≤M := (mul_le_mul ztop hi (by positivity) (by positivity)).trans_eq (by field_simp)
      have p := pow_le_pow_left₀ (by positivity) m 3
      dsimp [M] at p; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)] at p; norm_num at p; exact_mod_cast p
    intro e _ u v
    exact TrasladosDelGrupo.brazos_equilibrados (fun m hm => sq _ (mem_filter.mp hm).1) (cap _ u) (cap _ v)
  | some g =>
    obtain ⟨i,j⟩ := g
    have mem : (i,j)∈range (K+1) ×ˢ Icc 4 J := by simpa [indices] using hg
    let t := escala L K i
    have bot : Real.sqrt L≤t := le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))
    have top : t≤L/3 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le K i)) (Real.sqrt_nonneg _)).trans kt
    have dj := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (mem_Icc.mp (mem_product.mp mem).2).2).trans jt
    have xl : X≤t/(2:ℝ)^j := by
      apply (le_div_iff₀ (by positivity)).mpr
      apply (mul_le_mul xB dj (by positivity) (by positivity)).trans
      nlinarith only [depth,bot]
    have cut : Z≤y t j := Nat.floor_mono (Real.exp_le_exp.mpr xl)
    refine ⟨cut,?_⟩
    intro e _ _ _
    apply TrasladosDelGrupo.brazos_adaptativos _ _ cut
    · intro m hm; exact sq _ (mem_filter.mp (mem_filter.mp hm).1).1
    · intro m hm
      have h := (mem_filter.mp (mem_filter.mp hm).1).2
      have pp := grande_primo h.1
      refine ⟨pp,?_⟩
      by_contra! bad
      have z : (grande m:ℝ)≤y t j := by exact_mod_cast bad
      have logz := Real.log_le_log (by exact_mod_cast pp.pos) (z.trans (Nat.floor_le (Real.exp_pos _).le))
      rw [Real.log_exp] at logz
      have dn : t/(2:ℝ)^j≤t := div_le_self ((Real.sqrt_nonneg _).trans bot) (one_le_pow₀ (by norm_num))
      linarith [h.2]
def escalas (b : ℝ) : ℕ→ℝ
  | 0 => b
  | i+1 => 205*Real.log (escalas b i)
private theorem primero (x : ℕ→ℝ) (t : ℝ) (ex : ∃ i, x i<t) :
    ∃ j, x j<t ∧ ∀ k < j,t≤x k := by
  classical
  exact ⟨Nat.find ex,Nat.find_spec ex,fun k hk => le_of_not_gt (Nat.find_min ex hk)⟩
theorem terminal (A : Finset ℕ) (adm : RProductsDistinct 3 A) (N K J : ℕ) (np : 0<N)
    (lp : 3≤Real.log N) (large : ArranqueDesdeLaLista.umbral≤Real.log (Real.log N))
    (kt : (2:ℝ)^K*Real.sqrt (Real.log N)≤Real.log N/3) (jt : (2:ℝ)^J<256*Real.log (Real.log N)) :
    todas A N K J ≤ (c*tope^(1/6:ℝ))*(N:ℝ)^(2/3:ℝ) := by
  let M := (N:ℝ)^(2/3:ℝ)
  let L := Real.log (N:ℝ)
  let B := Real.log L
  let E := grafo A N K
  let y := corte N K
  let G := indices K J
  let H := ⌊M/L^40⌋₊
  have l3 : 3≤L := lp
  have lb : 2048≤B := (le_max_left ..).trans large
  have lpos : 0<L := by linarith
  have mp : 0≤M := by dsimp [M]; positivity
  have obs := ArranqueDesdeLaLista.datos A N K J np lp lb kt jt
  have sq (g) (hg : g∈G) (e) (he : e∈E g) := (mem_filter.mp ((obs g hg).etiquetas _ he)).2.1
  have bd (g) (hg : g∈G) (e) (he : e∈E g) := (mem_filter.mp ((obs g hg).etiquetas _ he)).2.2.2
  have mass0 := ArranqueDesdeLaLista.presupuesto A adm N K J np lp large kt jt
  have state : ∀ g∈G,EtapaIntrinseca.malas (E g) (y g) H (30*B) ⊆MarcasInicialesReales.marcas (E g) (y g) H B (⌈2*L⌉₊:ℝ) :=
    fun g hg => EtapaIntrinseca.primeras lpos (by linarith) rfl (Nat.le_ceil _) (sq g hg) (bd g hg)
  have start : malas A N K J (30*B)≤M/(30*B)^2 := by
    apply le_trans _ mass0; apply sum_le_sum; intro g hg
    exact sum_le_sum_of_subset_of_nonneg (state g hg) (fun e _ _ => mul_nonneg (MarcasInicialesReales.peso_unidad _ _).1 (MarcasInicialesReales.peso_unidad _ _).1)
  let X := escalas (30*B)
  have cx : 0≤C := positivo
  have ub : ∀ i,(∀ j < i,tope≤X j) → X i≤30*B := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro h; have a := AbsorcionEtapa.controles cx (h i (by omega))
      have ant := ih (fun j hj => h j (by omega))
      change 205*Real.log (X i)≤_; linarith [a.1,a.2.1]
  have ex : ∃ i,X i<tope := by
    apply terminacion (by exact le_trans (by norm_num : (0:ℝ)≤205^4) (le_max_left ..))
    intro i h
    have z := AbsorcionEtapa.controles cx h
    change _≤_ ; change 205*Real.log (X i)≤_; linarith [z.1,z.2.1]
  obtain ⟨I,endX,active⟩ := primero X tope ex
  have keep : ∀ i≤I,2≤X i ∧ malas A N K J (X i)≤M/(X i)^2 := by
    intro i; induction i with
    | zero => intro _; exact ⟨by change 2≤30*B; linarith,start⟩
    | succ i ih =>
      intro hi
      have act := active i (by omega)
      have old := ih (by omega)
      have upper := ub i (fun j hj => active j (by omega))
      have ch := costes A adm N K J np lp lb kt jt.le old.1 upper old.2
      have arm := brazos (X':=X (i+1)) A N K J np lp lb kt jt.le old.1 upper
      have per (g) (hg : g∈G) := EtapaIntrinseca.paso (H:=H) (q:=M*pesoGrupo N K g) cx act rfl
        (arm g hg).1 (sq g hg) (arm g hg).2
      have a := sum_le_sum per
      simp only [←mul_sum,sum_add_distrib] at a
      change malas A N K J (X (i+1))≤(1+(⌈200*Real.log (X i)⌉₊:ℝ))*(malas A N K J (X i)+directas A N K J (X i)) at a
      have cmp : malas A N K J (X i)+directas A N K J (X i)≤C*(M/(X i)^2+M/(X i)^5) := by
        have a1 := mul_le_mul_of_nonneg_right (le_max_left 1 perdida) (show 0≤M/(X i)^2 by positivity)
        have xx : 0<X i := by linarith [old.1]
        have a2 := mul_le_mul_of_nonneg_right (le_max_right 1 perdida) (show 0≤M/(X i)^5 by positivity)
        dsimp only [C] at *; linarith only [old.2,ch.2,a1,a2]
      have b := a.trans (mul_le_mul_of_nonneg_left cmp (by positivity))
      refine ⟨(AbsorcionEtapa.controles cx act).1,?_⟩
      apply le_trans _ (AbsorcionEtapa.masa mp cx act)
      linarith only [b]
  have final := keep I le_rfl
  have z := (costes A adm N K J np lp lb kt jt.le final.1 (ub I active) final.2).1
  have cn : 0≤c := by unfold c AltasDesdeLaLista.constante AltasEquilibradas.cB AltasDeLista.absoluto PresupuestoDeLista.cP
                             MomentosDeAltas.cD MomentosDeAltas.cI VentanasMomentos.K; positivity
  apply z.trans
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [final.1] : 0≤X I) endX.le (by norm_num : 0≤(1/6:ℝ))) (mul_nonneg cn mp)
  dsimp only [M] at h; linarith only [h]
end
end Erdos425.AuditoriaTernas.DescensoDesdeLaLista
end
section
namespace Erdos425.AuditoriaTernas.PrimosGlobales
open Finset PrimerCorteDeLista
open scoped Classical
noncomputable section
theorem dos_de_tres {A : Finset ℕ} (inj : RProductsDistinct 3 A) (gr : 5≤A.card)
    : RProductsDistinct 2 A := by
  intro S T hs ht cs ct eq
  have small : (S∪T).card<A.card := by have h := card_union_le S T; omega
  obtain ⟨e,he,out⟩ := exists_mem_notMem_of_card_lt_card small
  have ns : e∉S := fun h => out (mem_union_left _ h)
  have nt : e∉T := fun h => out (mem_union_right _ h)
  have q := inj (insert_subset he hs) (insert_subset he ht)
    (by rw [card_insert_of_notMem ns,cs]) (by rw [card_insert_of_notMem nt,ct])
    (by rw [prod_insert ns,prod_insert nt,eq])
  simpa [Finset.erase_insert ns,Finset.erase_insert nt] using congrArg (fun F : Finset ℕ => F.erase e) q
def grandes (A : Finset ℕ) := A.filter (fun m => 1 < m ∧ m^2 < (grande m)^3)
def cofactor (m : ℕ) := m/grande m
private theorem datos {A : Finset ℕ} {m : ℕ} (hm : m∈grandes A) :
    m∈A ∧ (grande m).Prime ∧ grande m*cofactor m=m ∧ 0<cofactor m ∧ (cofactor m)^3≤ m := by
  have ht := (mem_filter.mp hm).2
  have ne := Nat.nonempty_primeFactors.mpr ht.1
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup _ ne (id : ℕ→ℕ)
  have inpf : grande m∈m.primeFactors := by simpa [grande,eq] using hp
  have div := (Nat.mem_primeFactors.mp inpf).2.1
  have mul : grande m*cofactor m=m := Nat.mul_div_cancel' div
  have pp := (Nat.mem_primeFactors.mp inpf).1
  have co : 0<cofactor m := by
    by_contra! h
    have hc : cofactor m=0 := by omega
    rw [hc,mul_zero] at mul
    omega
  have ss : (grande m)^2*(cofactor m)^2 < (grande m)^2*grande m := calc
    _ = (grande m*cofactor m)^2 := by ring
    _ = m^2 := congrArg (·^2) mul
    _ < (grande m)^3 := ht.2
    _ = _ := by ring
  have low : (cofactor m)^2 < grande m := lt_of_mul_lt_mul_left' ss
  refine ⟨(mem_filter.mp hm).1,pp,mul,co,?_⟩
  calc
    _ = (cofactor m)^2*cofactor m := by ring
    _ ≤ grande m*cofactor m := Nat.mul_le_mul_right _ low.le
    _ = _ := mul
end
end Erdos425.AuditoriaTernas.PrimosGlobales
end
section
namespace Erdos425.AuditoriaTernas.SalidaPorCofactores
open Finset
open scoped Classical
noncomputable section
theorem dividir {A B : Finset ℕ} {d : ℕ} (hd : 0<d) (adm : RProductsDistinct 3 A)
    (incl : ∀ a∈B,d*a∈A) : RProductsDistinct 3 B := by
  let f : ℕ ↪ ℕ := ⟨(d*·),fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h⟩
  intro S T hs ht cs ct eq
  have sub (U : Finset ℕ) (hu : U⊆B) : U.map f⊆A := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact incl a (hu ha)
  have mult (U : Finset ℕ) : (U.map f).prod id=d^U.card*U.prod id := by
    rw [prod_map]
    change (∏ x∈U,d*x)=_
    rw [prod_mul_distrib]; simp
  have same := adm (sub S hs) (sub T ht) (by simpa using cs) (by simpa using ct)
    (by rw [mult,mult,cs,ct,eq])
  exact Finset.map_injective f same
theorem fila_unica {A : Finset ℕ} (adm : RProductsDistinct 2 A) {S : Finset ℕ}
    {T : ℕ→Finset ℕ} (et : ∀ p∈S,∀ b∈T p,p*b∈A)
    (unica : ∀ p∈S,∀ b∈T p,∀ q∈S,∀ c∈T q,p*b=q*c → p=q ∧ b=c)
    {p q b c : ℕ} (hp : p∈S) (hq : q∈S) (hpb : b∈T p) (hpc : c∈T p)
    (hqb : b∈T q) (hqc : c∈T q) (dif : b≠c) : p=q := by
  by_contra np
  have bc : p*b≠q*c := fun h => np (unica _ hp _ hpb _ hq _ hqc h).1
  have cb : p*c≠q*b := fun h => np (unica _ hp _ hpc _ hq _ hqb h).1
  have eq : ({p*b,q*c}:Finset ℕ)={p*c,q*b} := adm
    (by simp [insert_subset_iff,et _ hp _ hpb,et _ hq _ hqc])
    (by simp [insert_subset_iff,et _ hp _ hpc,et _ hq _ hqb]) (by simp [bc]) (by simp [cb])
    (by rw [Finset.prod_pair bc,Finset.prod_pair cb]; dsimp; ring)
  have mem : p*b∈({p*c,q*b}:Finset ℕ) := eq ▸ mem_insert_self _ _
  rcases mem_insert.mp mem with h|h
  · exact dif (unica _ hp _ hpb _ hp _ hpc h).2
  · exact np (unica _ hp _ hpb _ hq _ hqb (mem_singleton.mp h)).1
theorem incidencias (S T : Finset ℕ) (v : ℕ→Finset ℕ) (sub : ∀ p∈S,v p⊆T)
    (unica : ∀ p∈S,∀ q∈S,∀ b∈v p,∀ c∈v p,b∈v q → c∈v q → b≠c → p=q) :
    (∑ p∈S,((v p).card:ℝ)) ≤ S.card+Real.sqrt S.card*T.card := by
  let pares := fun p => (v p).offDiag
  let all := S.sigma pares
  have target : all.image Sigma.snd ⊆ T×ˢT := by
    intro u hu; obtain ⟨⟨p,b,c⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,he⟩ := mem_sigma.mp h
    have z := mem_offDiag.mp he
    exact mem_product.mpr ⟨sub _ hp z.1,sub _ hp z.2.1⟩
  have unique : Set.InjOn Sigma.snd (all : Set ((p:ℕ) × (ℕ×ℕ))) := by
    rintro ⟨p,b,c⟩ hp ⟨q,x,y⟩ hq eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨ps,z⟩ := mem_sigma.mp hp
    obtain ⟨qs,w⟩ := mem_sigma.mp hq
    obtain ⟨pb,pc,bc⟩ := mem_offDiag.mp z
    obtain ⟨qb,qc,_⟩ := mem_offDiag.mp w
    obtain rfl := unica p ps q qs b pb c pc qb qc bc
    rfl
  have size := card_le_card target
  rw [card_image_of_injOn unique,card_product] at size
  change (S.sigma pares).card≤_ at size
  rw [card_sigma] at size
  let f := fun p => (((v p).card-1:ℕ):ℝ)
  have sq : ∀ p,(f p)^2≤((pares p).card:ℝ) := by
    intro p; simp only [pares,offDiag_card]
    dsimp [f]
    cases h : (v p).card with
    | zero => norm_num
    | succ n => simp; push_cast; nlinarith
  have sumSq : ∑ p∈S,(f p)^2≤(T.card:ℝ)^2 := by
    apply (sum_le_sum (fun p _ => sq p)).trans
    exact_mod_cast (by simpa [pow_two] using size : ∑ p∈S,(pares p).card≤T.card^2)
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ : ℕ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have top : (∑ p∈S,f p)≤Real.sqrt S.card*T.card := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact cs.trans (mul_le_mul_of_nonneg_left sumSq (by positivity))
  have per (p : ℕ) : ((v p).card:ℝ)≤1+f p := by
    dsimp [f]; exact_mod_cast (by omega : (v p).card≤1+((v p).card-1))
  have h := sum_le_sum (s:=S) (fun p _ => per p)
  rw [sum_add_distrib] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,top]
end
end Erdos425.AuditoriaTernas.SalidaPorCofactores
end
section
namespace Erdos425.AuditoriaTernas.CuadradosGlobales
open Finset PrimerCorteDeLista
open scoped Classical
noncomputable section
def base (m : ℕ) := (Nat.sq_mul_squarefree m).choose
def raiz (m : ℕ) := (Nat.sq_mul_squarefree m).choose_spec.choose
theorem descomp (m : ℕ) : raiz m^2*base m=m ∧ Squarefree (base m) :=
  (Nat.sq_mul_squarefree m).choose_spec.choose_spec
def Local (C : ℝ) : Prop := ∀ N : ℕ,∀ A : Finset ℕ,RProductsDistinct 3 A →
  (∀ a∈A,Squarefree a ∧ N<2*a ∧ a≤N ∧ (grande a)^3≤N^2) → (A.card:ℝ)≤C*(N:ℝ)^(2/3:ℝ)
private theorem hereda {A D : Finset ℕ} (adm : RProductsDistinct 3 A) (sub : D⊆A) :
    RProductsDistinct 3 D := fun _ _ hs ht => adm (hs.trans sub) (ht.trans sub)
theorem prefijo {C : ℝ} (cp : 0≤C) (loc : Local C) (n : ℕ) (A : Finset ℕ)
    (adm : RProductsDistinct 3 A) (ran : ∀ a∈A,0<a ∧ a≤n ∧ Squarefree a ∧ (grande a)^3≤a^2) :
    (A.card:ℝ)≤4*C*(n:ℝ)^(2/3:ℝ) := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases nz : n=0
    · subst n; have emp : A=∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => by have z := ran a ha; omega)
      simp [emp]
    let F := A.filter (fun a => n<2*a)
    let D := A.filter (fun a => 2*a≤n)
    have z := loc n F (hereda adm (filter_subset _ _)) (by
      intro a ha; obtain ⟨h,k⟩ := mem_filter.mp ha; have t := ran _ h
      exact ⟨t.2.2.1,k,t.2.1,t.2.2.2.trans (Nat.pow_le_pow_left t.2.1 _)⟩)
    have u := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero nz) (by decide)) D (hereda adm (filter_subset _ _)) (by
      intro a ha; obtain ⟨h,k⟩ := mem_filter.mp ha; have t := ran _ h
      exact ⟨t.1,(Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by omega),t.2.2⟩)
    have sub : A⊆F∪D := by
      intro a ha; rcases lt_or_ge n (2*a) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    have both : (A.card:ℝ)≤F.card+D.card := by exact_mod_cast (card_le_card sub).trans (card_union_le ..)
    have q : ((n/2:ℕ):ℝ)≤(n:ℝ)*(1/2) := by
      have t : (n/2)*2≤n := Nat.div_mul_le_self _ _
      exact (show ((n/2:ℕ):ℝ)*2≤(n:ℝ) by exact_mod_cast t) |> fun h => by linarith
    have half : (1/2:ℝ)^(2/3:ℝ)≤3/4 := by
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤1/2)]; norm_num
    have small := Real.rpow_le_rpow (Nat.cast_nonneg _) q (by norm_num : 0≤(2/3:ℝ))
    rw [Real.mul_rpow (Nat.cast_nonneg n) (by norm_num)] at small
    have v := small.trans (mul_le_mul_of_nonneg_left half (by positivity))
    have w := mul_le_mul_of_nonneg_left v (show 0≤4*C by positivity)
    linarith only [both,z,u,w]
def serie := ∑' s : ℕ,(s:ℝ)^(-4/3:ℝ)
def pequenos (A : Finset ℕ) := A.filter (fun m => (grande (base m))^3≤(base m)^2)
theorem fibras {C : ℝ} (cp : 0≤C) (loc : Local C) (n : ℕ) (A : Finset ℕ)
    (adm : RProductsDistinct 3 A) (ran : A⊆Icc 1 n) :
    ((pequenos A).card:ℝ)≤(4*C*serie)*(n:ℝ)^(2/3:ℝ) := by
  let F := pequenos A
  let I := Icc 1 n
  let D := fun s => F.filter (fun m => raiz m=s)
  have props (m : ℕ) (hm : m∈F) : 0<raiz m ∧ raiz m≤n ∧ 0<base m := by
    have a := mem_Icc.mp (ran (mem_filter.mp hm).1)
    have id := (descomp m).1
    have bp := Nat.pos_of_ne_zero (descomp m).2.ne_zero
    have sp : 0<raiz m := by
      by_contra! h
      have z : raiz m=0 := by omega
      simp [z] at id
      omega
    have ss := Nat.le_self_pow (n:=2) (by decide : 2≠0) (a:=raiz m)
    exact ⟨sp,(ss.trans ((Nat.le_mul_of_pos_right _ bp).trans (id.le.trans a.2))),bp⟩
  have per (s : ℕ) (hs : s∈I) : ((D s).card:ℝ)≤(4*C*(n:ℝ)^(2/3:ℝ))*(s:ℝ)^(-4/3:ℝ) := by
    have sp := (mem_Icc.mp hs).1
    let T := (D s).image base
    have eq (m : ℕ) (hm : m∈D s) : s^2*base m=m := by simpa only [(mem_filter.mp hm).2] using (descomp m).1
    have sa (b : ℕ) (hb : b∈T) : s^2*b∈A := by
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hb; rw [eq m hm]; exact (mem_filter.mp (mem_filter.mp hm).1).1
    have h := prefijo cp loc (n/s^2) T (SalidaPorCofactores.dividir (pow_pos sp _) adm sa) (by
      intro b hb; obtain ⟨m,hm,rfl⟩ := mem_image.mp hb
      have fm := (mem_filter.mp hm).1
      refine ⟨(props m fm).2.2,(Nat.le_div_iff_mul_le (pow_pos sp _)).mpr ?_,(descomp m).2,(mem_filter.mp fm).2⟩
      rw [mul_comm,eq m hm]; exact (mem_Icc.mp (ran (mem_filter.mp fm).1)).2)
    have count : T.card=(D s).card := card_image_of_injOn (fun m hm a ha h =>
      (eq m hm).symm.trans ((congrArg (s^2*·) h).trans (eq a ha)))
    rw [count] at h
    have sr : 0<(s:ℝ) := by exact_mod_cast sp
    have cap : ((n/s^2:ℕ):ℝ)≤(n:ℝ)/(s:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n (s^2))
    apply h.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) cap (by norm_num : 0≤(2/3:ℝ))) (by positivity)).trans_eq _)
    rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity),←Real.rpow_natCast_mul sr.le]
    rw [show (-4/3:ℝ)= -(4/3:ℝ) by ring,Real.rpow_neg sr.le]
    norm_num; ring
  have part := sum_fiberwise_of_maps_to (s:=F) (t:=I) (g:=raiz)
    (fun m hm => mem_Icc.mpr ⟨(props m hm).1,(props m hm).2.1⟩) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at part
  have s := sum_le_sum per
  rw [←mul_sum] at s
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-4/3:ℝ)< -1)).sum_le_tsum I (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have up := mul_le_mul_of_nonneg_left h (show 0≤4*C*(n:ℝ)^(2/3:ℝ) by positivity)
  change ∑ s∈I,((D s).card:ℝ)=(F.card:ℝ) at part
  rw [part] at s
  change _≤(4*C*serie)*_ ; change _≤(4*C*_)*serie at up
  linarith only [s,up]
end
end Erdos425.AuditoriaTernas.CuadradosGlobales
end
section
namespace Erdos425.AuditoriaTernas.BandaLocalCompleta
open Finset CruceExcepciones PrimerCorteDeLista AltasDesdeLaLista ArranqueDesdeLaLista EstimacionesDeEtapa
open scoped Classical
noncomputable section
def constante := EntradaDesdeLaLista.costeCerca+EntradaDesdeLaLista.costeRara+
    (8/3:ℝ)*(c*DescensoDesdeLaLista.tope^(1/6:ℝ))
theorem banda_grande (A : Finset ℕ) (adm : RProductsDistinct 3 A) (N : ℕ) (np : 0<N)
    (lp : 3≤Real.log N) (large : ArranqueDesdeLaLista.umbral≤Real.log (Real.log N))
    (sq : ∀ m∈A,Squarefree m) (band : ∀ m∈A,N<2*m ∧ m≤N)
    (lim : ∀ m∈A,(grande m:ℝ)≤(N:ℝ)^(2/3:ℝ)) :
    (A.card:ℝ)≤constante*(N:ℝ)^(2/3:ℝ) := by
  let L := Real.log (N:ℝ)
  let B := Real.log L
  let M := Real.exp (2*L/3)
  let F := equilibradas A L
  let G := grandes A L
  have l3 : 3≤L := lp
  have ll : 0<L := by linarith
  have lb : 2048≤B := (le_max_left ..).trans large
  have nn : 0<(N:ℝ) := by exact_mod_cast np
  have eqN := Real.exp_log nn
  have n2 : 2≤N := by by_contra! h; interval_cases N <;> norm_num at lp
  have mm : M=(N:ℝ)^(2/3:ℝ) := by rw [Real.rpow_def_of_pos nn]; dsimp [M,L]; congr 1; ring
  have ba : banda A N=A := filter_eq_self.mpr (fun m hm => ⟨sq m hm,band m hm⟩)
  obtain ⟨K,J,kt,kt',jb,jt⟩ := malla_completa ll lb
  let t := escala L K
  let I := range (K+1) ×ˢ Icc 4 J
  let D := G \ EntradaDesdeLaLista.asignadas G L K J
  let Z := fun g : ℕ×ℕ => grupo G M (t g.1) g.2
  let f := fun g : ℕ×ℕ => (K-g.1,g.2)
  have filterG : G.filter (fun m => (grande m:ℝ)≤M)=G :=
    filter_eq_self.mpr (fun m h => (lim m (mem_filter.mp h).1).trans_eq mm.symm)
  have lost := EntradaDesdeLaLista.descartadas A adm N K J np lp lb kt' jb jt.le
  dsimp only at lost; rw [ba] at lost
  change (((G.filter (fun m => (grande m:ℝ)≤M)) \ _).card:ℝ)≤_ at lost
  rw [filterG] at lost
  have ge (m : ℕ) (hm : m∈G) := (mem_filter.mp hm).2
  have small (m : ℕ) (hm : m∈F) (p : ℕ) (hp : p∈m.primeFactors) : p^3≤N := by
    have pl : p≤grande m := le_sup (s:=m.primeFactors) (f:=id) hp
    have pp := (Nat.mem_primeFactors.mp hp).1
    have q := (Real.log_le_log (by exact_mod_cast pp.pos : 0<(p:ℝ)) (by exact_mod_cast pl)).trans (mem_filter.mp hm).2
    have r := Real.exp_le_exp.mpr (by push_cast; linarith only [q] : (3:ℕ)*Real.log (p:ℝ)≤L)
    rw [Real.exp_nat_mul,Real.exp_log (by exact_mod_cast pp.pos),eqN] at r; exact_mod_cast r
  have bal := RepartoPrimos.masa_grupo_equilibrado F n2 (fun m hm => sq _ (mem_filter.mp hm).1)
    (fun m hm => (band m (mem_filter.mp hm).1).2) small
  have exacta (g : ℕ×ℕ) (hg : g∈I) :
      masaDe (grafo A N K (some g)) (corte N K (some g))=(Z g).card := by
    obtain ⟨i,j⟩ := g
    change masaDe (TrasladosDelGrupo.adaptativo (grupo (grandes (banda A N) L) M (t i) j) grande (y (t i) j)) _=_
    rw [ba]
    have tp : t i≤L/3 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (Nat.sub_le K i)) (Real.sqrt_nonneg _)).trans kt
    have nt : 0≤t i := by dsimp [t,escala]; positivity
    have cut : (y (t i) j:ℝ)≤Real.exp (L/3) := (Nat.floor_le (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr ((div_le_self nt (one_le_pow₀ (by norm_num))).trans tp))
    apply MasaInicialDeLista.grupo
    · intro m hm; exact sq _ (mem_filter.mp (mem_filter.mp hm).1).1
    · intro m hm
      have h := ge _ (mem_filter.mp hm).1
      have ne := Nat.nonempty_primeFactors.mpr h.1
      obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup _ ne (id : ℕ→ℕ)
      have pf : grande m∈m.primeFactors := by simpa [grande,eq] using hp
      refine ⟨pf,?_⟩
      have zz := cut.trans_lt ((Real.exp_lt_exp.mpr h.2).trans_eq (Real.exp_log (by exact_mod_cast (grande_primo h.1).pos)))
      exact_mod_cast zz
  have terminal := DescensoDesdeLaLista.terminal A adm N K J np lp large kt jt
  have W : (3/8:ℝ)*F.card+(∑ g∈I,((Z g).card:ℝ))≤todas A N K J := by
    unfold todas S; rw [suma_indices]
    apply add_le_add _ (le_of_eq (sum_congr rfl (fun g hg => (exacta g hg).symm)))
    simpa only [grafo,corte,ba,masaDe,TrasladosDelGrupo.equilibrado,PreimagenesEtapa.masa] using bal
  have sub : A⊆(F∪D)∪I.biUnion Z := by
    intro m hm
    by_cases ef : m∈F
    · exact mem_union_left _ (mem_union_left _ ef)
    have gt : L/3<Real.log (grande m) := lt_of_not_ge (fun h => ef (mem_filter.mpr ⟨hm,h⟩))
    have m1 : 1 < m := by
      by_contra! x; interval_cases m <;> norm_num [grande] at gt <;> linarith
    have gm : m∈G := mem_filter.mpr ⟨hm,m1,gt⟩
    by_cases d : m∈EntradaDesdeLaLista.asignadas G L K J
    · apply mem_union_right
      obtain ⟨g,hg,hz⟩ := mem_biUnion.mp d
      have i := mem_range.mp (mem_product.mp hg).1
      have mem : (K-g.1,g.2)∈I := mem_product.mpr ⟨mem_range.mpr (by omega),(mem_product.mp hg).2⟩
      exact mem_biUnion.mpr ⟨_,mem,by simpa [Z,t,escala,Nat.sub_sub_self (by omega : g.1≤K)] using hz⟩
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨gm,d⟩))
  have h : A.card≤F.card+D.card+∑ g∈I,(Z g).card :=
    (card_le_card sub).trans ((card_union_le ..).trans (add_le_add (card_union_le ..) (card_biUnion_le ..)))
  have card : (A.card:ℝ)≤F.card+D.card+∑ g∈I,((Z g).card:ℝ) := by exact_mod_cast h
  have sn : 0≤∑ g∈I,((Z g).card:ℝ) := sum_nonneg (fun g _ => Nat.cast_nonneg _)
  change (D.card:ℝ)≤_ at lost
  unfold constante; linarith only [card,lost,W.trans terminal,sn]
def absoluto := max (max 0 constante) (Real.exp 3+Real.exp (Real.exp ArranqueDesdeLaLista.umbral))
theorem local_completo : CuadradosGlobales.Local absoluto := by
  intro N A adm ran
  by_cases nz : N=0
  · subst N
    have emp : A=∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => by have z := ran a ha; omega)
    simp [emp]
  have np := Nat.pos_of_ne_zero nz
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have one : 1≤(N:ℝ) := by exact_mod_cast np
  let L := Real.log (N:ℝ)
  have z := Real.exp_log nr
  have cheap (cap : (N:ℝ)≤absoluto) : (A.card:ℝ)≤absoluto*(N:ℝ)^(2/3:ℝ) := by
    have s : A⊆Icc 1 N := by
      intro a ha; obtain ⟨_,lo,hi,_⟩ := ran a ha; exact mem_Icc.mpr ⟨by omega,hi⟩
    have le : (A.card:ℝ)≤N := by exact_mod_cast (by simpa using card_le_card s : A.card≤N)
    exact (le.trans cap).trans (le_mul_of_one_le_right (nr.le.trans cap) (Real.one_le_rpow one (by norm_num)))
  by_cases lp : 3≤L
  · by_cases lb : ArranqueDesdeLaLista.umbral≤Real.log L
    · have b := banda_grande A adm N np lp lb (fun a ha => (ran a ha).1)
        (fun a ha => ⟨(ran a ha).2.1,(ran a ha).2.2.1⟩) (fun a ha => by
          apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
          rw [←Real.rpow_mul_natCast nr.le]; norm_num; exact_mod_cast (ran a ha).2.2.2)
      exact b.trans (mul_le_mul_of_nonneg_right ((le_max_right 0 constante).trans (le_max_left ..)) (by positivity))
    · have logcap := Real.exp_le_exp.mpr (le_of_not_ge lb)
      rw [Real.exp_log (by linarith : 0<L)] at logcap
      apply cheap
      exact ((z.symm.le.trans (Real.exp_le_exp.mpr logcap)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)).trans (le_max_right ..)
  · apply cheap
    exact ((z.symm.le.trans (Real.exp_le_exp.mpr (le_of_not_ge lp))).trans (le_add_of_nonneg_right (Real.exp_pos _).le)).trans (le_max_right ..)
end
end Erdos425.AuditoriaTernas.BandaLocalCompleta
end
section
namespace Erdos425.AuditoriaTernas.CofactoresCortos
open Finset
open scoped Classical
noncomputable section
theorem armonica (h : ℕ) : ∑ b∈Icc 1 h,1/Real.sqrt b≤2*Real.sqrt h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Icc_succ_top (by omega : 1≤h+1)]
    push_cast
    let x := Real.sqrt (h:ℝ)
    let z := Real.sqrt ((h:ℝ)+1)
    have xp : 0≤x := Real.sqrt_nonneg _
    have zp : 0<z := Real.sqrt_pos.mpr (by positivity)
    have sq := Real.sq_sqrt (show 0≤(h:ℝ)+1 by positivity)
    have sq' := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) h)
    have id : (z-x)*(z+x)=1 := by dsimp [z,x]; nlinarith only [sq,sq']
    have le : x≤z := Real.sqrt_le_sqrt (by linarith)
    have bound : 1/z≤2*(z-x) := (div_le_iff₀ zp).mpr (by nlinarith only [id,mul_self_nonneg (z-x)])
    change _≤2*z
    change _≤2*x at ih
    change _+1/z≤_
    linarith only [ih,bound]
theorem cantidad (T : Finset ℕ) (U n : ℕ) (up : 0<U)
    (rep : ∀ m∈T,∃ s b : ℕ,0<s ∧ 0<b ∧ b^2≤U ∧ m=s^2*b ∧ U*m≤2*n) :
    (T.card:ℝ)≤2*Real.sqrt (2*n/U)*Real.sqrt (Real.sqrt U) := by
  let h := Nat.sqrt U
  let B := Icc 1 h
  let c := Real.sqrt ((2:ℝ)*n/U)
  let F := fun b : ℕ => Icc 1 ⌊c/Real.sqrt b⌋₊
  let pairs := B.sigma F
  let f := fun q : (b : ℕ) × ℕ => q.2^2*q.1
  have sub : T⊆pairs.image f := by
    intro m hm; obtain ⟨s,b,sp,bp,bu,rfl,lim⟩ := rep m hm
    have bu' : b≤h := Nat.le_sqrt.mpr (by simpa [pow_two] using bu)
    have br : 0<(b:ℝ) := by exact_mod_cast bp
    have ur : 0<(U:ℝ) := by exact_mod_cast up
    have cap : (U:ℝ)*((s:ℝ)^2*b)≤2*(n:ℝ) := by exact_mod_cast lim
    have ss : (s:ℝ)*Real.sqrt b≤c := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow,Real.sq_sqrt br.le]; exact (le_div_iff₀ ur).mpr (by linarith only [cap])
    exact mem_image.mpr ⟨⟨b,s⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨bp,bu'⟩,
      mem_Icc.mpr ⟨sp,Nat.le_floor ((le_div_iff₀ (Real.sqrt_pos.mpr br)).mpr ss)⟩⟩,rfl⟩
  have bound : (T.card:ℝ)≤∑ b∈B,((F b).card:ℝ) := by
    exact_mod_cast (by simpa only [pairs,card_sigma] using (card_le_card sub).trans card_image_le : T.card≤∑ b∈B,(F b).card)
  have cc : 0≤c := Real.sqrt_nonneg _
  have per (b : ℕ) (_ : b∈B) : ((F b).card:ℝ)≤c*(1/Real.sqrt b) := by
    simpa [F,div_eq_mul_inv] using Nat.floor_le (div_nonneg cc (Real.sqrt_nonneg (b:ℝ)))
  have z := bound.trans (sum_le_sum per)
  rw [←mul_sum] at z
  have hh : (h:ℝ)≤Real.sqrt U := by
    apply Real.le_sqrt_of_sq_le; exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le U : h^2≤U)
  have fin := mul_le_mul_of_nonneg_left (armonica h) cc
  have uu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (show 0≤2*c by positivity)
  change _≤2*c*_ ; linarith only [z,fin,uu]
theorem caja {A : Finset ℕ} (adm : RProductsDistinct 2 A) (F : Finset ℕ) (sub : F⊆A)
    (U n : ℕ) (up : 0<U) (p c : ℕ→ℕ)
    (datos : ∀ m∈F,0<p m ∧ p m≤U ∧ p m*c m=m ∧
      ∃ s b : ℕ,0<s ∧ 0<b ∧ b^2≤U ∧ c m=s^2*b ∧ U*c m≤2*n) :
    (F.card:ℝ)≤U+4*Real.sqrt n*(U:ℝ)^(1/4:ℝ) := by
  let S := F.image p
  let T := F.image c
  let row := fun q => (F.filter (fun m => p m=q)).image c
  have occurs {q b : ℕ} (h : b∈row q) : q*b∈F ∧ p (q*b)=q ∧ c (q*b)=b := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨f,eq⟩ := mem_filter.mp hm
    have id := (datos m f).2.2.1
    rw [←eq,id]; exact ⟨f,rfl,rfl⟩
  have x (q : ℕ) (hq : q∈S) (b : ℕ) (hb : b∈row q) := sub (occurs hb).1
  have inj (q : ℕ) (_ : q∈S) (b : ℕ) (hb : b∈row q) (r : ℕ) (_ : r∈S) (d : ℕ) (hd : d∈row r)
      (eq : q*b=r*d) : q=r ∧ b=d := by
    obtain ⟨_,a,c1⟩ := occurs hb; obtain ⟨_,z,c2⟩ := occurs hd
    exact ⟨a.symm.trans ((congrArg p eq).trans z),c1.symm.trans ((congrArg c eq).trans c2)⟩
  have bound := SalidaPorCofactores.incidencias S T row (fun q _ => (image_subset_image (f:=c) (filter_subset _ _)))
    (fun q hq r hr b bq d dq br dr neq => SalidaPorCofactores.fila_unica adm x inj hq hr bq dq br dr neq)
  have sizes (q : ℕ) : (row q).card=(F.filter (fun m => p m=q)).card := by
    apply card_image_of_injOn; intro a ha b hb eq
    obtain ⟨ha,pa⟩ := mem_filter.mp ha; obtain ⟨hb,pb⟩ := mem_filter.mp hb
    exact (datos a ha).2.2.1.symm.trans ((by rw [pa,pb,eq] : p a*c a=p b*c b).trans (datos b hb).2.2.1)
  simp_rw [sizes] at bound
  have part := sum_fiberwise_of_maps_to (s:=F) (t:=S) (g:=p) (fun m hm => mem_image_of_mem _ hm) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at part; rw [part] at bound
  have limS : S⊆Icc 1 U := by intro q h; obtain ⟨m,hm,rfl⟩ := mem_image.mp h; exact mem_Icc.mpr ⟨(datos m hm).1,(datos m hm).2.1⟩
  have su : (S.card:ℝ)≤U := by exact_mod_cast (by simpa using card_le_card limS : S.card≤U)
  have tt := cantidad T U n up (by intro m h; obtain ⟨m,hm,rfl⟩ := mem_image.mp h; exact (datos m hm).2.2.2)
  have ur : 0<(U:ℝ) := by exact_mod_cast up
  have sqr : Real.sqrt (Real.sqrt U)=(U:ℝ)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ur.le]; norm_num
  have id : Real.sqrt U*(2*Real.sqrt (2*n/U)*Real.sqrt (Real.sqrt U))=
      (2*Real.sqrt 2)*Real.sqrt n*(U:ℝ)^(1/4:ℝ) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤2),sqr]; field_simp [(Real.sqrt_pos.mpr ur).ne']
  have coef : 2*Real.sqrt 2≤4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  apply bound.trans (add_le_add su _)
  exact (mul_le_mul (Real.sqrt_le_sqrt su) tt (by positivity) (Real.sqrt_nonneg _)).trans
    (id.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef (Real.sqrt_nonneg _)) (by positivity)))
end
end Erdos425.AuditoriaTernas.CofactoresCortos
end
section
namespace Erdos425.AuditoriaTernas.ReductorGlobal
open Finset CuadradosGlobales PrimerCorteDeLista
open scoped Classical
noncomputable section
private theorem sumar (A : Finset ℕ) (adm : RProductsDistinct 2 A) (n : ℕ) (p c : ℕ→ℕ)
    (U : ℕ) (F : Finset ℕ) (sub : F⊆A)
    (rep : ∀ m∈F,0 < p m ∧ p m ≤ U ∧ p m*c m=m ∧ m ≤ n ∧
      ∃ s b : ℕ,0 < s ∧ 0 < b ∧ b^2 < p m ∧ c m=s^2*b) :
    (F.card:ℝ) ≤ 2*U+40*Real.sqrt n*(U:ℝ)^(1/4:ℝ) := by
  induction U using Nat.strong_induction_on generalizing F with
  | h U ih =>
    by_cases z : U=0
    · subst U; have emp : F=∅ := eq_empty_iff_forall_notMem.mpr (fun m hm => by have := rep m hm; omega)
      simp [emp]
    have up := Nat.pos_of_ne_zero z
    let G := F.filter (fun m => U < 2*p m)
    let D := F.filter (fun m => 2*p m ≤ U)
    have caja := CofactoresCortos.caja adm G ((filter_subset _ _).trans sub) U n up p c (by
      intro m hm; obtain ⟨h,lo⟩ := mem_filter.mp hm
      obtain ⟨pp,pu,id,mn,s,b,sp,bp,bb,eq⟩ := rep m h
      refine ⟨pp,pu,id,s,b,sp,bp,bb.le.trans pu,eq,?_⟩
      have a := Nat.mul_le_mul_right (c m) lo.le; have b := Nat.mul_le_mul_left 2 mn
      nlinarith only [a,b,congrArg (2*·) id])
    have d := ih (U/2) (Nat.div_lt_self up (by decide)) D ((filter_subset _ _).trans sub) (by
      intro m hm; obtain ⟨h,small⟩ := mem_filter.mp hm; have r := rep m h
      exact ⟨r.1,(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega),r.2.2⟩)
    have all : F⊆D∪G := by
      intro m hm; rcases le_or_gt (2*p m) U with lo|hi
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,lo⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm,hi⟩)
    have count : (F.card:ℝ) ≤ D.card+G.card := by exact_mod_cast (card_le_card all).trans (card_union_le ..)
    have half : ((U/2:ℕ):ℝ) ≤ (U:ℝ)*(1/2) := by
      have b : ((U/2:ℕ):ℝ)*2 ≤ (U:ℝ) := by exact_mod_cast Nat.div_mul_le_self U 2
      linarith
    have root : (1/2:ℝ)^(1/4:ℝ) ≤ 9/10 := by
      apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) half (by norm_num : 0 ≤ (1/4:ℝ))
    rw [Real.mul_rpow (Nat.cast_nonneg U) (by norm_num)] at h
    have red := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left root (by positivity)))
      (show 0 ≤ 40*Real.sqrt n by positivity)
    linarith only [d,caja,count,half,red]
def restantes (A : Finset ℕ) := (A \ PrimosGlobales.grandes A) \ pequenos A
theorem excepciones (A : Finset ℕ) (adm : RProductsDistinct 2 A) (n : ℕ) (ran : A⊆Icc 1 n) :
    ((restantes A).card:ℝ)  ≤  42*(n:ℝ)^(2/3:ℝ) := by
  let F := restantes A
  let p := fun m => grande (base m)
  let c := fun m => m/p m
  let M := (n:ℝ)^(2/3:ℝ)
  have sub : F⊆A := sdiff_subset.trans sdiff_subset
  have h := sumar A adm n p c ⌊M⌋₊ F sub (by
    intro m hm; have ma := sub hm
    obtain ⟨u,out⟩ := mem_sdiff.mp hm
    have noG := (mem_sdiff.mp u).2
    have large : (base m)^2  <  (p m)^3 := lt_of_not_ge (fun h => out (mem_filter.mpr ⟨ma,h⟩))
    have a1 : 1  <  base m := by
      by_contra! z; interval_cases e : base m <;> simp [p,e,grande] at large
    have pp := grande_primo a1
    have pf : p m∈(base m).primeFactors := by
      obtain ⟨r,hr,e⟩ := exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr a1) (id : ℕ→ℕ)
      simpa [p,grande,e] using hr
    have mlim := mem_Icc.mp (ran ma)
    have de := (descomp m).1
    have sp : 0 < raiz m := by
      by_contra! r; have z : raiz m=0 := by omega
      simp [z] at de; omega
    have m1 : 1  <  m := lt_of_lt_of_le a1 ((Nat.le_mul_of_pos_left _ (pow_pos sp 2)).trans_eq de)
    have pg : (grande m)^3 ≤ m^2 := le_of_not_gt (fun h => noG (mem_filter.mpr ⟨ma,m1,h⟩))
    have am : base m ∣ m := ⟨raiz m^2,de.symm.trans (mul_comm _ _)⟩
    have maxp : p m ≤ grande m := le_sup (s:=m.primeFactors) (f:=id) (Nat.primeFactors_mono am (by omega) pf)
    have lim : (p m:ℝ) ≤ M := by
      apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by dsimp [M]; positivity)
      dsimp [M]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
      exact_mod_cast (Nat.pow_le_pow_left maxp 3).trans (pg.trans (Nat.pow_le_pow_left mlim.2 2))
    have div := (Nat.mem_primeFactors.mp pf).2.1
    let b := base m/p m
    have id : p m*b=base m := Nat.mul_div_cancel' div
    have bp : 0 < b := by
      by_contra! q
      have zero : b = 0 := Nat.eq_zero_of_le_zero q
      rw [zero, Nat.mul_zero] at id
      omega
    have small : b^2 < p m := by
      apply Nat.lt_of_mul_lt_mul_left (a := (p m)^2)
      calc
        _ = (p m*b)^2 := by ring
        _ = (base m)^2 := congrArg (·^2) id
        _  <  (p m)^3 := large
        _ = _ := by ring
    have mrep : p m*(raiz m^2*b)=m := calc
      _ = raiz m^2*(p m*b) := by ring
      _ = _ := (congrArg (raiz m^2*·) id).trans de
    have cq : c m=raiz m^2*b := Nat.div_eq_of_eq_mul_right pp.pos mrep.symm
    exact ⟨pp.pos,Nat.le_floor lim,by rw [cq]; exact mrep,mlim.2,raiz m,b,sp,bp,small,cq⟩)
  have up : (⌊M⌋₊:ℝ) ≤ M := Nat.floor_le (by dsimp [M]; positivity)
  have high := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) up (by norm_num : 0 ≤ (1/4:ℝ))) (show 0 ≤ 40*Real.sqrt n by positivity)
  have id : Real.sqrt n*M^(1/4:ℝ)=M := by
    rw [Real.sqrt_eq_rpow]; dsimp [M]; rw [←Real.rpow_mul (Nat.cast_nonneg _),←Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num)]; norm_num
  change _ ≤ 42*M
  linarith only [h,up,high,congrArg (40*·) id]
end
end Erdos425.AuditoriaTernas.ReductorGlobal
end
section
open Finset Erdos425
open scoped Classical
namespace CrossBandSmoothRPD3
noncomputable section
def grande (m : ℕ) : ℕ := m.primeFactors.sup id
def cofactor (m : ℕ) : ℕ := m / grande m
def grandes (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun m => 1 < m ∧ m ^ 2 < (grande m) ^ 3)
theorem grandes_data {A : Finset ℕ} {m : ℕ} (hm : m ∈ grandes A) :
    m ∈ A ∧ (grande m).Prime ∧ grande m * cofactor m = m ∧ 0 < cofactor m ∧
      (cofactor m) ^ 3 ≤ m := by
  have ht := (mem_filter.mp hm).2
  have ne := Nat.nonempty_primeFactors.mpr ht.1
  obtain ⟨p, hp, eq⟩ := exists_mem_eq_sup _ ne (id : ℕ → ℕ)
  have inpf : grande m ∈ m.primeFactors := by simpa [grande, eq] using hp
  have div := (Nat.mem_primeFactors.mp inpf).2.1
  have mul : grande m * cofactor m = m := Nat.mul_div_cancel' div
  have pp := (Nat.mem_primeFactors.mp inpf).1
  have co : 0 < cofactor m := by
    by_contra! h
    have hc : cofactor m = 0 := by omega
    rw [hc, mul_zero] at mul
    omega
  have ss : (grande m) ^ 2 * (cofactor m) ^ 2 < (grande m) ^ 2 * grande m := calc
    _ = (grande m * cofactor m) ^ 2 := by ring
    _ = m ^ 2 := congrArg (· ^ 2) mul
    _ < (grande m) ^ 3 := ht.2
    _ = _ := by ring
  have low : (cofactor m) ^ 2 < grande m := lt_of_mul_lt_mul_left' ss
  refine ⟨(mem_filter.mp hm).1, pp, mul, co, ?_⟩
  calc
    _ = (cofactor m) ^ 2 * cofactor m := by ring
    _ ≤ grande m * cofactor m := Nat.mul_le_mul_right _ low.le
    _ = _ := mul
theorem not_grandes_of_residual {n m : ℕ} (hm : 1 < m) (hmn : m ≤ n)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3))
    (h3 : ¬ ∃ d : ℕ, d ∣ m ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      ((m / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ¬ (m ^ 2 < (grande m) ^ 3) := by
  intro hbig
  have hmem : m ∈ grandes ({m} : Finset ℕ) := by
    rw [grandes, mem_filter, mem_singleton]
    exact ⟨rfl, hm, hbig⟩
  obtain ⟨_hmA, hp, hmul, hcpos, hc3⟩ := grandes_data hmem
  have hc3n : (cofactor m : ℝ) ^ 3 ≤ (n : ℝ) := by
    have h1 : ((cofactor m : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hc3
    have h2' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hcle : (cofactor m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) h0
    rw [hcube]
    exact hc3n
  have hpdiv : grande m ∣ m := ⟨cofactor m, hmul.symm⟩
  have hcdiv : cofactor m ∣ m := ⟨grande m, by rw [mul_comm]; exact hmul.symm⟩
  have hp_le : (grande m : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    h2 (grande m) hp hpdiv
  refine h3 ⟨cofactor m, hcdiv, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  · have hco : m / cofactor m = grande m := by
      have h := Nat.mul_div_cancel_left (grande m) hcpos
      rw [mul_comm (cofactor m) (grande m), hmul] at h
      exact h
    rw [hco]
    linarith
theorem grandes_eq_empty_of_residual {n : ℕ} (A : Finset ℕ)
    (h1 : ∀ a ∈ A, n / 2 < a ∧ a ≤ n)
    (h2 : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3))
    (h3 : ∀ a ∈ A, ¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    grandes A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hA : a ∈ A := (mem_filter.mp ha).1
  have hlt : 1 < a := (mem_filter.mp ha).2.1
  have hle : a ≤ n := (h1 a hA).2
  exact not_grandes_of_residual hlt hle (h2 a hA) (h3 a hA) (mem_filter.mp ha).2.2
end
end CrossBandSmoothRPD3
end
namespace OMA.R4H1Residual
open Finset Erdos425
open Erdos425.AuditoriaTernas
open scoped Classical
noncomputable section
def Residual (n a : ℕ) : Prop :=
  n / 2 < a ∧
    (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (¬ ∃ f : ℕ, f ∣ a ∧ f ≤ 2 * Nat.sqrt n ∧ a / f ≤ 2 * Nat.sqrt n) ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q
theorem residual_bound (n : ℕ) (hn : 1 ≤ n) (A : Finset ℕ)
    (ran : A ⊆ Icc 1 n) (adm : RProductsDistinct 3 A)
    (hres : ∀ a ∈ A, Residual n a) :
    (A.card : ℝ) ≤ (4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42) *
      (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow hnR (by norm_num)
  have habs : 0 ≤ BandaLocalCompleta.absoluto := by
    unfold BandaLocalCompleta.absoluto
    positivity
  have hser : 0 ≤ CuadradosGlobales.serie :=
    tsum_nonneg (fun s : ℕ => Real.rpow_nonneg (Nat.cast_nonneg s) _)
  have hC : 0 ≤ 4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42 := by
    positivity
  by_cases hcard : 5 ≤ A.card
  · have h1 : ∀ a ∈ A, n / 2 < a ∧ a ≤ n := by
      intro a ha
      exact ⟨(hres a ha).1, (mem_Icc.mp (ran ha)).2⟩
    have h2 : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a →
        (p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      intro a ha
      exact (hres a ha).2.1
    have h3 : ∀ a ∈ A, ¬ ∃ d : ℕ, d ∣ a ∧ (d : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) ∧
        ((a / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      intro a ha
      exact (hres a ha).2.2.1
    have hemptyCross : CrossBandSmoothRPD3.grandes A = ∅ :=
      CrossBandSmoothRPD3.grandes_eq_empty_of_residual A h1 h2 h3
    have hempty : PrimosGlobales.grandes A = ∅ := by
      rw [show PrimosGlobales.grandes A = CrossBandSmoothRPD3.grandes A from rfl]
      exact hemptyCross
    have hsmall := CuadradosGlobales.fibras habs BandaLocalCompleta.local_completo
      n A adm ran
    have hex := ReductorGlobal.excepciones A (PrimosGlobales.dos_de_tres adm hcard) n ran
    have hsub : A ⊆ CuadradosGlobales.pequenos A ∪ ReductorGlobal.restantes A := by
      intro a ha
      by_cases hp : a ∈ CuadradosGlobales.pequenos A
      · exact mem_union_left _ hp
      · apply mem_union_right
        apply mem_sdiff.mpr
        refine ⟨?_, hp⟩
        apply mem_sdiff.mpr
        refine ⟨ha, ?_⟩
        simp [hempty]
    have hcount : (A.card : ℝ) ≤ (CuadradosGlobales.pequenos A).card +
        (ReductorGlobal.restantes A).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  · have hc : (A.card : ℝ) ≤ 4 := by
      exact_mod_cast (by omega : A.card ≤ 4)
    have hC4 : (4 : ℝ) ≤ 4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42 := by
      have hnon : 0 ≤ BandaLocalCompleta.absoluto * CuadradosGlobales.serie :=
        mul_nonneg habs hser
      linarith
    have h4 : (4 : ℝ) ≤ (4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42) *
        (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc
        (4 : ℝ) ≤ 4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42 := hC4
        _ = (4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hM1 hC
    linarith
theorem exact_H1 : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1.H1 := by
  refine ⟨4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie + 42, ?_, ?_⟩
  · have habs : (0 : ℝ) ≤ BandaLocalCompleta.absoluto :=
      (le_max_left (0 : ℝ) BandaLocalCompleta.constante).trans (le_max_left _ _)
    have hser : (0 : ℝ) ≤ CuadradosGlobales.serie :=
      tsum_nonneg fun s => Real.rpow_nonneg (Nat.cast_nonneg s) _
    have hprod : (0 : ℝ) ≤ 4 * BandaLocalCompleta.absoluto * CuadradosGlobales.serie := by
      have := mul_nonneg habs hser
      linarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    intro A ran adm hres
    exact residual_bound n hn A ran adm (fun a ha => hres a ha)
end
end OMA.R4H1Residual
theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1_H2_R1.H1 := OMA.R4H1Residual.exact_H1
