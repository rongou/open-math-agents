import OMAStatements.S_mo_382082
import Mathlib

-- Credit: @pankajarm
-- Proof written for this task; no public proof consulted.
namespace OMA.X382082

open OMA.S_mo_382082

section Infra

variable {C : AddMonoidalCat}

def compL (C : AddMonoidalCat) {X Y Z : C.Obj} (g : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp g) (C.comp_add g)

def compR (C : AddMonoidalCat) {X Y Z : C.Obj} (f : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun g => C.comp g f) (fun g₁ g₂ => C.add_comp g₁ g₂ f)

theorem c_comp_zero {X Y Z : C.Obj} (g : C.Hom Y Z) : C.comp g (0 : C.Hom X Y) = 0 :=
  map_zero (compL C g)

theorem c_zero_comp {X Y Z : C.Obj} (f : C.Hom X Y) : C.comp (0 : C.Hom Y Z) f = 0 :=
  map_zero (compR C f)

theorem c_comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (-f) = -C.comp g f := map_neg (compL C g) f

theorem c_neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (-g) f = -C.comp g f := map_neg (compR C f) g

theorem c_comp_sub {X Y Z : C.Obj} (g : C.Hom Y Z) (f₁ f₂ : C.Hom X Y) :
    C.comp g (f₁ - f₂) = C.comp g f₁ - C.comp g f₂ := map_sub (compL C g) f₁ f₂

theorem c_sub_comp {X Y Z : C.Obj} (g₁ g₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (g₁ - g₂) f = C.comp g₁ f - C.comp g₂ f := map_sub (compR C f) g₁ g₂

theorem c_comp_listsum {X Y Z : C.Obj} {ι : Type} (g : C.Hom Y Z) (L : List ι)
    (f : ι → C.Hom X Y) : C.comp g (L.map f).sum = (L.map fun i => C.comp g (f i)).sum := by
  have := map_list_sum (compL C (X := X) g) (L.map f)
  simpa [compL, List.map_map, Function.comp_def] using this

theorem c_listsum_comp {X Y Z : C.Obj} {ι : Type} (L : List ι) (g : ι → C.Hom Y Z)
    (f : C.Hom X Y) : C.comp (L.map g).sum f = (L.map fun i => C.comp (g i) f).sum := by
  have := map_list_sum (compR C (Z := Z) f) (L.map g)
  simpa [compR, List.map_map, Function.comp_def] using this

def tensL (C : AddMonoidalCat) {X X' Y Y' : C.Obj} (g : C.Hom Y Y') :
    C.Hom X X' →+ C.Hom (C.tensorObj X Y) (C.tensorObj X' Y') :=
  AddMonoidHom.mk' (fun f => C.tensorHom f g) (fun f₁ f₂ => C.tensor_add_left f₁ f₂ g)

def tensR (C : AddMonoidalCat) {X X' Y Y' : C.Obj} (f : C.Hom X X') :
    C.Hom Y Y' →+ C.Hom (C.tensorObj X Y) (C.tensorObj X' Y') :=
  AddMonoidHom.mk' (fun g => C.tensorHom f g) (fun g₁ g₂ => C.tensor_add_right f g₁ g₂)

theorem c_tensor_zero_left {X X' Y Y' : C.Obj} (g : C.Hom Y Y') :
    C.tensorHom (0 : C.Hom X X') g = 0 := map_zero (tensL C g)

theorem c_tensor_zero_right {X X' Y Y' : C.Obj} (f : C.Hom X X') :
    C.tensorHom f (0 : C.Hom Y Y') = 0 := map_zero (tensR C f)

theorem c_tensor_neg_left {X X' Y Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom (-f) g = -C.tensorHom f g := map_neg (tensL C g) f

theorem c_tensor_neg_right {X X' Y Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom f (-g) = -C.tensorHom f g := map_neg (tensR C f) g

theorem c_tensor_sub_left {X X' Y Y' : C.Obj} (f₁ f₂ : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom (f₁ - f₂) g = C.tensorHom f₁ g - C.tensorHom f₂ g := map_sub (tensL C g) f₁ f₂

theorem c_tensor_sub_right {X X' Y Y' : C.Obj} (f : C.Hom X X') (g₁ g₂ : C.Hom Y Y') :
    C.tensorHom f (g₁ - g₂) = C.tensorHom f g₁ - C.tensorHom f g₂ := map_sub (tensR C f) g₁ g₂

theorem from_nil {α : Type} (F : α → C.Obj) (B : C.Obj) (f : ∀ a, C.Hom (F a) B) :
    biprodFrom C [] F B f = 0 := rfl

theorem comp_from {α : Type} (L : List α) (F : α → C.Obj) {B B' : C.Obj}
    (f : ∀ a, C.Hom (F a) B) (h : C.Hom B B') :
    C.comp h (biprodFrom C L F B f) = biprodFrom C L F B' (fun a => C.comp h (f a)) := by
  induction L with
  | nil => exact c_comp_zero h
  | cons a as ih =>
    show C.comp (X := C.biprod (F a) (finBiprod C as F)) h
        (C.comp (f a) C.fst + C.comp (biprodFrom C as F B f) C.snd) =
      C.comp (C.comp h (f a)) C.fst + C.comp (biprodFrom C as F B' fun a => C.comp h (f a)) C.snd
    rw [C.comp_add, C.comp_assoc, C.comp_assoc, ih]

theorem to_comp {α : Type} (M : List α) (G : α → C.Obj) {A A' : C.Obj}
    (g : ∀ b, C.Hom A (G b)) (h : C.Hom A' A) :
    C.comp (biprodTo C M G A g) h = biprodTo C M G A' (fun b => C.comp (g b) h) := by
  induction M with
  | nil => exact c_zero_comp h
  | cons b bs ih =>
    show C.comp (Z := C.biprod (G b) (finBiprod C bs G))
        (C.comp C.inl (g b) + C.comp C.inr (biprodTo C bs G A g)) h =
      C.comp C.inl (C.comp (g b) h) + C.comp C.inr (biprodTo C bs G A' fun b => C.comp (g b) h)
    rw [C.add_comp, ← C.comp_assoc, ← C.comp_assoc, ih]

theorem from_to {α : Type} (L : List α) (F : α → C.Obj) {A B : C.Obj}
    (f : ∀ a, C.Hom (F a) B) (g : ∀ a, C.Hom A (F a)) :
    C.comp (biprodFrom C L F B f) (biprodTo C L F A g) =
      (L.map fun a => C.comp (f a) (g a)).sum := by
  induction L with
  | nil => exact c_zero_comp _
  | cons a as ih =>
    show C.comp (Y := C.biprod (F a) (finBiprod C as F))
      (C.comp (f a) C.fst + C.comp (biprodFrom C as F B f) C.snd)
      (C.comp C.inl (g a) + C.comp C.inr (biprodTo C as F A g)) = _
    rw [List.map_cons, List.sum_cons, C.add_comp, C.comp_add, C.comp_add,
      ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc,
      C.comp_assoc C.fst, C.comp_assoc C.fst, C.comp_assoc C.snd, C.comp_assoc C.snd,
      C.fst_inl, C.fst_inr, C.snd_inl, C.snd_inr, C.id_comp, C.id_comp, c_zero_comp,
      c_zero_comp, c_comp_zero, c_comp_zero, ih, add_zero, zero_add]

theorem to_congr {α : Type} (M : List α) (G : α → C.Obj) (A : C.Obj)
    (g g' : ∀ b, C.Hom A (G b)) (h : ∀ b ∈ M, g b = g' b) :
    biprodTo C M G A g = biprodTo C M G A g' := by
  induction M with
  | nil => rfl
  | cons b bs ih =>
    show C.comp C.inl (g b) + C.comp C.inr (biprodTo C bs G A g) =
      C.comp C.inl (g' b) + C.comp C.inr (biprodTo C bs G A g')
    rw [h b (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem from_congr {α : Type} (L : List α) (F : α → C.Obj) (B : C.Obj)
    (f f' : ∀ a, C.Hom (F a) B) (h : ∀ a ∈ L, f a = f' a) :
    biprodFrom C L F B f = biprodFrom C L F B f' := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    show C.comp (f b) C.fst + C.comp (biprodFrom C bs F B f) C.snd =
      C.comp (f' b) C.fst + C.comp (biprodFrom C bs F B f') C.snd
    rw [h b (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem to_zero {α : Type} (M : List α) (G : α → C.Obj) (A : C.Obj) :
    biprodTo C M G A (fun _ => 0) = 0 := by
  induction M with
  | nil => rfl
  | cons b bs ih =>
    show C.comp C.inl 0 + C.comp C.inr (biprodTo C bs G A fun _ => 0) = 0
    rw [ih, c_comp_zero, c_comp_zero]
    exact add_zero _

theorem from_zero {α : Type} (L : List α) (F : α → C.Obj) (B : C.Obj) :
    biprodFrom C L F B (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    show C.comp 0 C.fst + C.comp (biprodFrom C bs F B fun _ => 0) C.snd = 0
    rw [ih, c_zero_comp, c_zero_comp]
    exact add_zero _

theorem to_add {α : Type} (M : List α) (G : α → C.Obj) (A : C.Obj)
    (g₁ g₂ : ∀ b, C.Hom A (G b)) :
    biprodTo C M G A (fun b => g₁ b + g₂ b) = biprodTo C M G A g₁ + biprodTo C M G A g₂ := by
  induction M with
  | nil => exact (add_zero 0).symm
  | cons b bs ih =>
    show C.comp C.inl (g₁ b + g₂ b) + C.comp C.inr (biprodTo C bs G A fun b => g₁ b + g₂ b) =
      (C.comp C.inl (g₁ b) + C.comp C.inr (biprodTo C bs G A g₁)) +
      (C.comp C.inl (g₂ b) + C.comp C.inr (biprodTo C bs G A g₂))
    rw [ih, C.comp_add, C.comp_add]
    abel

theorem from_add {α : Type} (L : List α) (F : α → C.Obj) (B : C.Obj)
    (f₁ f₂ : ∀ a, C.Hom (F a) B) :
    biprodFrom C L F B (fun a => f₁ a + f₂ a) =
      biprodFrom C L F B f₁ + biprodFrom C L F B f₂ := by
  induction L with
  | nil => exact (add_zero 0).symm
  | cons b bs ih =>
    show C.comp (f₁ b + f₂ b) C.fst + C.comp (biprodFrom C bs F B fun a => f₁ a + f₂ a) C.snd =
      (C.comp (f₁ b) C.fst + C.comp (biprodFrom C bs F B f₁) C.snd) +
      (C.comp (f₂ b) C.fst + C.comp (biprodFrom C bs F B f₂) C.snd)
    rw [ih, C.add_comp, C.add_comp]
    abel

theorem to_listsum {α ι : Type} (M : List α) (G : α → C.Obj) (A : C.Obj) (L : List ι)
    (g : ι → ∀ b, C.Hom A (G b)) :
    biprodTo C M G A (fun b => (L.map fun i => g i b).sum) =
      (L.map fun i => biprodTo C M G A (g i)).sum := by
  induction L with
  | nil => exact to_zero M G A
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [to_add, ih]

theorem from_listsum {α ι : Type} (L' : List α) (F : α → C.Obj) (B : C.Obj) (L : List ι)
    (f : ι → ∀ a, C.Hom (F a) B) :
    biprodFrom C L' F B (fun a => (L.map fun i => f i a).sum) =
      (L.map fun i => biprodFrom C L' F B (f i)).sum := by
  induction L with
  | nil => exact from_zero L' F B
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [from_add, ih]

theorem matrix_comp {α β γ : Type} (K : List α) (L : List β) (M : List γ)
    (E : α → C.Obj) (F : β → C.Obj) (G : γ → C.Obj)
    (m₂ : ∀ b c, C.Hom (F b) (G c)) (m₁ : ∀ a b, C.Hom (E a) (F b)) :
    C.comp (biprodMatrix C L M F G m₂) (biprodMatrix C K L E F m₁) =
      biprodMatrix C K M E G (fun a c => (L.map fun b => C.comp (m₂ b c) (m₁ a b)).sum) := by
  unfold biprodMatrix
  rw [comp_from]
  apply from_congr
  intro a _
  rw [from_to, to_listsum]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [to_comp]

theorem matrix_congr {α β : Type} (K : List α) (M : List β) (E : α → C.Obj) (G : β → C.Obj)
    (m m' : ∀ a c, C.Hom (E a) (G c)) (h : ∀ a ∈ K, ∀ c ∈ M, m a c = m' a c) :
    biprodMatrix C K M E G m = biprodMatrix C K M E G m' := by
  unfold biprodMatrix
  apply from_congr
  intro a ha
  apply to_congr
  intro c hc
  exact h a ha c hc

theorem eqHom_rfl (F : ℤ → C.Obj) (a : ℤ) (h : a = a) : eqHom C F h = C.id (F a) := rfl

theorem eqHom_trans (F : ℤ → C.Obj) {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) :
    C.comp (eqHom C F h₂) (eqHom C F h₁) = eqHom C F (h₁.trans h₂) := by
  subst h₁ h₂; exact C.id_comp _

theorem eqHom_nat (F G : ℤ → C.Obj) (f : ∀ a, C.Hom (F a) (G a)) {a b : ℤ} (h : a = b) :
    C.comp (eqHom C G h) (f a) = C.comp (f b) (eqHom C F h) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

theorem listsum_single {β : Type} [AddCommGroup β] (L : List ℤ) (hL : L.Nodup) (g : ℤ → β)
    (b₀ : ℤ) (h : ∀ b ∈ L, b ≠ b₀ → g b = 0) :
    (L.map g).sum = if b₀ ∈ L then g b₀ else 0 := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, ih hL.2 (fun x hx => h x (by simp [hx]))]
    by_cases hb : b = b₀
    · subst hb
      simp [hL.1]
    · rw [h b (by simp) hb, zero_add]
      simp [hb, Ne.symm hb]

theorem id_matrix (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) :
    C.id (finBiprod C L F) =
      biprodMatrix C L L F F (fun a b => if h : a = b then eqHom C F h else 0) := by
  induction L with
  | nil => exact C.zero_id
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    have h1 : biprodTo C as F (F a) (fun b => if h : a = b then eqHom C F h else 0) = 0 := by
      rw [← to_zero as F (F a)]
      apply to_congr
      intro b hb
      rw [dif_neg]
      rintro rfl
      exact hL.1 hb
    have e1 : biprodTo C (a :: as) F (F a) (fun b => if h : a = b then eqHom C F h else 0) =
        (C.inl : C.Hom (F a) (C.biprod (F a) (finBiprod C as F))) := by
      show C.comp C.inl (if h : a = a then eqHom C F h else 0) +
        C.comp C.inr (biprodTo C as F (F a) (fun b => if h : a = b then eqHom C F h else 0)) = C.inl
      rw [dif_pos rfl, eqHom_rfl, C.comp_id, h1, c_comp_zero, add_zero]
    have e2 : biprodFrom C as F (finBiprod C (a :: as) F)
        (fun x => biprodTo C (a :: as) F (F x) fun b => if h : x = b then eqHom C F h else 0) =
        (C.comp C.inr (C.id (finBiprod C as F)) :
          C.Hom (finBiprod C as F) (C.biprod (F a) (finBiprod C as F))) := by
      rw [ih hL.2]
      unfold biprodMatrix
      refine Eq.symm ((comp_from as F _ C.inr).trans ?_)
      apply from_congr
      intro x hx
      show _ = C.comp C.inl (if h : x = a then eqHom C F h else 0) +
        C.comp C.inr (biprodTo C as F (F x) (fun b => if h : x = b then eqHom C F h else 0))
      rw [dif_neg (by rintro rfl; exact hL.1 hx), c_comp_zero, zero_add]
    unfold biprodMatrix
    show C.id (C.biprod (F a) (finBiprod C as F)) =
      C.comp (biprodTo C (a :: as) F (F a) (fun b => if h : a = b then eqHom C F h else 0)) C.fst +
      C.comp (biprodFrom C as F (finBiprod C (a :: as) F)
        (fun x => biprodTo C (a :: as) F (F x) fun b => if h : x = b then eqHom C F h else 0)) C.snd
    rw [e1, e2, C.comp_id, ← C.biprod_id]
    rfl

end Infra

end OMA.X382082
namespace OMA.X382082

open OMA.S_mo_382082

section Tens

variable {C : AddMonoidalCat}

def sg (p : ℤ) : ℤ := if p % 2 = 0 then 1 else -1

theorem signSmul_eq (p : ℤ) {M : Type} [AddCommGroup M] (x : M) : signSmul p x = sg p • x := by
  unfold signSmul sg; split_ifs <;> simp

theorem sg_sq (p : ℤ) : sg p * sg p = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_succ (p : ℤ) : sg (p + 1) = -sg p := by
  unfold sg; split_ifs <;> omega

theorem c_comp_zsmul {X Y Z : C.Obj} (g : C.Hom Y Z) (k : ℤ) (f : C.Hom X Y) :
    C.comp g (k • f) = k • C.comp g f := map_zsmul (compL C g) k f

theorem c_zsmul_comp {X Y Z : C.Obj} (k : ℤ) (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (k • g) f = k • C.comp g f := map_zsmul (compR C f) k g

theorem c_tensor_zsmul_right {X X' Y Y' : C.Obj} (f : C.Hom X X') (k : ℤ) (g : C.Hom Y Y') :
    C.tensorHom f (k • g) = k • C.tensorHom f g := map_zsmul (tensR C f) k g

theorem c_tensor_zsmul_left {X X' Y Y' : C.Obj} (k : ℤ) (f : C.Hom X X') (g : C.Hom Y Y') :
    C.tensorHom (k • f) g = k • C.tensorHom f g := map_zsmul (tensL C g) k f

theorem eqHom_irrel (F : ℤ → C.Obj) {a b : ℤ} (h h' : a = b) : eqHom C F h = eqHom C F h' := rfl

theorem dd_zero (Y : BoundedComplex C) {u v w : ℤ} (h1 : u + 1 = v) (h2 : v + 1 = w) :
    C.comp (eqHom C Y.obj h2) (C.comp (Y.d v) (C.comp (eqHom C Y.obj h1) (Y.d u))) = 0 := by
  subst h1 h2
  rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp, Y.d_sq]

theorem d_transport (Y : BoundedComplex C) {u u' w : ℤ} (k : u = u') (e1 : u + 1 = w)
    (e2 : u' + 1 = w) :
    C.comp (eqHom C Y.obj e1) (Y.d u) = C.comp (C.comp (eqHom C Y.obj e2) (Y.d u'))
      (eqHom C Y.obj k) := by
  subst k
  rw [eqHom_rfl, C.comp_id]

theorem E_diag (X Y : BoundedComplex C) (n p q : ℤ) (h : q = p) :
    totalTensorDiffEntry X Y n p q = sg p • C.tensorHom (eqHom C X.obj h.symm)
      (C.comp (eqHom C Y.obj (show n - p + 1 = n + 1 - q by omega)) (Y.d (n - p))) := by
  subst h
  unfold totalTensorDiffEntry
  rw [dif_pos rfl, signSmul_eq, c_comp_zsmul, c_tensor_zsmul_right]

theorem E_succ (X Y : BoundedComplex C) (n p q : ℤ) (h : q = p + 1) :
    totalTensorDiffEntry X Y n p q = C.tensorHom (C.comp (eqHom C X.obj h.symm) (X.d p))
      (eqHom C Y.obj (show n - p = n + 1 - q by omega)) := by
  subst h
  unfold totalTensorDiffEntry
  rw [dif_neg (by omega), dif_pos rfl]

theorem E_other (X Y : BoundedComplex C) (n p q : ℤ) (h1 : q ≠ p) (h2 : q ≠ p + 1) :
    totalTensorDiffEntry X Y n p q = 0 := by
  unfold totalTensorDiffEntry
  rw [dif_neg h1, dif_neg h2]

theorem listsum_two {β : Type} [AddCommGroup β] (L : List ℤ) (hL : L.Nodup) (g : ℤ → β)
    (b₁ b₂ : ℤ) (hne : b₁ ≠ b₂) (h : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → g b = 0) :
    (L.map g).sum = (if b₁ ∈ L then g b₁ else 0) + (if b₂ ∈ L then g b₂ else 0) := by
  have e : L.map g = L.map (fun b => (if b = b₁ then g b else 0) + (if b = b₁ then 0 else g b)) := by
    apply List.map_congr_left
    intro b _
    split_ifs <;> simp
  rw [e, List.sum_map_add]
  rw [listsum_single L hL _ b₁ (fun b _ hb => by simp [hb]),
    listsum_single L hL _ b₂ (fun b hb hb2 => by
      by_cases hb1 : b = b₁
      · simp [hb1]
      · simp only [hb1, if_false]; exact h b hb hb1 hb2)]
  simp [Ne.symm hne]

theorem matrix_zero {α β : Type} (K : List α) (M : List β) (E : α → C.Obj) (G : β → C.Obj) :
    biprodMatrix C K M E G (fun _ _ => 0) = 0 := by
  unfold biprodMatrix
  rw [← from_zero K E (finBiprod C M G)]
  apply from_congr
  intro a _
  exact to_zero M G (E a)

theorem mem_intRange (lo hi a : ℤ) : a ∈ intRange lo hi ↔ lo ≤ a ∧ a ≤ hi := by
  unfold intRange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(a - lo).toNat, by omega, by omega⟩

theorem nodup_intRange (lo hi : ℤ) : (intRange lo hi).Nodup := by
  unfold intRange
  apply List.Nodup.map (fun x y h => by simpa using h) (List.nodup_range)

theorem tens_dsq (X Y : BoundedComplex C) (n : ℤ) :
    C.comp (totalTensorDiff X Y (n + 1)) (totalTensorDiff X Y n) = 0 := by
  unfold totalTensorDiff
  refine (matrix_comp _ _ _ _ _ _ _ _).trans ((matrix_congr _ _ _ _ _ (fun _ _ => 0) ?_).trans
    (matrix_zero _ _ _ _))
  intro a ha c hc
  rw [listsum_two _ (nodup_intRange _ _) _ a (a + 1) (by omega) (fun b _ h1 h2 => by
    rw [E_other X Y n a b (by omega) (by omega), c_comp_zero])]
  by_cases h0 : c = a
  · subst h0
    rw [E_other X Y (n + 1) (c + 1) c (by omega) (by omega), c_zero_comp, ite_self, add_zero,
      if_pos hc, E_diag X Y (n + 1) c c rfl, E_diag X Y n c c rfl, c_zsmul_comp, c_comp_zsmul,
      ← C.tensor_comp, smul_smul, sg_sq, one_smul, eqHom_rfl, C.id_comp, C.comp_assoc,
      ← C.comp_assoc, ← C.comp_assoc, dd_zero, c_tensor_zero_right]
  by_cases h1 : c = a + 1
  · subst h1
    rw [if_pos ha, if_pos hc, E_succ X Y (n + 1) a (a + 1) rfl, E_diag X Y n a a rfl,
      E_diag X Y (n + 1) (a + 1) (a + 1) rfl, E_succ X Y n a (a + 1) rfl, c_comp_zsmul,
      c_zsmul_comp, ← C.tensor_comp, ← C.tensor_comp, eqHom_rfl, eqHom_rfl]
    simp only [C.id_comp, C.comp_id, sg_succ, neg_smul]
    have hY : C.comp (eqHom C Y.obj (show n + 1 - a = n + 1 + 1 - (a + 1) by omega))
        (C.comp (eqHom C Y.obj (show n - a + 1 = n + 1 - a by omega)) (Y.d (n - a))) =
        C.comp (C.comp (eqHom C Y.obj (show n + 1 - (a + 1) + 1 = n + 1 + 1 - (a + 1) by omega))
          (Y.d (n + 1 - (a + 1)))) (eqHom C Y.obj (show n - a = n + 1 - (a + 1) by omega)) := by
      rw [C.comp_assoc, eqHom_trans]
      exact d_transport Y _ _ _
    rw [hY, add_neg_cancel]
  by_cases h2 : c = a + 1 + 1
  · subst h2
    rw [E_other X Y (n + 1) a (a + 1 + 1) (by omega) (by omega), c_zero_comp, ite_self, zero_add]
    split_ifs
    · rw [E_succ X Y (n + 1) (a + 1) (a + 1 + 1) rfl, E_succ X Y n a (a + 1) rfl,
        ← C.tensor_comp, eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp, X.d_sq, c_tensor_zero_left]
    · rfl
  · rw [E_other X Y (n + 1) a c (by omega) (by omega),
      E_other X Y (n + 1) (a + 1) c (by omega) (by omega), c_zero_comp, c_zero_comp, ite_self,
      ite_self, add_zero]

end Tens

end OMA.X382082
namespace OMA.X382082

open OMA.S_mo_382082

section TensC

variable {C : AddMonoidalCat}

theorem tensor_id_zero_right (A : C.Obj) {B : C.Obj} (hB : C.id B = 0) :
    C.id (C.tensorObj A B) = 0 := by
  rw [← C.tensor_id, hB, c_tensor_zero_right]

theorem hom_zero_of_src {A B : C.Obj} (hA : C.id A = 0) (f : C.Hom A B) : f = 0 := by
  rw [← C.comp_id f, hA, c_comp_zero]

theorem hom_zero_of_tgt {A B : C.Obj} (hB : C.id B = 0) (f : C.Hom A B) : f = 0 := by
  rw [← C.id_comp f, hB, c_zero_comp]

theorem tens_zero_outside (X Y : BoundedComplex C) (n : ℤ)
    (hn : n < X.lo + Y.lo ∨ X.hi + Y.hi < n) : C.id (totalTensorObj X Y n) = 0 := by
  unfold totalTensorObj
  refine (id_matrix _ (nodup_intRange _ _) _).trans ((matrix_congr _ _ _ _ _ (fun _ _ => 0) ?_).trans
    (matrix_zero _ _ _ _))
  intro a ha b _
  rw [mem_intRange] at ha
  split_ifs with h
  · subst h
    rw [eqHom_rfl]
    exact tensor_id_zero_right _ (Y.zero_outside _ (by omega))
  · rfl

def tens (X Y : BoundedComplex C) : BoundedComplex C where
  obj := totalTensorObj X Y
  d := totalTensorDiff X Y
  d_sq := tens_dsq X Y
  lo := X.lo + Y.lo
  hi := X.hi + Y.hi
  lo_le_hi := add_le_add X.lo_le_hi Y.lo_le_hi
  zero_outside := tens_zero_outside X Y

end TensC

end OMA.X382082
namespace OMA.X382082

open OMA.S_mo_382082

section TensMap

variable {C : AddMonoidalCat}

def mEnt {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y') (n p q : ℤ) :
    C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p))) (C.tensorObj (X'.obj q) (Y'.obj (n - q))) :=
  if h : q = p then
      C.tensorHom (C.comp (eqHom C X'.obj h.symm) (φ.f p))
        (C.comp (eqHom C Y'.obj (congrArg (n - ·) h.symm)) (ψ.f (n - p)))
    else 0

theorem tmd_eq {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y') (n : ℤ) :
    totalTensorMapDeg φ ψ n = biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
      (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q))) (mEnt φ ψ n) := rfl

theorem mEnt_self {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y')
    (n p : ℤ) : mEnt φ ψ n p p = C.tensorHom (φ.f p) (ψ.f (n - p)) := by
  unfold mEnt
  rw [dif_pos rfl, eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]

theorem mEnt_other {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y')
    (n p q : ℤ) (h : q ≠ p) : mEnt φ ψ n p q = 0 := by
  unfold mEnt
  rw [dif_neg h]

theorem psi_d {Y Y' : BoundedComplex C} (ψ : ChainMap Y Y') {u w : ℤ} (e : u + 1 = w) :
    C.comp (C.comp (eqHom C Y'.obj e) (Y'.d u)) (ψ.f u) =
      C.comp (ψ.f w) (C.comp (eqHom C Y.obj e) (Y.d u)) := by
  subst e
  rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp, ψ.comm]

theorem tensMap_key {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y')
    (n a c : ℤ) :
    C.comp (totalTensorDiffEntry X' Y' n a c) (mEnt φ ψ n a a) =
      C.comp (mEnt φ ψ (n + 1) c c) (totalTensorDiffEntry X Y n a c) := by
  by_cases h0 : c = a
  · subst h0
    rw [mEnt_self, mEnt_self, E_diag X' Y' n c c rfl, E_diag X Y n c c rfl, c_zsmul_comp,
      c_comp_zsmul, ← C.tensor_comp, ← C.tensor_comp, eqHom_rfl, eqHom_rfl, C.id_comp,
      C.comp_id, psi_d]
  by_cases h1 : c = a + 1
  · subst h1
    rw [mEnt_self, mEnt_self, E_succ X' Y' n a (a + 1) rfl, E_succ X Y n a (a + 1) rfl,
      ← C.tensor_comp, ← C.tensor_comp, eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp, φ.comm,
      eqHom_nat Y.obj Y'.obj ψ.f]
  · rw [E_other X' Y' n a c h0 h1, E_other X Y n a c h0 h1, c_zero_comp, c_comp_zero]

theorem tensMap_comm {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y')
    (n : ℤ) : C.comp (totalTensorDiff X' Y' n) (totalTensorMapDeg φ ψ n) =
      C.comp (totalTensorMapDeg φ ψ (n + 1)) (totalTensorDiff X Y n) := by
  rw [tmd_eq, tmd_eq]
  unfold totalTensorDiff
  refine (matrix_comp _ _ _ _ _ _ _ _).trans ((matrix_congr _ _ _ _ _ _ ?_).trans
    (matrix_comp _ _ _ _ _ _ _ _).symm)
  intro a ha c hc
  rw [listsum_single _ (nodup_intRange _ _) _ a (fun b _ hb => by
      rw [mEnt_other φ ψ n a b hb, c_comp_zero]),
    listsum_single _ (nodup_intRange _ _) _ c (fun b _ hb => by
      rw [mEnt_other φ ψ (n + 1) b c (Ne.symm hb), c_zero_comp])]
  have hL0 : a ∉ intRange X'.lo X'.hi → mEnt φ ψ n a a = 0 := by
    intro h
    rw [mem_intRange] at h
    rw [mEnt_self, hom_zero_of_tgt (X'.zero_outside a (by omega)) (φ.f a), c_tensor_zero_left]
  have hR0 : c ∉ intRange X.lo X.hi → mEnt φ ψ (n + 1) c c = 0 := by
    intro h
    rw [mem_intRange] at h
    rw [mEnt_self, hom_zero_of_src (X.zero_outside c (by omega)) (φ.f c), c_tensor_zero_left]
  have K := tensMap_key φ ψ n a c
  split_ifs with h1 h2 h2
  · exact K
  · rw [K, hR0 h2, c_zero_comp]
  · rw [← K, hL0 h1, c_comp_zero]
  · rfl

def tensMap {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y') :
    ChainMap (tens X Y) (tens X' Y') where
  f := totalTensorMapDeg φ ψ
  comm := tensMap_comm φ ψ

end TensMap

end OMA.X382082
namespace OMA.X382082

open OMA.S_mo_382082

section Functor

variable {C : AddMonoidalCat}

theorem tensMap_id (X Y : BoundedComplex C) (n : ℤ) :
    (tensMap (idChainMap X) (idChainMap Y)).f n = C.id ((tens X Y).obj n) := by
  show totalTensorMapDeg (idChainMap X) (idChainMap Y) n = C.id (totalTensorObj X Y n)
  rw [tmd_eq]
  unfold totalTensorObj
  refine Eq.trans ?_ (id_matrix _ (nodup_intRange _ _) _).symm
  apply matrix_congr
  intro a _ b _
  by_cases h : b = a
  · subst h
    rw [mEnt_self, dif_pos rfl, eqHom_rfl]
    exact C.tensor_id _ _
  · rw [mEnt_other _ _ n a b h, dif_neg (Ne.symm h)]

theorem tensMap_comp {X X' X'' Y Y' Y'' : BoundedComplex C} (f₂ : ChainMap X' X'')
    (f₁ : ChainMap X X') (g₂ : ChainMap Y' Y'') (g₁ : ChainMap Y Y') (n : ℤ) :
    (tensMap (compChainMap f₂ f₁) (compChainMap g₂ g₁)).f n =
      (compChainMap (tensMap f₂ g₂) (tensMap f₁ g₁)).f n := by
  show totalTensorMapDeg (compChainMap f₂ f₁) (compChainMap g₂ g₁) n =
    C.comp (totalTensorMapDeg f₂ g₂ n) (totalTensorMapDeg f₁ g₁ n)
  rw [tmd_eq, tmd_eq, tmd_eq]
  refine Eq.trans ?_ (matrix_comp _ _ _ _ _ _ _ _).symm
  apply matrix_congr
  intro a _ c _
  rw [listsum_single _ (nodup_intRange _ _) _ a (fun b _ hb => by
      rw [mEnt_other f₁ g₁ n a b hb, c_comp_zero])]
  by_cases h : c = a
  · subst h
    rw [mEnt_self, mEnt_self, mEnt_self]
    split_ifs with hm
    · exact C.tensor_comp _ _ _ _
    · rw [mem_intRange] at hm
      show C.tensorHom (C.comp (f₂.f c) (f₁.f c)) _ = 0
      rw [hom_zero_of_tgt (X'.zero_outside c (by omega)) (f₁.f c), c_comp_zero,
        c_tensor_zero_left]
  · rw [mEnt_other _ _ n a c h, mEnt_other f₂ g₂ n a c h, c_zero_comp, ite_self]

end Functor

end OMA.X382082
namespace OMA.X382082

open OMA.S_mo_382082

section Cone

variable {C : AddMonoidalCat}

theorem fst_inl' {A B Z : C.Obj} (f : C.Hom Z A) :
    C.comp (C.fst (X := A) (Y := B)) (C.comp C.inl f) = f := by
  rw [C.comp_assoc, C.fst_inl, C.id_comp]

theorem fst_inr' {A B Z : C.Obj} (f : C.Hom Z B) :
    C.comp (C.fst (X := A) (Y := B)) (C.comp C.inr f) = 0 := by
  rw [C.comp_assoc, C.fst_inr, c_zero_comp]

theorem snd_inl' {A B Z : C.Obj} (f : C.Hom Z A) :
    C.comp (C.snd (X := A) (Y := B)) (C.comp C.inl f) = 0 := by
  rw [C.comp_assoc, C.snd_inl, c_zero_comp]

theorem snd_inr' {A B Z : C.Obj} (f : C.Hom Z B) :
    C.comp (C.snd (X := A) (Y := B)) (C.comp C.inr f) = f := by
  rw [C.comp_assoc, C.snd_inr, C.id_comp]

theorem cone_dsq {X Y : BoundedComplex C} (φ : ChainMap X Y) (n : ℤ) :
    C.comp (coneDiff φ (n + 1)) (coneDiff φ n) = 0 := by
  show C.comp (X := C.biprod (X.obj (n + 1)) (Y.obj n))
    (Y := C.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
    (Z := C.biprod (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
    (C.comp C.inl (C.comp (-(X.d (n + 1 + 1))) C.fst) +
      C.comp C.inr (C.comp (φ.f (n + 1 + 1)) C.fst + C.comp (Y.d (n + 1)) C.snd))
    (C.comp C.inl (C.comp (-(X.d (n + 1))) C.fst) +
      C.comp C.inr (C.comp (φ.f (n + 1)) C.fst + C.comp (Y.d n) C.snd)) = 0
  simp only [C.add_comp, C.comp_add, ← C.comp_assoc]
  simp only [fst_inl', fst_inr', snd_inl', snd_inr', c_comp_zero, add_zero, zero_add]
  simp only [c_neg_comp, c_comp_neg, neg_neg, C.comp_assoc, X.d_sq, Y.d_sq, c_zero_comp,
    c_comp_zero, add_zero, zero_add, φ.comm]
  abel

theorem biprod_id_zero {A B : C.Obj} (hA : C.id A = 0) (hB : C.id B = 0) :
    C.id (C.biprod A B) = 0 := by
  rw [← C.biprod_id, ← C.comp_id (C.inl (X := A) (Y := B)), ← C.comp_id (C.inr (X := A) (Y := B)),
    hA, hB, c_comp_zero, c_comp_zero, c_zero_comp, c_zero_comp, add_zero]

def cone {X Y : BoundedComplex C} (φ : ChainMap X Y) : BoundedComplex C where
  obj := fun n => coneObj (X := X) (Y := Y) n
  d := coneDiff φ
  d_sq := cone_dsq φ
  lo := min (X.lo - 1) Y.lo
  hi := max (X.hi - 1) Y.hi
  lo_le_hi := by have := X.lo_le_hi; have := Y.lo_le_hi; omega
  zero_outside := fun n hn => biprod_id_zero (X.zero_outside (n + 1) (by omega))
    (Y.zero_outside n (by omega))

end Cone

end OMA.X382082
namespace OMA.X382082

open OMA.S_mo_382082

theorem ab_cast_add (X : AbComplex) {a b : ℤ} (h : a = b) (u v : X.obj a) :
    (h ▸ (u + v) : X.obj b) = (h ▸ u : X.obj b) + (h ▸ v : X.obj b) := by
  subst h; rfl

theorem ab_cast_zero (X : AbComplex) {a b : ℤ} (h : a = b) :
    (h ▸ (0 : X.obj a) : X.obj b) = 0 := by
  subst h; rfl

theorem ab_cast_d (X : AbComplex) {a b : ℤ} (h : a = b) (v : X.obj a) :
    X.d b (h ▸ v) = ((congrArg (· + 1) h) ▸ X.d a v : X.obj (b + 1)) := by
  subst h; rfl

theorem ses_cast_i {A B C : AbComplex} (S : ShortExactAbSeq A B C) {a b : ℤ} (h : a = b)
    (v : A.obj a) : S.i b (h ▸ v) = (h ▸ S.i a v : B.obj b) := by
  subst h; rfl

theorem ses_cast_p {A B C : AbComplex} (S : ShortExactAbSeq A B C) {a b : ℤ} (h : a = b)
    (v : B.obj a) : S.p b (h ▸ v) = (h ▸ S.p a v : C.obj b) := by
  subst h; rfl

theorem ab_d_zero (X : AbComplex) (n : ℤ) : X.d n 0 = 0 := by
  have := X.d_add n 0 0
  rw [add_zero] at this
  exact (add_eq_left.mp this.symm)

theorem ses_i_zero {A B C : AbComplex} (S : ShortExactAbSeq A B C) (n : ℤ) : S.i n 0 = 0 := by
  have := S.i_add n 0 0
  rw [add_zero] at this
  exact (add_eq_left.mp this.symm)

theorem ses_p_sub {A B C : AbComplex} (S : ShortExactAbSeq A B C) (n : ℤ) (x y : B.obj n) :
    S.p n (x - y) = S.p n x - S.p n y :=
  map_sub (AddMonoidHom.mk' (S.p n) (S.p_add n)) x y

theorem ses_acyclic (A B C : AbComplex) (S : ShortExactAbSeq A B C) (hA : IsAcyclic A)
    (hC : IsAcyclic C) : IsAcyclic B := by
  intro n b hb
  have e : n - 1 + 1 = n := Int.sub_add_cancel n 1
  have hpb : C.d n (S.p n b) = 0 := by
    rw [S.p_comm, hb]
    have := S.p_add (n + 1) 0 0
    rw [add_zero] at this
    exact (add_eq_left.mp this.symm)
  obtain ⟨c', hc'⟩ := hC n _ hpb
  obtain ⟨b', rfl⟩ := S.p_surj (n - 1) c'
  have hk : S.p n (b - (e ▸ B.d (n - 1) b' : B.obj n)) = 0 := by
    rw [ses_p_sub, ses_cast_p, ← S.p_comm, hc', sub_self]
  obtain ⟨a, ha⟩ := (S.exact_mid n _).1 hk
  have hda : A.d n a = 0 := by
    apply S.i_inj (n + 1)
    rw [← S.i_comm, ha, ses_i_zero]
    have hdsub : B.d n (b - (e ▸ B.d (n - 1) b' : B.obj n)) =
        B.d n b - B.d n (e ▸ B.d (n - 1) b' : B.obj n) :=
      map_sub (AddMonoidHom.mk' (B.d n) (B.d_add n)) _ _
    rw [hdsub, hb, ab_cast_d, B.d_sq, ab_cast_zero, sub_zero]
  obtain ⟨a', ha'⟩ := hA n a hda
  refine ⟨b' + S.i (n - 1) a', ?_⟩
  rw [B.d_add, ab_cast_add, S.i_comm, ← ses_cast_i, ha', ha]
  abel

def zeroAb : AbComplex where
  obj := fun _ => PUnit
  grp := fun _ => inferInstance
  d := fun _ _ => 0
  d_add := fun _ _ _ => rfl
  d_sq := fun _ _ => rfl
  lo := 0
  hi := 0
  lo_le_hi := le_refl 0
  zero_outside := fun _ _ _ => rfl

theorem part4b : ∃ (X : AbComplex), IsAcyclic X ∧
      ∀ (M : Type) [AddCommGroup M] (e : M) (h2 : e + e = 0) (hne : e ≠ 0)
        (T : Type) [AddCommGroup T] (t : ℤ → M → T),
        IsTensorProductℤ ℤ M T t →
        t 1 e ≠ 0 ∧ t (2 : ℤ) e = 0 := by
  refine ⟨zeroAb, ?_, ?_⟩
  · intro n x _
    exact ⟨PUnit.unit, rfl⟩
  · intro M _ e h2 hne T _ t ht
    obtain ⟨hl, hr, hu⟩ := ht
    refine ⟨?_, ?_⟩
    · intro h0
      obtain ⟨φ, ⟨hφadd, hφ⟩, _⟩ := hu M (fun k m => k • m) (fun a b m => add_smul a b m)
        (fun k m₁ m₂ => smul_add k m₁ m₂)
      have h00 : φ 0 = 0 := by
        have := hφadd 0 0
        rw [add_zero] at this
        exact (add_eq_left.mp this.symm)
      have := hφ 1 e
      rw [h0, h00, one_smul] at this
      exact hne this.symm
    · have e2 : (2 : ℤ) = 1 + 1 := rfl
      rw [e2, hl, ← hr, h2]
      have := hr 1 0 0
      rw [add_zero] at this
      exact (add_eq_left.mp this.symm)

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section Ent

variable {C : AddMonoidalCat}

def inj (L : List ℤ) (F : ℤ → C.Obj) (a : ℤ) : C.Hom (F a) (finBiprod C L F) :=
  biprodTo C L F (F a) (fun b => if h : a = b then eqHom C F h else 0)

def prj (L : List ℤ) (F : ℤ → C.Obj) (a : ℤ) : C.Hom (finBiprod C L F) (F a) :=
  biprodFrom C L F (F a) (fun b => if h : b = a then eqHom C F h else 0)

def ZO (L : List ℤ) (F : ℤ → C.Obj) : Prop := ∀ a, a ∉ L → C.id (F a) = 0

theorem from_inj (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) {B : C.Obj}
    (f : ∀ a, C.Hom (F a) B) (a : ℤ) :
    C.comp (biprodFrom C L F B f) (inj L F a) = if a ∈ L then f a else 0 := by
  unfold inj
  rw [from_to, listsum_single L hL _ a (fun b _ hb => by rw [dif_neg (Ne.symm hb), c_comp_zero])]
  rw [dif_pos (rfl : a = a), eqHom_rfl, C.comp_id]

theorem prj_to (M : List ℤ) (hM : M.Nodup) (G : ℤ → C.Obj) {A : C.Obj}
    (g : ∀ b, C.Hom A (G b)) (b : ℤ) :
    C.comp (prj M G b) (biprodTo C M G A g) = if b ∈ M then g b else 0 := by
  unfold prj
  rw [from_to, listsum_single M hM _ b (fun c _ hc => by rw [dif_neg hc, c_zero_comp])]
  rw [dif_pos (rfl : b = b), eqHom_rfl, C.id_comp]

theorem inj_out (L : List ℤ) (F : ℤ → C.Obj) (a : ℤ) (ha : a ∉ L) : inj L F a = 0 := by
  unfold inj
  rw [← to_zero L F (F a)]
  apply to_congr
  intro b hb
  rw [dif_neg]
  rintro rfl
  exact ha hb

theorem prj_out (L : List ℤ) (F : ℤ → C.Obj) (a : ℤ) (ha : a ∉ L) : prj L F a = 0 := by
  unfold prj
  rw [← from_zero L F (F a)]
  apply from_congr
  intro b hb
  rw [dif_neg]
  rintro rfl
  exact ha hb

theorem id_sum (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) :
    C.id (finBiprod C L F) = (L.map fun a => C.comp (inj L F a) (prj L F a)).sum := by
  rw [id_matrix L hL F]
  unfold biprodMatrix
  have e : ∀ a, C.comp (inj L F a) (prj L F a) =
      biprodFrom C L F (finBiprod C L F) (fun b => C.comp (inj L F a)
        (if h : b = a then eqHom C F h else 0)) := fun a => comp_from _ _ _ _
  simp only [e]
  rw [← from_listsum]
  apply from_congr
  intro b hb
  rw [listsum_single L hL _ b (fun c _ hc => by rw [dif_neg (Ne.symm hc), c_comp_zero]),
    if_pos hb, dif_pos rfl, eqHom_rfl, C.comp_id]
  rfl

theorem ext_from (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) {B : C.Obj}
    (f g : C.Hom (finBiprod C L F) B)
    (h : ∀ a ∈ L, C.comp f (inj L F a) = C.comp g (inj L F a)) : f = g := by
  rw [← C.comp_id f, ← C.comp_id g, id_sum L hL F, c_comp_listsum, c_comp_listsum]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [C.comp_assoc, C.comp_assoc, h a ha]

theorem ext_to (M : List ℤ) (hM : M.Nodup) (G : ℤ → C.Obj) {A : C.Obj}
    (f g : C.Hom A (finBiprod C M G))
    (h : ∀ b ∈ M, C.comp (prj M G b) f = C.comp (prj M G b) g) : f = g := by
  rw [← C.id_comp f, ← C.id_comp g, id_sum M hM G, c_listsum_comp, c_listsum_comp]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [← C.comp_assoc, ← C.comp_assoc, h a ha]

def ent (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f : C.Hom (finBiprod C L F) (finBiprod C M G)) (p q : ℤ) : C.Hom (F p) (G q) :=
  C.comp (prj M G q) (C.comp f (inj L F p))

theorem ent_ext (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (f g : C.Hom (finBiprod C L F) (finBiprod C M G))
    (h : ∀ p q, ent L F M G f p q = ent L F M G g p q) : f = g := by
  apply ext_from L hL F
  intro a _
  apply ext_to M hM G
  intro b _
  exact h a b

theorem ent_comp (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (N : List ℤ) (H : ℤ → C.Obj)
    (g : C.Hom (finBiprod C M G) (finBiprod C N H)) (f : C.Hom (finBiprod C L F) (finBiprod C M G))
    (p r : ℤ) :
    ent L F N H (C.comp g f) p r =
      (M.map fun q => C.comp (ent M G N H g q r) (ent L F M G f p q)).sum := by
  unfold ent
  conv_lhs => rw [← C.comp_id g, id_sum M hM G]
  rw [c_comp_listsum, c_listsum_comp, c_listsum_comp, c_comp_listsum]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [C.comp_assoc]

theorem sum_one {β : Type} [AddCommGroup β] (L : List ℤ) (hL : L.Nodup) (T : ℤ → β) (b₀ : ℤ)
    (h : ∀ b, b ≠ b₀ → T b = 0) (hout : b₀ ∉ L → T b₀ = 0) : (L.map T).sum = T b₀ := by
  rw [listsum_single L hL T b₀ (fun b _ hb => h b hb)]
  split_ifs with h1
  · rfl
  · exact (hout h1).symm

theorem sum_two {β : Type} [AddCommGroup β] (L : List ℤ) (hL : L.Nodup) (T : ℤ → β) (b₁ b₂ : ℤ)
    (hne : b₁ ≠ b₂) (h : ∀ b, b ≠ b₁ → b ≠ b₂ → T b = 0) (hout1 : b₁ ∉ L → T b₁ = 0)
    (hout2 : b₂ ∉ L → T b₂ = 0) : (L.map T).sum = T b₁ + T b₂ := by
  rw [listsum_two L hL T b₁ b₂ hne (fun b _ h1 h2 => h b h1 h2)]
  congr 1
  · split_ifs with h1
    · rfl
    · exact (hout1 h1).symm
  · split_ifs with h1
    · rfl
    · exact (hout2 h1).symm

theorem sum_three {β : Type} [AddCommGroup β] (L : List ℤ) (hL : L.Nodup) (T : ℤ → β)
    (b₁ b₂ b₃ : ℤ) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (h : ∀ b, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → T b = 0) (hout1 : b₁ ∉ L → T b₁ = 0)
    (hout2 : b₂ ∉ L → T b₂ = 0) (hout3 : b₃ ∉ L → T b₃ = 0) :
    (L.map T).sum = T b₁ + T b₂ + T b₃ := by
  have e : L.map T = L.map (fun b => (if b = b₃ then 0 else T b) + (if b = b₃ then T b else 0)) := by
    apply List.map_congr_left
    intro b _
    split_ifs <;> simp
  rw [e, List.sum_map_add, sum_two L hL _ b₁ b₂ h12 (fun b h1 h2 => by
      split_ifs with hb
      · rfl
      · exact h b h1 h2 hb)
    (fun hb => by rw [if_neg h13]; exact hout1 hb) (fun hb => by rw [if_neg h23]; exact hout2 hb),
    sum_one L hL _ b₃ (fun b hb => by rw [if_neg hb]) (fun hb => by rw [if_pos rfl]; exact hout3 hb),
    if_neg h13, if_neg h23, if_pos rfl]

theorem ent_matrix (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (hF : ZO L F) (hG : ZO M G) (m : ∀ a b, C.Hom (F a) (G b)) (p q : ℤ) :
    ent L F M G (biprodMatrix C L M F G m) p q = m p q := by
  unfold ent biprodMatrix
  rw [from_inj L hL]
  split_ifs with hp
  · rw [prj_to M hM]
    split_ifs with hq
    · rfl
    · exact (hom_zero_of_tgt (hG q hq) _).symm
  · rw [c_comp_zero]
    exact (hom_zero_of_src (hF p hp) _).symm

theorem ent_id (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (hF : ZO L F) (p q : ℤ) :
    ent L F L F (C.id _) p q = if h : p = q then eqHom C F h else 0 := by
  rw [id_matrix L hL F, ent_matrix L hL F L hL F hF hF]

theorem ent_zero_src (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f : C.Hom (finBiprod C L F) (finBiprod C M G)) (p q : ℤ) (hp : p ∉ L) :
    ent L F M G f p q = 0 := by
  unfold ent
  rw [inj_out L F p hp, c_comp_zero, c_comp_zero]

theorem ent_zero_tgt (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f : C.Hom (finBiprod C L F) (finBiprod C M G)) (p q : ℤ) (hq : q ∉ M) :
    ent L F M G f p q = 0 := by
  unfold ent
  rw [prj_out M G q hq, c_zero_comp]

theorem ent_add (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f g : C.Hom (finBiprod C L F) (finBiprod C M G)) (p q : ℤ) :
    ent L F M G (f + g) p q = ent L F M G f p q + ent L F M G g p q := by
  unfold ent
  rw [C.add_comp, C.comp_add]

theorem ent_neg (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f : C.Hom (finBiprod C L F) (finBiprod C M G)) (p q : ℤ) :
    ent L F M G (-f) p q = -ent L F M G f p q := by
  unfold ent
  rw [c_neg_comp, c_comp_neg]

theorem ent_sub (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f g : C.Hom (finBiprod C L F) (finBiprod C M G)) (p q : ℤ) :
    ent L F M G (f - g) p q = ent L F M G f p q - ent L F M G g p q := by
  unfold ent
  rw [c_sub_comp, c_comp_sub]

theorem tensor_id_zero_left {A : C.Obj} (B : C.Obj) (hA : C.id A = 0) :
    C.id (C.tensorObj A B) = 0 := by
  rw [← C.tensor_id, hA, c_tensor_zero_left]

theorem ZO_tens (X Y : BoundedComplex C) (n : ℤ) :
    ZO (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p))) := by
  intro a ha
  rw [mem_intRange] at ha
  exact tensor_id_zero_left _ (X.zero_outside a (by omega))

theorem nd (lo hi : ℤ) : (intRange lo hi).Nodup := nodup_intRange lo hi

/-- eqHom-d words: any eqHom ∘ d ∘ eqHom with the same endpoints agree. -/
theorem dword (Y : BoundedComplex C) {a b u u' : ℤ} (h1 : a = u) (h2 : u + 1 = b)
    (h1' : a = u') (h2' : u' + 1 = b) :
    C.comp (eqHom C Y.obj h2) (C.comp (Y.d u) (eqHom C Y.obj h1)) =
      C.comp (eqHom C Y.obj h2') (C.comp (Y.d u') (eqHom C Y.obj h1')) := by
  subst h1 h1' h2
  rfl

theorem dword_l (Y : BoundedComplex C) {a b u' : ℤ} (h2 : a + 1 = b)
    (h1' : a = u') (h2' : u' + 1 = b) :
    C.comp (eqHom C Y.obj h2) (Y.d a) =
      C.comp (eqHom C Y.obj h2') (C.comp (Y.d u') (eqHom C Y.obj h1')) := by
  subst h1' h2
  rw [eqHom_rfl, eqHom_rfl, C.comp_id]

theorem dword_r (Y : BoundedComplex C) {a u : ℤ} (h1 : a = u)
    : C.comp (Y.d u) (eqHom C Y.obj h1) =
      C.comp (eqHom C Y.obj (congrArg (· + 1) h1)) (Y.d a) := by
  subst h1
  rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]

theorem eqHom_comp_eqHom (F : ℤ → C.Obj) {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) {W : C.Obj}
    (f : C.Hom W (F a)) :
    C.comp (eqHom C F h₂) (C.comp (eqHom C F h₁) f) = C.comp (eqHom C F (h₁.trans h₂)) f := by
  rw [C.comp_assoc, eqHom_trans]

end Ent

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section Sh

variable {C : AddMonoidalCat}

theorem ent_comp_one (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (N : List ℤ) (H : ℤ → C.Obj)
    (g : C.Hom (finBiprod C M G) (finBiprod C N H)) (f : C.Hom (finBiprod C L F) (finBiprod C M G))
    (p r q₀ : ℤ) (hf : ∀ q, q ≠ q₀ → ent L F M G f p q = 0) :
    ent L F N H (C.comp g f) p r = C.comp (ent M G N H g q₀ r) (ent L F M G f p q₀) := by
  rw [ent_comp L F M hM G N H]
  exact sum_one M hM _ q₀ (fun q hq => by rw [hf q hq, c_comp_zero])
    (fun h => by rw [ent_zero_tgt L F M G f p q₀ h, c_comp_zero])

theorem ent_comp_one' (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (N : List ℤ) (H : ℤ → C.Obj)
    (g : C.Hom (finBiprod C M G) (finBiprod C N H)) (f : C.Hom (finBiprod C L F) (finBiprod C M G))
    (p r q₀ : ℤ) (hg : ∀ q, q ≠ q₀ → ent M G N H g q r = 0) :
    ent L F N H (C.comp g f) p r = C.comp (ent M G N H g q₀ r) (ent L F M G f p q₀) := by
  rw [ent_comp L F M hM G N H]
  exact sum_one M hM _ q₀ (fun q hq => by rw [hg q hq, c_zero_comp])
    (fun h => by rw [ent_zero_src M G N H g q₀ r h, c_zero_comp])

theorem ent_comp_two (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (N : List ℤ) (H : ℤ → C.Obj)
    (g : C.Hom (finBiprod C M G) (finBiprod C N H)) (f : C.Hom (finBiprod C L F) (finBiprod C M G))
    (p r q₁ q₂ : ℤ) (hne : q₁ ≠ q₂) (hf : ∀ q, q ≠ q₁ → q ≠ q₂ → ent L F M G f p q = 0) :
    ent L F N H (C.comp g f) p r = C.comp (ent M G N H g q₁ r) (ent L F M G f p q₁) +
      C.comp (ent M G N H g q₂ r) (ent L F M G f p q₂) := by
  rw [ent_comp L F M hM G N H]
  exact sum_two M hM _ q₁ q₂ hne (fun q h1 h2 => by rw [hf q h1 h2, c_comp_zero])
    (fun h => by rw [ent_zero_tgt L F M G f p q₁ h, c_comp_zero])
    (fun h => by rw [ent_zero_tgt L F M G f p q₂ h, c_comp_zero])

theorem ent_comp_zero (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (N : List ℤ) (H : ℤ → C.Obj)
    (g : C.Hom (finBiprod C M G) (finBiprod C N H)) (f : C.Hom (finBiprod C L F) (finBiprod C M G))
    (p r : ℤ) (h : ∀ q, C.comp (ent M G N H g q r) (ent L F M G f p q) = 0) :
    ent L F N H (C.comp g f) p r = 0 := by
  rw [ent_comp L F M hM G N H]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨q, _, rfl⟩ := hx
  exact h q

theorem ent_tdiff (X Y : BoundedComplex C) (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
      (totalTensorDiff X Y n) p q = totalTensorDiffEntry X Y n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y n) (ZO_tens X Y (n + 1)) _ p q

theorem eqHom_shift (X : BoundedComplex C) {a b : ℤ} (h : a = b) :
    eqHom C (shiftComplex X).obj h = eqHom C X.obj (congrArg (· + 1) h) := by
  subst h; rfl

theorem tensor_eqHom_id (F G : ℤ → C.Obj) {a b : ℤ} (h1 : a = a) (h2 : b = b) :
    C.tensorHom (eqHom C F h1) (eqHom C G h2) = C.id _ := by
  rw [eqHom_rfl, eqHom_rfl, C.tensor_id]

/-- monomial matrices with inverse. -/
theorem mono_inv (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (hF : ZO L F) (hG : ZO M G) (σ τ : ℤ → ℤ) (hστ : ∀ p, τ (σ p) = p)
    (hτσ : ∀ q, σ (τ q) = q)
    (m : ∀ p q, C.Hom (F p) (G q)) (m' : ∀ q p, C.Hom (G q) (F p))
    (hm : ∀ p q, q ≠ σ p → m p q = 0) (hm' : ∀ q p, q ≠ σ p → m' q p = 0)
    (h1 : ∀ p, C.comp (m' (σ p) p) (m p (σ p)) = C.id (F p)) :
    C.comp (biprodMatrix C M L G F m') (biprodMatrix C L M F G m) = C.id (finBiprod C L F) := by
  refine ent_ext L hL F L hL F _ _ (fun p p' => ?_)
  rw [ent_comp_one L F M hM G L F _ _ p p' (σ p) (fun q hq => by
      rw [ent_matrix L hL F M hM G hF hG, hm p q hq]),
    ent_matrix L hL F M hM G hF hG, ent_matrix M hM G L hL F hG hF, ent_id L hL F hF]
  by_cases hp : p = p'
  · subst hp
    rw [h1, dif_pos rfl, eqHom_rfl]
  · rw [hm' (σ p) p' (fun h => hp (by rw [← hστ p, h, hστ])), c_zero_comp, dif_neg hp]

end Sh

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section LSh

variable {C : AddMonoidalCat}

def lshE (X Y : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
      (C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) :=
  if h : q = p + 1 then C.tensorHom (eqHom C X.obj h.symm) (eqHom C Y.obj (by omega)) else 0

def lshI (X Y : BoundedComplex C) (n q p : ℤ) :
    C.Hom (C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
      (C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p))) :=
  if h : q = p + 1 then C.tensorHom (eqHom C X.obj h) (eqHom C Y.obj (by omega)) else 0

def lshM (X Y : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens (shiftComplex X) Y).obj n) ((shiftComplex (tens X Y)).obj n) :=
  biprodMatrix C (intRange (shiftComplex X).lo (shiftComplex X).hi) (intRange X.lo X.hi)
    (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (lshE X Y n)

def lshIM (X Y : BoundedComplex C) (n : ℤ) :
    C.Hom ((shiftComplex (tens X Y)).obj n) ((tens (shiftComplex X) Y).obj n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange (shiftComplex X).lo (shiftComplex X).hi)
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
    (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p))) (lshI X Y n)

theorem ent_lsh (X Y : BoundedComplex C) (n p q : ℤ) :
    ent (intRange (shiftComplex X).lo (shiftComplex X).hi) (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (lshM X Y n) p q =
      lshE X Y n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens (shiftComplex X) Y n) (ZO_tens X Y (n + 1)) _ p q

theorem ent_lshI (X Y : BoundedComplex C) (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
      (intRange (shiftComplex X).lo (shiftComplex X).hi) (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
      (lshIM X Y n) q p = lshI X Y n q p :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y (n + 1)) (ZO_tens (shiftComplex X) Y n) _ q p

theorem ent_dsh (X Y : BoundedComplex C) (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      ((shiftComplex (tens X Y)).d n) p q = -totalTensorDiffEntry X Y (n + 1) p q :=
  (ent_neg _ _ _ _ (totalTensorDiff X Y (n + 1)) p q).trans (congrArg Neg.neg (ent_tdiff X Y (n + 1) p q))

theorem ent_dtens (X Y : BoundedComplex C) (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
      ((tens X Y).d n) p q = totalTensorDiffEntry X Y n p q :=
  ent_tdiff X Y n p q

theorem lsh_comm (X Y : BoundedComplex C) (n : ℤ) :
    C.comp ((shiftComplex (tens X Y)).d n) (lshM X Y n) =
      C.comp (lshM X Y (n + 1)) ((tens (shiftComplex X) Y).d n) := by
  refine ent_ext (intRange (shiftComplex X).lo (shiftComplex X).hi) (nd _ _)
    (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p))) (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q))) _ _ (fun p q => ?_)
  by_cases hq1 : q = p + 1
  · subst hq1
    refine (ent_comp_one _ _ (intRange X.lo X.hi) (nd _ _)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      ((shiftComplex (tens X Y)).d n) (lshM X Y n) p (p + 1) (p + 1) ?_).trans
      (Eq.trans ?_ (ent_comp_one' (intRange (shiftComplex X).lo (shiftComplex X).hi)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
      (intRange (shiftComplex X).lo (shiftComplex X).hi) (nd _ _)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      (lshM X Y (n + 1)) ((tens (shiftComplex X) Y).d n) p (p + 1) p ?_).symm)
    · intro q hq
      rw [ent_lsh]; unfold lshE; rw [dif_neg hq]
    · rw [ent_dsh, ent_lsh, ent_lsh, ent_dtens (shiftComplex X) Y n p p,
        E_diag X Y (n + 1) (p + 1) (p + 1) rfl, E_diag (shiftComplex X) Y n p p rfl]
      unfold lshE
      rw [dif_pos rfl, dif_pos rfl, c_neg_comp, c_zsmul_comp, c_comp_zsmul]
      erw [← C.tensor_comp, ← C.tensor_comp]
      rw [sg_succ, neg_smul, neg_neg]
      congr 2
      simp only [← C.comp_assoc, dword_r, eqHom_comp_eqHom]
    · intro q hq
      rw [ent_lsh]; unfold lshE; rw [dif_neg (by omega)]
  have LHS1 := ent_comp_one _ _ (intRange X.lo X.hi) (nd _ _)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      ((shiftComplex (tens X Y)).d n) (lshM X Y n) p q (p + 1) (fun q hq => by
        rw [ent_lsh]; unfold lshE; rw [dif_neg hq])
  refine LHS1.trans ?_
  rw [ent_dsh, ent_lsh]
  by_cases hq2 : q = p + 1 + 1
  · subst hq2
    refine Eq.trans ?_ (ent_comp_one' (intRange (shiftComplex X).lo (shiftComplex X).hi)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
      (intRange (shiftComplex X).lo (shiftComplex X).hi) (nd _ _)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      (lshM X Y (n + 1)) ((tens (shiftComplex X) Y).d n) p (p + 1 + 1) (p + 1) (fun q hq => by
        rw [ent_lsh]; unfold lshE; rw [dif_neg (by omega)])).symm
    rw [ent_lsh, ent_dtens (shiftComplex X) Y n p (p + 1),
      E_succ X Y (n + 1) (p + 1) (p + 1 + 1) rfl, E_succ (shiftComplex X) Y n p (p + 1) rfl]
    unfold lshE
    rw [dif_pos rfl, dif_pos rfl]
    erw [← C.tensor_comp]
    rw [c_neg_comp]
    erw [← C.tensor_comp]
    show _ = C.tensorHom (C.comp _ (C.comp _ (-(X.d (p + 1))))) _
    erw [c_comp_neg, c_comp_neg, c_tensor_neg_left]
    congr 2
    simp only [eqHom_rfl, C.id_comp, C.comp_id, eqHom_shift]
    erw [C.id_comp, C.id_comp, C.comp_id]
  · rw [E_other X Y (n + 1) (p + 1) q hq1 hq2, neg_zero, c_zero_comp]
    refine Eq.symm (ent_comp_zero (intRange (shiftComplex X).lo (shiftComplex X).hi)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n - p)))
      (intRange (shiftComplex X).lo (shiftComplex X).hi) (nd _ _)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      (lshM X Y (n + 1)) ((tens (shiftComplex X) Y).d n) p q (fun p' => ?_))
    rw [ent_lsh, ent_dtens (shiftComplex X) Y n p p']
    unfold lshE
    split_ifs with h
    · rw [E_other (shiftComplex X) Y n p p' (by omega) (by omega), c_comp_zero]
    · exact c_zero_comp _

def mkIso {A B : BoundedComplex C} (f : ChainMap A B) (g : ∀ n, C.Hom (B.obj n) (A.obj n))
    (h1 : ∀ n, C.comp (g n) (f.f n) = C.id _) (h2 : ∀ n, C.comp (f.f n) (g n) = C.id _) :
    ChainIso A B where
  toFun := f
  invFun := {
    f := g
    comm := fun n => by
      calc C.comp (A.d n) (g n) = C.comp (C.comp (g (n + 1)) (f.f (n + 1))) (C.comp (A.d n) (g n)) := by
            rw [h1, C.id_comp]
        _ = C.comp (g (n + 1)) (C.comp (C.comp (f.f (n + 1)) (A.d n)) (g n)) := by
            simp only [C.comp_assoc]
        _ = C.comp (g (n + 1)) (C.comp (C.comp (B.d n) (f.f n)) (g n)) := by rw [f.comm]
        _ = C.comp (g (n + 1)) (B.d n) := by rw [← C.comp_assoc, h2, C.comp_id] }
  inv_to := h1
  to_inv := h2

theorem lsh_inv1 (X Y : BoundedComplex C) (n : ℤ) :
    C.comp (lshIM X Y n) (lshM X Y n) = C.id _ :=
  mono_inv _ (nd _ _) _ _ (nd _ _) _ (ZO_tens (shiftComplex X) Y n) (ZO_tens X Y (n + 1))
    (fun p => p + 1) (fun q => q - 1) (fun p => by simp) (fun q => by simp) (lshE X Y n) (lshI X Y n)
    (fun p q hq => by unfold lshE; rw [dif_neg hq])
    (fun q p hq => by unfold lshI; rw [dif_neg hq])
    (fun p => by
      unfold lshE lshI
      rw [dif_pos rfl, dif_pos rfl]
      erw [← C.tensor_comp, eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id])

theorem lsh_inv2 (X Y : BoundedComplex C) (n : ℤ) :
    C.comp (lshM X Y n) (lshIM X Y n) = C.id _ :=
  mono_inv _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y (n + 1)) (ZO_tens (shiftComplex X) Y n)
    (fun q => q - 1) (fun p => p + 1) (fun q => by simp) (fun p => by simp) (lshI X Y n) (lshE X Y n)
    (fun q p hq => by unfold lshI; rw [dif_neg (by omega)])
    (fun p q hq => by unfold lshE; rw [dif_neg (by omega)])
    (fun q => by
      unfold lshE lshI
      rw [dif_pos (by omega), dif_pos (by omega)]
      erw [← C.tensor_comp, eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id])

def leftShift (X Y : BoundedComplex C) : ChainIso (tens (shiftComplex X) Y) (shiftComplex (tens X Y)) :=
  mkIso ⟨lshM X Y, lsh_comm X Y⟩ (lshIM X Y) (lsh_inv1 X Y) (lsh_inv2 X Y)

end LSh

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section RSh

variable {C : AddMonoidalCat}

def rshE (X Y : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p)))
      (C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) :=
  if h : q = p then sg p • C.tensorHom (eqHom C X.obj h.symm) (eqHom C Y.obj (by omega)) else 0

def rshI (X Y : BoundedComplex C) (n q p : ℤ) :
    C.Hom (C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
      (C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p))) :=
  if h : q = p then sg p • C.tensorHom (eqHom C X.obj h) (eqHom C Y.obj (by omega)) else 0

def rshM (X Y : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens X (shiftComplex Y)).obj n) ((shiftComplex (tens X Y)).obj n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
    (fun p => C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p)))
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (rshE X Y n)

def rshIM (X Y : BoundedComplex C) (n : ℤ) :
    C.Hom ((shiftComplex (tens X Y)).obj n) ((tens X (shiftComplex Y)).obj n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange X.lo X.hi)
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
    (fun p => C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p))) (rshI X Y n)

theorem ent_rsh (X Y : BoundedComplex C) (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (rshM X Y n) p q =
      rshE X Y n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X (shiftComplex Y) n) (ZO_tens X Y (n + 1)) _ p q

theorem rsh_comm (X Y : BoundedComplex C) (n : ℤ) :
    C.comp ((shiftComplex (tens X Y)).d n) (rshM X Y n) =
      C.comp (rshM X Y (n + 1)) ((tens X (shiftComplex Y)).d n) := by
  refine ent_ext (intRange X.lo X.hi) (nd _ _)
    (fun p => C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p))) (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q))) _ _ (fun p q => ?_)
  refine (ent_comp_one _ _ (intRange X.lo X.hi) (nd _ _)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      ((shiftComplex (tens X Y)).d n) (rshM X Y n) p q p (fun q hq => by
        rw [ent_rsh]; unfold rshE; erw [dif_neg hq])).trans
      (Eq.trans ?_ (ent_comp_one' (intRange X.lo X.hi)
      (fun p => C.tensorObj (X.obj p) ((shiftComplex Y).obj (n - p)))
      (intRange X.lo X.hi) (nd _ _)
      (fun p => C.tensorObj (X.obj p) ((shiftComplex Y).obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      (rshM X Y (n + 1)) ((tens X (shiftComplex Y)).d n) p q q (fun p' hp => by
        rw [ent_rsh]; unfold rshE; erw [dif_neg (Ne.symm hp)])).symm)
  rw [ent_dsh, ent_rsh, ent_rsh, ent_dtens X (shiftComplex Y) n p q]
  unfold rshE
  erw [dif_pos rfl, dif_pos rfl]
  by_cases h0 : q = p
  · subst h0
    erw [E_diag X Y (n + 1) q q rfl, E_diag X (shiftComplex Y) n q q rfl, c_neg_comp, c_zsmul_comp,
      c_comp_zsmul, c_comp_zsmul, c_zsmul_comp, smul_smul, smul_smul, sg_sq]
    erw [← C.tensor_comp, ← C.tensor_comp]
    erw [eqHom_shift]
    show _ = (1 : ℤ) • C.tensorHom _ (C.comp _ (C.comp _ (-(Y.d (n - q + 1)))))
    erw [one_smul, one_smul, c_comp_neg, c_comp_neg, c_tensor_neg_right]
    congr 2
    simp only [← C.comp_assoc, dword_r, eqHom_comp_eqHom]
  by_cases h1 : q = p + 1
  · subst h1
    erw [E_succ X Y (n + 1) p (p + 1) rfl, E_succ X (shiftComplex Y) n p (p + 1) rfl, c_neg_comp,
      c_comp_zsmul, c_zsmul_comp, sg_succ, neg_smul]
    erw [← C.tensor_comp, ← C.tensor_comp]
    erw [eqHom_shift]
    congr 2
    all_goals (try simp only [eqHom_rfl, C.id_comp, C.comp_id])
    all_goals (erw [eqHom_trans, eqHom_trans])
    all_goals rfl
  · erw [E_other X Y (n + 1) p q h0 h1, E_other X (shiftComplex Y) n p q h0 h1, neg_zero]
    erw [c_zero_comp, c_comp_zero]

theorem rsh_inv1 (X Y : BoundedComplex C) (n : ℤ) :
    C.comp (rshIM X Y n) (rshM X Y n) = C.id _ :=
  mono_inv _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X (shiftComplex Y) n) (ZO_tens X Y (n + 1))
    (fun p => p) (fun q => q) (fun p => rfl) (fun q => rfl) (rshE X Y n) (rshI X Y n)
    (fun p q hq => by unfold rshE; erw [dif_neg hq])
    (fun q p hq => by unfold rshI; erw [dif_neg hq])
    (fun p => by
      unfold rshE rshI
      erw [dif_pos rfl, dif_pos rfl, c_zsmul_comp, c_comp_zsmul]; rw [smul_smul, sg_sq, one_smul]
      erw [← C.tensor_comp, eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id]
      rfl)

theorem rsh_inv2 (X Y : BoundedComplex C) (n : ℤ) :
    C.comp (rshM X Y n) (rshIM X Y n) = C.id _ :=
  mono_inv _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y (n + 1)) (ZO_tens X (shiftComplex Y) n)
    (fun p => p) (fun q => q) (fun p => rfl) (fun q => rfl) (rshI X Y n) (rshE X Y n)
    (fun q p hq => by unfold rshI; erw [dif_neg (Ne.symm hq)])
    (fun p q hq => by unfold rshE; erw [dif_neg (Ne.symm hq)])
    (fun p => by
      unfold rshE rshI
      erw [dif_pos rfl, dif_pos rfl, c_zsmul_comp, c_comp_zsmul]; rw [smul_smul, sg_sq, one_smul]
      erw [← C.tensor_comp, eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id])

def rightShift (X Y : BoundedComplex C) : ChainIso (tens X (shiftComplex Y)) (shiftComplex (tens X Y)) :=
  mkIso ⟨rshM X Y, rsh_comm X Y⟩ (rshIM X Y) (rsh_inv1 X Y) (rsh_inv2 X Y)

theorem tc3 (X Y : BoundedComplex C) (n : ℤ) :
    (compChainMap (shiftMap (rightShift X Y).toFun) (leftShift X (shiftComplex Y)).toFun).f n =
      (negChainMap (compChainMap (shiftMap (leftShift X Y).toFun)
        (rightShift (shiftComplex X) Y).toFun)).f n := by
  show C.comp (rshM X Y (n + 1)) (lshM X (shiftComplex Y) n) =
    -(C.comp (lshM X Y (n + 1)) (rshM (shiftComplex X) Y n))
  refine ent_ext (intRange (shiftComplex X).lo (shiftComplex X).hi) (nd _ _)
    (fun p => C.tensorObj ((shiftComplex X).obj p) ((shiftComplex Y).obj (n - p)))
    (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q))) _ _ (fun p q => ?_)
  refine (ent_comp_one _ _ (intRange X.lo X.hi) (nd _ _)
      (fun q => C.tensorObj (X.obj q) ((shiftComplex Y).obj (n + 1 - q))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      (rshM X Y (n + 1)) (lshM X (shiftComplex Y) n) p q (p + 1) (fun q hq => by
        rw [ent_lsh]; unfold lshE; rw [dif_neg hq])).trans
      (Eq.trans ?_ (ent_neg (intRange (shiftComplex X).lo (shiftComplex X).hi)
    (fun p => C.tensorObj ((shiftComplex X).obj p) ((shiftComplex Y).obj (n - p)))
    (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
    (C.comp (lshM X Y (n + 1)) (rshM (shiftComplex X) Y n)) p q).symm)
  erw [ent_comp_one _ _ (intRange (shiftComplex X).lo (shiftComplex X).hi) (nd _ _)
      (fun p => C.tensorObj ((shiftComplex X).obj p) (Y.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 + 1 - q)))
      (lshM X Y (n + 1)) (rshM (shiftComplex X) Y n) p q p (fun q hq => by
        rw [ent_rsh]; unfold rshE; erw [dif_neg hq])]
  rw [ent_lsh, ent_rsh, ent_lsh, ent_rsh]
  unfold lshE rshE
  by_cases hq : q = p + 1
  · subst hq
    erw [dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, c_zsmul_comp, c_comp_zsmul]
    rw [sg_succ, neg_smul, neg_inj]
    congr 1
    erw [← C.tensor_comp, ← C.tensor_comp]
    congr 1
    all_goals first
      | rfl
      | (erw [eqHom_trans]; rfl)
      | (rw [eqHom_shift]; erw [eqHom_trans]; rfl)
      | (erw [eqHom_trans, eqHom_trans]; rfl)
      | (rw [eqHom_shift]; erw [eqHom_trans, eqHom_trans]; rfl)
      | (rw [eqHom_shift]; erw [eqHom_trans, eqHom_trans])
      | (rw [eqHom_shift]; erw [eqHom_trans])
      | (erw [eqHom_trans, eqHom_trans])
      | (erw [eqHom_trans])
  · erw [dif_neg hq, dif_neg hq]
    erw [c_zero_comp, c_zero_comp, neg_zero]

end RSh

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section Unit

variable {C : AddMonoidalCat}

def oc {A B : C.Obj} (h : A = B) : C.Hom A B := h ▸ C.id A

theorem oc_rfl (A : C.Obj) : oc (rfl : A = A) = C.id A := rfl

theorem oc_comp {A B D : C.Obj} (h : A = B) (h' : B = D) :
    C.comp (oc h') (oc h) = oc (h.trans h') := by
  subst h h'; exact C.id_comp _

theorem oc_self {A : C.Obj} (h : A = A) : oc h = C.id A := rfl

theorem uobj_eq (C : AddMonoidalCat) {p : ℤ} (h : p = 0) : (unitComplex C).obj p = C.unit :=
  if_pos h

theorem uobj_ne (C : AddMonoidalCat) {p : ℤ} (h : ¬p = 0) : (unitComplex C).obj p = C.zeroObj :=
  if_neg h

theorem uid_zero (C : AddMonoidalCat) {p : ℤ} (h : ¬p = 0) : C.id ((unitComplex C).obj p) = 0 :=
  (unitComplex C).zero_outside p (by
    show p < 0 ∨ 0 < p
    omega)

theorem oc_eqHomU {a b : ℤ} (k : a = b) (hb : b = 0) (ha : a = 0) :
    C.comp (oc (uobj_eq C hb)) (eqHom C (unitComplex C).obj k) = oc (uobj_eq C ha) := by
  subst k; rw [eqHom_rfl, C.comp_id]

theorem eqHomU_oc {a b : ℤ} (k : a = b) (hb : b = 0) (ha : a = 0) :
    C.comp (eqHom C (unitComplex C).obj k) (oc (uobj_eq C ha).symm) = oc (uobj_eq C hb).symm := by
  subst k; rw [eqHom_rfl, C.id_comp]

theorem inl_mem0 : (0 : ℤ) ∈ intRange 0 0 := by rw [mem_intRange]; omega

theorem matrix_inj (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (m : ∀ a b, C.Hom (F a) (G b)) (p : ℤ) (hp : p ∈ L) :
    C.comp (biprodMatrix C L M F G m) (inj L F p) = biprodTo C M G (F p) (m p) := by
  unfold biprodMatrix
  rw [from_inj L hL, if_pos hp]

/-! Left unitor. -/

def luE (X : BoundedComplex C) (n p : ℤ) :
    C.Hom (C.tensorObj ((unitComplex C).obj p) (X.obj (n - p))) (X.obj n) :=
  if h : p = 0 then
    C.comp (C.leftUnitorHom (X.obj n)) (C.tensorHom (oc (uobj_eq C h)) (eqHom C X.obj (by omega)))
  else 0

def luI (X : BoundedComplex C) (n p : ℤ) :
    C.Hom (X.obj n) (C.tensorObj ((unitComplex C).obj p) (X.obj (n - p))) :=
  if h : p = 0 then
    C.comp (C.tensorHom (oc (uobj_eq C h).symm) (eqHom C X.obj (by omega))) (C.leftUnitorInv (X.obj n))
  else 0

def luM (X : BoundedComplex C) (n : ℤ) : C.Hom (finBiprod C (intRange 0 0)
    (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))) (X.obj n) :=
  biprodFrom C (intRange 0 0) (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))
    (X.obj n) (luE X n)

def luIM (X : BoundedComplex C) (n : ℤ) : C.Hom (X.obj n) (finBiprod C (intRange 0 0)
    (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))) :=
  biprodTo C (intRange 0 0) (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))
    (X.obj n) (luI X n)

theorem lu_inv2 (X : BoundedComplex C) (n : ℤ) : C.comp (luM X n) (luIM X n) = C.id _ := by
  unfold luM luIM
  rw [from_to, sum_one _ (nd _ _) _ 0 (fun b hb => by unfold luE; rw [dif_neg hb, c_zero_comp])
    (fun h => absurd inl_mem0 h)]
  unfold luE luI
  rw [dif_pos rfl, dif_pos rfl, ← C.comp_assoc, C.comp_assoc (C.tensorHom _ _), ← C.tensor_comp,
    oc_comp, eqHom_trans, oc_self, eqHom_rfl, C.tensor_id, C.id_comp, C.leftUnitor_hom_inv]

theorem lu_inv1 (X : BoundedComplex C) (n : ℤ) : C.comp (luIM X n) (luM X n) = C.id _ := by
  have hZ : ZO (intRange 0 0) (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p))) :=
    ZO_tens (unitComplex C) X n
  refine ent_ext (intRange 0 0) (nd _ _) _ (intRange 0 0) (nd _ _) _ _ _ (fun p q => ?_)
  rw [ent_id _ (nd _ _) _ hZ]
  unfold ent luIM luM
  rw [← C.comp_assoc, from_inj _ (nd _ _), C.comp_assoc, prj_to _ (nd _ _)]
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      rw [if_pos inl_mem0, if_pos inl_mem0, dif_pos rfl]
      unfold luE luI
      rw [dif_pos rfl, dif_pos rfl, ← C.comp_assoc, C.comp_assoc (C.leftUnitorInv _),
        C.leftUnitor_inv_hom, C.id_comp, ← C.tensor_comp, oc_comp, eqHom_trans, oc_self, eqHom_rfl,
        C.tensor_id, eqHom_rfl]
    · have hpq : p ≠ q := by omega
      rw [dif_neg hpq]
      unfold luI
      rw [dif_neg hq]
      split_ifs <;> simp only [c_zero_comp, c_comp_zero]
  · exact (hom_zero_of_src (tensor_id_zero_left _ (uid_zero C hp)) _).trans
      (hom_zero_of_src (tensor_id_zero_left _ (uid_zero C hp)) _).symm

theorem sg_zero : sg 0 = 1 := by unfold sg; norm_num

theorem lu_comm (X : BoundedComplex C) (n : ℤ) :
    C.comp (X.d n) (luM X n) = C.comp (luM X (n + 1)) ((tens (unitComplex C) X).d n) := by
  apply ext_from (intRange 0 0) (nd _ _) (fun p => C.tensorObj ((unitComplex C).obj p) (X.obj (n - p)))
  intro a ha
  have ha0 : a = 0 := by rw [mem_intRange] at ha; omega
  subst ha0
  rw [← C.comp_assoc]
  erw [← C.comp_assoc]
  unfold luM
  show _ = C.comp _ (C.comp (biprodMatrix C _ _ _ _ _) _)
  erw [matrix_inj _ (nd _ _) _ _ _ _ _ inl_mem0, from_inj _ (nd _ _), if_pos inl_mem0, from_to,
    sum_one _ (nd _ _) _ 0 (fun b hb => by unfold luE; rw [dif_neg hb, c_zero_comp])
      (fun h => absurd inl_mem0 h), E_diag (unitComplex C) X n 0 0 rfl, sg_zero, one_smul]
  unfold luE
  rw [dif_pos rfl, dif_pos rfl, C.comp_assoc, ← C.leftUnitor_nat, ← C.comp_assoc, ← C.comp_assoc,
    ← C.tensor_comp, ← C.tensor_comp, C.id_comp, eqHom_rfl, C.comp_id]
  congr 2
  simp only [← C.comp_assoc, dword_r, eqHom_comp_eqHom]

def leftUnitor (X : BoundedComplex C) : ChainIso (tens (unitComplex C) X) X :=
  mkIso ⟨luM X, lu_comm X⟩ (luIM X) (lu_inv1 X) (lu_inv2 X)

/-! Right unitor. -/

theorem comp_cancel {A B D : C.Obj} {g : C.Hom B A} {f : C.Hom A B} (hgf : C.comp g f = C.id _)
    (h : C.Hom D A) : C.comp g (C.comp f h) = h := by
  rw [C.comp_assoc, hgf, C.id_comp]

theorem ud_zero (C : AddMonoidalCat) (k : ℤ) : (unitComplex C).d k = 0 := rfl

def ruE (X : BoundedComplex C) (n p : ℤ) :
    C.Hom (C.tensorObj (X.obj p) ((unitComplex C).obj (n - p))) (X.obj n) :=
  if h : n - p = 0 then
    C.comp (eqHom C X.obj (by omega)) (C.comp (C.rightUnitorHom (X.obj p))
      (C.tensorHom (C.id _) (oc (uobj_eq C h))))
  else 0

def ruI (X : BoundedComplex C) (n p : ℤ) :
    C.Hom (X.obj n) (C.tensorObj (X.obj p) ((unitComplex C).obj (n - p))) :=
  if h : n - p = 0 then
    C.comp (C.tensorHom (C.id _) (oc (uobj_eq C h).symm))
      (C.comp (C.rightUnitorInv (X.obj p)) (eqHom C X.obj (by omega)))
  else 0

def ruM (X : BoundedComplex C) (n : ℤ) : C.Hom (finBiprod C (intRange X.lo X.hi)
    (fun p => C.tensorObj (X.obj p) ((unitComplex C).obj (n - p)))) (X.obj n) :=
  biprodFrom C _ _ (X.obj n) (ruE X n)

def ruIM (X : BoundedComplex C) (n : ℤ) : C.Hom (X.obj n) (finBiprod C (intRange X.lo X.hi)
    (fun p => C.tensorObj (X.obj p) ((unitComplex C).obj (n - p)))) :=
  biprodTo C _ _ (X.obj n) (ruI X n)

theorem ru_inv2 (X : BoundedComplex C) (n : ℤ) : C.comp (ruM X n) (ruIM X n) = C.id _ := by
  unfold ruM ruIM
  rw [from_to, listsum_single _ (nd _ _) _ n (fun b _ hb => by
    unfold ruE; rw [dif_neg (by omega), c_zero_comp])]
  split_ifs with hn
  · unfold ruE ruI
    rw [dif_pos (by omega), dif_pos (by omega), ← C.comp_assoc, ← C.comp_assoc,
      C.comp_assoc (C.tensorHom _ _), ← C.tensor_comp, oc_comp, oc_self, C.id_comp, C.tensor_id,
      C.id_comp, C.comp_assoc (C.rightUnitorHom _), C.rightUnitor_hom_inv, C.id_comp, eqHom_trans,
      eqHom_rfl]
  · rw [mem_intRange] at hn
    exact (X.zero_outside n (by omega)).symm

theorem ru_inv1 (X : BoundedComplex C) (n : ℤ) : C.comp (ruIM X n) (ruM X n) = C.id _ := by
  have hZ : ZO (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) ((unitComplex C).obj (n - p))) :=
    ZO_tens X (unitComplex C) n
  refine ent_ext (intRange X.lo X.hi) (nd _ _) _ (intRange X.lo X.hi) (nd _ _) _ _ _ (fun p q => ?_)
  rw [ent_id _ (nd _ _) _ hZ]
  unfold ent ruIM ruM
  rw [← C.comp_assoc, from_inj _ (nd _ _), C.comp_assoc, prj_to _ (nd _ _)]
  by_cases h0 : n - p = 0
  swap
  · exact (hom_zero_of_src (tensor_id_zero_right _ (uid_zero C h0)) _).trans
      (hom_zero_of_src (tensor_id_zero_right _ (uid_zero C h0)) _).symm
  by_cases hp : p ∈ intRange X.lo X.hi
  swap
  · rw [if_neg hp, c_comp_zero]
    exact (hom_zero_of_src (hZ p hp) _).symm
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos hp, if_pos hp, dif_pos rfl, eqHom_rfl]
    unfold ruE ruI
    rw [dif_pos h0, dif_pos h0]
    simp only [← C.comp_assoc]
    rw [eqHom_comp_eqHom, eqHom_rfl, C.id_comp, comp_cancel (C.rightUnitor_inv_hom _),
      ← C.tensor_comp, oc_comp, oc_self, C.id_comp, C.tensor_id]
  · rw [dif_neg hpq]
    unfold ruI
    rw [dif_neg (by omega)]
    split_ifs <;> simp only [c_zero_comp, c_comp_zero]

theorem ru_comm (X : BoundedComplex C) (n : ℤ) :
    C.comp (X.d n) (ruM X n) = C.comp (ruM X (n + 1)) ((tens X (unitComplex C)).d n) := by
  apply ext_from (intRange X.lo X.hi) (nd _ _)
    (fun p => C.tensorObj (X.obj p) ((unitComplex C).obj (n - p)))
  intro a ha
  rw [← C.comp_assoc]
  erw [← C.comp_assoc]
  unfold ruM
  show _ = C.comp _ (C.comp (biprodMatrix C _ _ _ _ _) _)
  erw [matrix_inj _ (nd _ _) _ _ _ _ _ ha, from_inj _ (nd _ _), if_pos ha, from_to,
    sum_two _ (nd _ _) _ a (a + 1) (by omega)
      (fun b h1 h2 => by rw [E_other _ _ n a b h1 h2, c_comp_zero])
      (fun h => absurd ha h)
      (fun h => by
        rw [hom_zero_of_src (show C.id (C.tensorObj (X.obj (a + 1)) _) = 0 from
          tensor_id_zero_left _ (X.zero_outside _ (by rw [mem_intRange] at h; omega))) (ruE X (n + 1) (a + 1)),
          c_zero_comp]),
    E_diag X (unitComplex C) n a a rfl, ud_zero, c_comp_zero, c_tensor_zero_right, smul_zero,
    c_comp_zero, zero_add, E_succ X (unitComplex C) n a (a + 1) rfl]
  unfold ruE
  by_cases h0 : n - a = 0
  · rw [dif_pos h0, dif_pos (show n + 1 - (a + 1) = 0 by omega), eqHom_rfl, C.id_comp]
    simp only [← C.comp_assoc]
    rw [← C.tensor_comp, C.id_comp, oc_eqHomU _ _ h0]
    rw [show C.tensorHom (X.d a) (oc (uobj_eq C h0)) =
      C.comp (C.tensorHom (X.d a) (C.id C.unit)) (C.tensorHom (C.id (X.obj a)) (oc (uobj_eq C h0)))
      by rw [← C.tensor_comp, C.comp_id, C.id_comp]]
    try simp only [← C.comp_assoc]
    rw [C.comp_assoc (C.rightUnitorHom _), C.rightUnitor_nat, C.comp_assoc (X.d n), dword_r]
    all_goals (try simp only [← C.comp_assoc])
    all_goals (try omega)
  · rw [dif_neg h0, dif_neg (by omega), c_comp_zero, c_zero_comp]

def rightUnitor (X : BoundedComplex C) : ChainIso (tens X (unitComplex C)) X :=
  mkIso ⟨ruM X, ru_comm X⟩ (ruIM X) (ru_inv1 X) (ru_inv2 X)

end Unit

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section Htpy

variable {C : AddMonoidalCat}

theorem htpy_trans {X Y : BoundedComplex C} {f g h : ChainMap X Y} (h1 : ChainHomotopic f g)
    (h2 : ChainHomotopic g h) : ChainHomotopic f h := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨fun n => s n + t n, fun n => ?_⟩
  have e : f.f n - h.f n = (f.f n - g.f n) + (g.f n - h.f n) := by abel
  rw [e, hs, ht]
  simp only [C.comp_add, C.add_comp]
  abel

theorem ent_eqHomT (X Y : BoundedComplex C) {m k : ℤ} (h : m = k) (p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (m - p)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (k - q)))
      (eqHom C (tens X Y).obj h) p q =
      if hpq : p = q then C.tensorHom (eqHom C X.obj hpq) (eqHom C Y.obj (by omega)) else 0 := by
  subst h
  rw [eqHom_rfl]
  refine (ent_id _ (nd _ _) _ (ZO_tens X Y m) p q).trans ?_
  split_ifs with hpq
  · subst hpq
    rw [eqHom_rfl, eqHom_rfl, eqHom_rfl, C.tensor_id]
  · rfl

theorem ent_tmap {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (ψ : ChainMap Y Y') (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
      ((tensMap φ ψ).f n) p q = mEnt φ ψ n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y n) (ZO_tens X' Y' n) _ p q

theorem gnat_r {Y Y' : BoundedComplex C} (g : ChainMap Y Y') {a w : ℤ} (h : a = w) :
    C.comp (g.f w) (eqHom C Y.obj h) = C.comp (eqHom C Y'.obj h) (g.f a) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]

theorem g_d_assoc {Y Y' : BoundedComplex C} (g : ChainMap Y Y') (k : ℤ) {W : C.Obj}
    (h : C.Hom W (Y.obj k)) :
    C.comp (g.f (k + 1)) (C.comp (Y.d k) h) = C.comp (Y'.d k) (C.comp (g.f k) h) := by
  rw [C.comp_assoc, C.comp_assoc, g.comm]

theorem snat_r {X X' : BoundedComplex C} (s : ∀ n, C.Hom (X.obj n) (X'.obj (n - 1))) {a w : ℤ}
    (h : a = w) :
    C.comp (s w) (eqHom C X.obj h) = C.comp (eqHom C X'.obj (congrArg (· - 1) h)) (s a) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.comp_id, C.id_comp]

theorem gnat_r' {Y Y' : BoundedComplex C} (g : ChainMap Y Y') {a w : ℤ} (h : a = w) {W : C.Obj}
    (f : C.Hom W (Y.obj a)) :
    C.comp (g.f w) (C.comp (eqHom C Y.obj h) f) = C.comp (eqHom C Y'.obj h) (C.comp (g.f a) f) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]

theorem dword_r' (Y : BoundedComplex C) {a u : ℤ} (h1 : a = u) {W : C.Obj} (f : C.Hom W (Y.obj a)) :
    C.comp (Y.d u) (C.comp (eqHom C Y.obj h1) f) =
      C.comp (eqHom C Y.obj (congrArg (· + 1) h1)) (C.comp (Y.d a) f) := by
  subst h1; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]

theorem snat_r' {X X' : BoundedComplex C} (s : ∀ n, C.Hom (X.obj n) (X'.obj (n - 1))) {a w : ℤ}
    (h : a = w) {W : C.Obj} (f : C.Hom W (X.obj a)) :
    C.comp (s w) (C.comp (eqHom C X.obj h) f) =
      C.comp (eqHom C X'.obj (congrArg (· - 1) h)) (C.comp (s a) f) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]

theorem sg_pred (p : ℤ) : sg p = -sg (p - 1) := by
  have := sg_succ (p - 1)
  rw [sub_add_cancel] at this
  exact this

/-- homotopy in the left variable -/
def hlE {X X' Y Y' : BoundedComplex C} (s : ∀ n, C.Hom (X.obj n) (X'.obj (n - 1)))
    (g : ChainMap Y Y') (n p q : ℤ) :
    C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p))) (C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q))) :=
  if h : q = p - 1 then
    C.tensorHom (C.comp (eqHom C X'.obj h.symm) (s p)) (C.comp (eqHom C Y'.obj (by omega)) (g.f (n - p)))
  else 0

def hlM {X X' Y Y' : BoundedComplex C} (s : ∀ n, C.Hom (X.obj n) (X'.obj (n - 1)))
    (g : ChainMap Y Y') (n : ℤ) :
    C.Hom ((tens X Y).obj n) ((tens X' Y').obj (n - 1)) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q))) (hlE s g n)

theorem ent_hl {X X' Y Y' : BoundedComplex C} (s : ∀ n, C.Hom (X.obj n) (X'.obj (n - 1)))
    (g : ChainMap Y Y') (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q)))
      (hlM s g n) p q = hlE s g n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y n) (ZO_tens X' Y' (n - 1)) _ p q

theorem htpy_left {X X' Y Y' : BoundedComplex C} (f₁ f₂ : ChainMap X X') (g : ChainMap Y Y')
    (hf : ChainHomotopic f₁ f₂) : ChainHomotopic (tensMap f₁ g) (tensMap f₂ g) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨hlM s g, fun n => ?_⟩
  refine ent_ext (intRange X.lo X.hi) (nd _ _) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q))) _ _
    (fun p q => ?_)
  have T1 := ent_comp_one' (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 + 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (eqHom C (tens X' Y').obj (Int.sub_add_cancel n 1))
    (C.comp ((tens X' Y').d (n - 1)) (hlM s g n)) p q q (fun r hr => by
      rw [ent_eqHomT, dif_neg hr])
  have T1' := ent_comp_one (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 + 1 - q)))
    ((tens X' Y').d (n - 1)) (hlM s g n) p q (p - 1) (fun r hr => by
      rw [ent_hl]; unfold hlE; rw [dif_neg hr])
  have T2 := ent_comp_one' (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n + 1 - 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (eqHom C (tens X' Y').obj (Int.add_sub_cancel n 1))
    (C.comp (hlM s g (n + 1)) ((tens X Y).d n)) p q q (fun r hr => by
      rw [ent_eqHomT, dif_neg hr])
  have T2' := ent_comp_one' (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X.lo X.hi) (nd _ _) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n + 1 - 1 - q)))
    (hlM s g (n + 1)) ((tens X Y).d n) p q (q + 1) (fun r hr => by
      rw [ent_hl]; unfold hlE; rw [dif_neg (by omega)])
  refine (ent_sub (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    ((tensMap f₁ g).f n) ((tensMap f₂ g).f n) p q).trans (Eq.trans ?_ (ent_add
    (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (C.comp (eqHom C (tens X' Y').obj (Int.sub_add_cancel n 1))
      (C.comp ((tens X' Y').d (n - 1)) (hlM s g n)))
    (C.comp (eqHom C (tens X' Y').obj (Int.add_sub_cancel n 1))
      (C.comp (hlM s g (n + 1)) ((tens X Y).d n))) p q).symm)
  erw [T1, T1', T2, T2', ent_tmap, ent_tmap, ent_eqHomT, ent_eqHomT, ent_hl, ent_hl, ent_dtens,
    ent_dtens]
  rw [dif_pos rfl, dif_pos rfl]
  unfold hlE
  rw [dif_pos rfl, dif_pos (show q = q + 1 - 1 by omega)]
  by_cases hq : q = p
  · subst hq
    rw [mEnt_self, mEnt_self, ← c_tensor_sub_left, hs q, C.tensor_add_left,
      E_succ X' Y' (n - 1) (q - 1) q (by omega), E_succ X Y n q (q + 1) rfl]
    simp only [← C.tensor_comp]
    congr 1
    · congr 1
      · simp only [← C.comp_assoc, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
      · simp only [← C.comp_assoc, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
    · congr 1
      · simp only [← C.comp_assoc, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
      · simp only [← C.comp_assoc, gnat_r, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
  by_cases hq1 : q = p - 1
  · subst hq1
    rw [mEnt_other _ _ n p (p - 1) hq, mEnt_other _ _ n p (p - 1) hq, sub_zero,
      E_diag X' Y' (n - 1) (p - 1) (p - 1) rfl, E_diag X Y n p (p - 1 + 1) (by omega),
      c_zsmul_comp, c_comp_zsmul]
    rw [c_comp_zsmul, sg_pred p, neg_smul]
    simp only [c_comp_neg, c_comp_zsmul, c_zsmul_comp, c_neg_comp]
    simp only [← C.tensor_comp]
    rw [eq_comm, ← sub_eq_add_neg, sub_eq_zero]
    congr 2
    · simp only [← C.comp_assoc, snat_r, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
    · simp only [← C.comp_assoc, gnat_r, gnat_r', dword_r, dword_r', eqHom_comp_eqHom, eqHom_rfl,
        C.id_comp, C.comp_id, ← g.comm]
  · rw [mEnt_other _ _ n p q hq, mEnt_other _ _ n p q hq, sub_zero,
      E_other X' Y' (n - 1) (p - 1) q (by omega) (by omega), E_other X Y n p (q + 1) (by omega)
      (by omega), c_zero_comp, c_comp_zero, c_comp_zero, c_comp_zero, add_zero]

def hrE {X X' Y Y' : BoundedComplex C} (f : ChainMap X X') (t : ∀ n, C.Hom (Y.obj n) (Y'.obj (n - 1)))
    (n p q : ℤ) :
    C.Hom (C.tensorObj (X.obj p) (Y.obj (n - p))) (C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q))) :=
  if h : q = p then
    sg p • C.tensorHom (C.comp (eqHom C X'.obj h.symm) (f.f p))
      (C.comp (eqHom C Y'.obj (by omega)) (t (n - p)))
  else 0

def hrM {X X' Y Y' : BoundedComplex C} (f : ChainMap X X') (t : ∀ n, C.Hom (Y.obj n) (Y'.obj (n - 1)))
    (n : ℤ) : C.Hom ((tens X Y).obj n) ((tens X' Y').obj (n - 1)) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange X'.lo X'.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q))) (hrE f t n)

theorem ent_hr {X X' Y Y' : BoundedComplex C} (f : ChainMap X X')
    (t : ∀ n, C.Hom (Y.obj n) (Y'.obj (n - 1))) (n p q : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
      (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q)))
      (hrM f t n) p q = hrE f t n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Y n) (ZO_tens X' Y' (n - 1)) _ p q

theorem f_d_assoc {X X' : BoundedComplex C} (f : ChainMap X X') (k : ℤ) {W : C.Obj}
    (h : C.Hom W (X.obj k)) :
    C.comp (f.f (k + 1)) (C.comp (X.d k) h) = C.comp (X'.d k) (C.comp (f.f k) h) := by
  rw [C.comp_assoc, C.comp_assoc, f.comm]

theorem htpy_right {X X' Y Y' : BoundedComplex C} (f : ChainMap X X') (g₁ g₂ : ChainMap Y Y')
    (hg : ChainHomotopic g₁ g₂) : ChainHomotopic (tensMap f g₁) (tensMap f g₂) := by
  obtain ⟨t, ht⟩ := hg
  refine ⟨hrM f t, fun n => ?_⟩
  refine ent_ext (intRange X.lo X.hi) (nd _ _) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q))) _ _
    (fun p q => ?_)
  have T1 := ent_comp_one' (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 + 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (eqHom C (tens X' Y').obj (Int.sub_add_cancel n 1))
    (C.comp ((tens X' Y').d (n - 1)) (hrM f t n)) p q q (fun r hr => by
      rw [ent_eqHomT, dif_neg hr])
  have T1' := ent_comp_one (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - 1 + 1 - q)))
    ((tens X' Y').d (n - 1)) (hrM f t n) p q p (fun r hr => by
      rw [ent_hr]; unfold hrE; rw [dif_neg hr])
  have T2 := ent_comp_one' (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (nd _ _) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n + 1 - 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (eqHom C (tens X' Y').obj (Int.add_sub_cancel n 1))
    (C.comp (hrM f t (n + 1)) ((tens X Y).d n)) p q q (fun r hr => by
      rw [ent_eqHomT, dif_neg hr])
  have T2' := ent_comp_one' (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X.lo X.hi) (nd _ _) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n + 1 - 1 - q)))
    (hrM f t (n + 1)) ((tens X Y).d n) p q q (fun r hr => by
      rw [ent_hr]; unfold hrE; rw [dif_neg (Ne.symm hr)])
  refine (ent_sub (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    ((tensMap f g₁).f n) ((tensMap f g₂).f n) p q).trans (Eq.trans ?_ (ent_add
    (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p)))
    (intRange X'.lo X'.hi) (fun q => C.tensorObj (X'.obj q) (Y'.obj (n - q)))
    (C.comp (eqHom C (tens X' Y').obj (Int.sub_add_cancel n 1))
      (C.comp ((tens X' Y').d (n - 1)) (hrM f t n)))
    (C.comp (eqHom C (tens X' Y').obj (Int.add_sub_cancel n 1))
      (C.comp (hrM f t (n + 1)) ((tens X Y).d n))) p q).symm)
  erw [T1, T1', T2, T2', ent_tmap, ent_tmap, ent_eqHomT, ent_eqHomT, ent_hr, ent_hr, ent_dtens,
    ent_dtens]
  rw [dif_pos rfl, dif_pos rfl]
  unfold hrE
  rw [dif_pos rfl, dif_pos rfl]
  by_cases hq : q = p
  · subst hq
    rw [mEnt_self, mEnt_self, ← c_tensor_sub_right, ht (n - q), C.tensor_add_right,
      E_diag X' Y' (n - 1) q q rfl, E_diag X Y n q q rfl]
    simp only [c_comp_zsmul, c_zsmul_comp, smul_smul, sg_sq, one_smul]
    simp only [← C.tensor_comp]
    congr 1
    · congr 1
      · simp only [← C.comp_assoc, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
      · simp only [← C.comp_assoc, dword_r', eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
    · congr 1
      · simp only [← C.comp_assoc, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
      · simp only [← C.comp_assoc, snat_r', eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
  by_cases hq1 : q = p + 1
  · subst hq1
    rw [mEnt_other _ _ n p (p + 1) hq, mEnt_other _ _ n p (p + 1) hq, sub_zero,
      E_succ X' Y' (n - 1) p (p + 1) rfl, E_succ X Y n p (p + 1) rfl]
    simp only [c_comp_zsmul, c_zsmul_comp, c_comp_neg, c_neg_comp]
    rw [sg_succ, neg_smul]
    simp only [← C.tensor_comp]
    rw [eq_comm, add_neg_eq_zero]
    congr 2
    · simp only [← C.comp_assoc, f_d_assoc, eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id,
        ← f.comm]
    · simp only [← C.comp_assoc, snat_r, snat_r', eqHom_comp_eqHom, eqHom_rfl, C.id_comp, C.comp_id]
  · rw [mEnt_other _ _ n p q hq, mEnt_other _ _ n p q hq, sub_zero,
      E_other X' Y' (n - 1) p q hq hq1, E_other X Y n p q hq hq1,
      c_zero_comp, c_comp_zero, c_comp_zero, c_comp_zero, add_zero]

theorem htpy_tens {X X' Y Y' : BoundedComplex C} (f₁ f₂ : ChainMap X X') (g₁ g₂ : ChainMap Y Y')
    (hf : ChainHomotopic f₁ f₂) (hg : ChainHomotopic g₁ g₂) :
    ChainHomotopic (tensMap f₁ g₁) (tensMap f₂ g₂) :=
  htpy_trans (htpy_left f₁ f₂ g₁ hf) (htpy_right f₂ g₁ g₂ hg)

end Htpy

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section ConeR

variable {C : AddMonoidalCat}

theorem split_inv1 {S T1 T2 : C.Obj} (A : C.Hom S T1) (B : C.Hom S T2) (A' : C.Hom T1 S)
    (B' : C.Hom T2 S) (h : C.comp A' A + C.comp B' B = C.id S) :
    C.comp (C.comp A' C.fst + C.comp B' C.snd) (C.comp C.inl A + C.comp C.inr B) = C.id S := by
  simp only [C.add_comp, C.comp_add, ← C.comp_assoc, fst_inl', fst_inr', snd_inl', snd_inr',
    c_comp_zero, add_zero, zero_add]
  exact h

theorem split_inv2 {S T1 T2 : C.Obj} (A : C.Hom S T1) (B : C.Hom S T2) (A' : C.Hom T1 S)
    (B' : C.Hom T2 S) (hAA : C.comp A A' = C.id T1) (hAB : C.comp A B' = 0)
    (hBA : C.comp B A' = 0) (hBB : C.comp B B' = C.id T2) :
    C.comp (C.comp C.inl A + C.comp C.inr B) (C.comp A' C.fst + C.comp B' C.snd) =
      C.id (C.biprod T1 T2) := by
  simp only [C.add_comp, C.comp_add]
  rw [C.comp_assoc, ← C.comp_assoc C.inl A A', hAA, C.comp_id, C.comp_assoc (C.comp C.inl A),
    ← C.comp_assoc C.inl A B', hAB, c_comp_zero, c_zero_comp, C.comp_assoc (C.comp C.inr B),
    ← C.comp_assoc C.inr B A', hBA, c_comp_zero, c_zero_comp, C.comp_assoc (C.comp C.inr B),
    ← C.comp_assoc C.inr B B', hBB, C.comp_id, add_zero, zero_add]
  exact C.biprod_id

theorem cone_chain_gen {S S' T1 T1' T2 T2' : C.Obj} (A : C.Hom S T1) (B : C.Hom S T2)
    (A1 : C.Hom S' T1') (B1 : C.Hom S' T2') (dS : C.Hom S S') (dX : C.Hom T1 T1')
    (Φ : C.Hom T1 T2') (dY : C.Hom T2 T2')
    (hA : C.comp A1 dS = C.comp (-dX) A) (hB : C.comp B1 dS = C.comp Φ A + C.comp dY B) :
    C.comp (C.comp C.inl (C.comp (-dX) C.fst) + C.comp C.inr (C.comp Φ C.fst + C.comp dY C.snd))
      (C.comp C.inl A + C.comp C.inr B) = C.comp (C.comp C.inl A1 + C.comp C.inr B1) dS := by
  simp only [C.add_comp, C.comp_add, ← C.comp_assoc, fst_inl', fst_inr', snd_inl', snd_inr',
    c_comp_zero, add_zero, zero_add]
  rw [hA, hB]
  simp only [C.comp_add, ← C.comp_assoc]

def zeroCM (X Y : BoundedComplex C) : ChainMap X Y where
  f := fun _ => 0
  comm := fun n => by rw [c_comp_zero, c_zero_comp]

theorem tmd_zero_left {X X' Y Y' : BoundedComplex C} (ψ : ChainMap Y Y') (n : ℤ) :
    totalTensorMapDeg (zeroCM X X') ψ n = 0 := by
  rw [tmd_eq]
  refine (matrix_congr _ _ _ _ _ (fun _ _ => 0) ?_).trans (matrix_zero _ _ _ _)
  intro a _ b _
  unfold mEnt
  split_ifs
  · show C.tensorHom (C.comp _ 0) _ = 0
    rw [c_comp_zero, c_tensor_zero_left]
  · rfl

theorem tmd_zero_right {X X' Y Y' : BoundedComplex C} (φ : ChainMap X X') (n : ℤ) :
    totalTensorMapDeg φ (zeroCM Y Y') n = 0 := by
  rw [tmd_eq]
  refine (matrix_congr _ _ _ _ _ (fun _ _ => 0) ?_).trans (matrix_zero _ _ _ _)
  intro a _ b _
  unfold mEnt
  split_ifs
  · show C.tensorHom _ (C.comp _ 0) = 0
    rw [c_comp_zero, c_tensor_zero_right]
  · rfl

theorem ZO_inl_mem {X Y : BoundedComplex C} (φ : ChainMap X Y) (p : ℤ)
    (hp : p + 1 ∈ intRange X.lo X.hi) : p ∈ intRange (cone φ).lo (cone φ).hi := by
  rw [mem_intRange] at hp ⊢
  show min (X.lo - 1) Y.lo ≤ p ∧ p ≤ max (X.hi - 1) Y.hi
  omega

end ConeR

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section ConeR2

variable {C : AddMonoidalCat}

theorem ent_zero (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj) (p q : ℤ) :
    ent L F M G 0 p q = 0 := by
  unfold ent; rw [c_zero_comp, c_comp_zero]

theorem fst_coneDiff {X Y : BoundedComplex C} (φ : ChainMap X Y) (p : ℤ) :
    C.comp C.fst (coneDiff φ p) = C.comp (-(X.d (p + 1))) C.fst := by
  unfold coneDiff
  erw [C.comp_add, fst_inl', fst_inr', add_zero]

theorem snd_coneDiff {X Y : BoundedComplex C} (φ : ChainMap X Y) (p : ℤ) :
    C.comp C.snd (coneDiff φ p) = C.comp (φ.f (p + 1)) C.fst + C.comp (Y.d p) C.snd := by
  unfold coneDiff
  erw [C.comp_add, snd_inl', snd_inr', zero_add]
  rfl


def aE (X Y Z : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) :=
  if h : q = p + 1 then
    C.tensorHom (C.comp (eqHom C X.obj h.symm) (C.fst (X := X.obj (p + 1)) (Y := Y.obj p)))
      (eqHom C Z.obj (by omega))
  else 0

def bE (X Y Z : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (C.tensorObj (Y.obj q) (Z.obj (n - q))) :=
  if h : q = p then
    C.tensorHom (C.comp (eqHom C Y.obj h.symm) (C.snd (X := X.obj (p + 1)) (Y := Y.obj p)))
      (eqHom C Z.obj (by omega))
  else 0

def aI (X Y Z : BoundedComplex C) (n q p : ℤ) :
    C.Hom (C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) (C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) :=
  if h : q = p + 1 then
    C.tensorHom (C.comp (C.inl (X := X.obj (p + 1)) (Y := Y.obj p)) (eqHom C X.obj h))
      (eqHom C Z.obj (by omega))
  else 0

def bI (X Y Z : BoundedComplex C) (n q p : ℤ) :
    C.Hom (C.tensorObj (Y.obj q) (Z.obj (n - q))) (C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) :=
  if h : q = p then
    C.tensorHom (C.comp (C.inr (X := X.obj (p + 1)) (Y := Y.obj p)) (eqHom C Y.obj h))
      (eqHom C Z.obj (by omega))
  else 0

def aM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) : C.Hom ((tens (cone φ) Z).obj n) ((tens X Z).obj (n + 1)) :=
  biprodMatrix C (intRange (cone φ).lo (cone φ).hi) (intRange X.lo X.hi)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) (aE X Y Z n)

def bM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) : C.Hom ((tens (cone φ) Z).obj n) ((tens Y Z).obj n) :=
  biprodMatrix C (intRange (cone φ).lo (cone φ).hi) (intRange Y.lo Y.hi)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q))) (bE X Y Z n)

def aIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) : C.Hom ((tens X Z).obj (n + 1)) ((tens (cone φ) Z).obj n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange (cone φ).lo (cone φ).hi)
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (aI X Y Z n)

def bIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) : C.Hom ((tens Y Z).obj n) ((tens (cone φ) Z).obj n) :=
  biprodMatrix C (intRange Y.lo Y.hi) (intRange (cone φ).lo (cone φ).hi)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (bI X Y Z n)

theorem ent_aM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    ent (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
      (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) (aM φ Z n) p q =
      aE X Y Z n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens (cone φ) Z n) (ZO_tens X Z (n + 1)) _ p q

theorem ent_bM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    ent (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
      (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q))) (bM φ Z n) p q =
      bE X Y Z n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens (cone φ) Z n) (ZO_tens Y Z n) _ p q

theorem ent_aIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n q p : ℤ) :
    ent (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
      (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
      (aIM φ Z n) q p = aI X Y Z n q p :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X Z (n + 1)) (ZO_tens (cone φ) Z n) _ q p

theorem ent_bIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n q p : ℤ) :
    ent (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
      (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
      (bIM φ Z n) q p = bI X Y Z n q p :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens Y Z n) (ZO_tens (cone φ) Z n) _ q p

theorem eR_AA {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) : C.comp (aM φ Z n) (aIM φ Z n) = C.id ((tens X Z).obj (n + 1)) := by
  refine ent_ext (intRange X.lo X.hi) (nd _ _) (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
    (intRange X.lo X.hi) (nd _ _) (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange (cone φ).lo (cone φ).hi) (nd _ _)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) _ _ (aM φ Z n) (aIM φ Z n) q q' (q - 1)
    (fun r hr => by rw [ent_aIM]; unfold aI; rw [dif_neg (by omega)])).trans ?_
  erw [ent_aM, ent_aIM, ent_id _ (nd _ _) _ (ZO_tens X Z (n + 1))]
  unfold aE aI
  rw [dif_pos (show q = q - 1 + 1 by omega)]
  by_cases h : q = q'
  · subst h
    rw [dif_pos (show q = q - 1 + 1 by omega), dif_pos rfl]
    erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [fst_inl']
    rw [eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id, eqHom_rfl]
  · rw [dif_neg (by omega), dif_neg h, c_zero_comp]

theorem eR_AB {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (aM φ Z n) (bIM φ Z n) = 0 := by
  refine ent_ext (intRange Y.lo Y.hi) (nd _ _) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
    (intRange X.lo X.hi) (nd _ _) (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange (cone φ).lo (cone φ).hi) (nd _ _)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) _ _ (aM φ Z n)
    (bIM φ Z n) q q' q
    (fun r hr => by rw [ent_bIM]; unfold bI; rw [dif_neg (by omega)])).trans ?_
  erw [ent_aM, ent_bIM, ent_zero]
  unfold aE bI
  rw [dif_pos rfl]
  split_ifs with h
  · erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [fst_inr', c_comp_zero, c_tensor_zero_left]
  · exact c_zero_comp _

theorem eR_BA {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (bM φ Z n) (aIM φ Z n) = 0 := by
  refine ent_ext (intRange X.lo X.hi) (nd _ _) (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q)))
    (intRange Y.lo Y.hi) (nd _ _) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange (cone φ).lo (cone φ).hi) (nd _ _)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) _ _ (bM φ Z n)
    (aIM φ Z n) q q' (q - 1)
    (fun r hr => by rw [ent_aIM]; unfold aI; rw [dif_neg (by omega)])).trans ?_
  erw [ent_bM, ent_aIM, ent_zero]
  unfold bE aI
  rw [dif_pos (show q = q - 1 + 1 by omega)]
  split_ifs with h
  · erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [snd_inl', c_comp_zero, c_tensor_zero_left]
  · exact c_zero_comp _

theorem eR_BB {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (bM φ Z n) (bIM φ Z n) = C.id ((tens Y Z).obj n) := by
  refine ent_ext (intRange Y.lo Y.hi) (nd _ _) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q)))
    (intRange Y.lo Y.hi) (nd _ _) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange (cone φ).lo (cone φ).hi) (nd _ _)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) _ _ (bM φ Z n)
    (bIM φ Z n) q q' q
    (fun r hr => by rw [ent_bIM]; unfold bI; rw [dif_neg (by omega)])).trans ?_
  erw [ent_bM, ent_bIM, ent_id _ (nd _ _) _ (ZO_tens Y Z n)]
  unfold bE bI
  rw [dif_pos rfl]
  by_cases h : q = q'
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [snd_inr']
    rw [eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id, eqHom_rfl]
  · rw [dif_neg (Ne.symm h), dif_neg h, c_zero_comp]

theorem eR_S {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (aIM φ Z n) (aM φ Z n) + C.comp (bIM φ Z n) (bM φ Z n) =
      C.id ((tens (cone φ) Z).obj n) := by
  refine ent_ext (intRange (cone φ).lo (cone φ).hi) (nd _ _)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
    (intRange (cone φ).lo (cone φ).hi) (nd _ _)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) _ _
    (fun p p' => ?_)
  refine (ent_add (intRange (cone φ).lo (cone φ).hi)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
    (intRange (cone φ).lo (cone φ).hi)
    (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p)))
    (C.comp (aIM φ Z n) (aM φ Z n)) (C.comp (bIM φ Z n) (bM φ Z n)) p p').trans ?_
  erw [ent_comp_one (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (aIM φ Z n) (aM φ Z n) p p' (p + 1)
    (fun r hr => by rw [ent_aM]; unfold aE; rw [dif_neg hr]),
    ent_comp_one (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange Y.lo Y.hi) (nd _ _)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q))) (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (bIM φ Z n) (bM φ Z n) p p' p
    (fun r hr => by rw [ent_bM]; unfold bE; rw [dif_neg hr])]
  erw [ent_aM, ent_bM, ent_aIM, ent_bIM, ent_id _ (nd _ _) _ (ZO_tens (cone φ) Z n)]
  unfold aE bE aI bI
  rw [dif_pos rfl, dif_pos rfl]
  by_cases h : p = p'
  · subst h
    rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
    erw [← C.tensor_comp, ← C.tensor_comp]
    rw [eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, ← C.tensor_add_left]
    simp only [← C.comp_assoc]
    simp only [eqHom_rfl, C.id_comp]
    erw [C.biprod_id, C.tensor_id]
    rfl
  · rw [dif_neg (by omega), dif_neg (by omega), dif_neg h, c_zero_comp, c_zero_comp, add_zero]
    rfl

theorem ent_dcone {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    ent (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n + 1 - p))) ((tens (cone φ) Z).d n) p q = totalTensorDiffEntry (cone φ) Z n p q :=
  ent_tdiff (cone φ) Z n p q

theorem Ec_diag {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p : ℤ) :
    totalTensorDiffEntry (cone φ) Z n p p = sg p • C.tensorHom (C.id (C.biprod (X.obj (p + 1)) (Y.obj p)))
      (C.comp (eqHom C Z.obj (show n - p + 1 = n + 1 - p by omega)) (Z.d (n - p))) := by
  rw [E_diag (cone φ) Z n p p rfl, eqHom_rfl]
  rfl

theorem Ec_succ {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p : ℤ) :
    totalTensorDiffEntry (cone φ) Z n p (p + 1) = C.tensorHom (coneDiff φ p)
      (eqHom C Z.obj (show n - p = n + 1 - (p + 1) by omega)) := by
  rw [E_succ (cone φ) Z n p (p + 1) rfl, eqHom_rfl, C.id_comp]
  rfl

theorem eR_hA {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (aM φ Z (n + 1)) ((tens (cone φ) Z).d n) = C.comp (-((tens X Z).d (n + 1))) (aM φ Z n) := by
  refine ent_ext (intRange (cone φ).lo (cone φ).hi) (nd _ _) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 + 1 - q))) _ _ (fun p q => ?_)
  have R := ent_comp_one (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) (intRange X.lo X.hi)
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 + 1 - q)))
    (-((tens X Z).d (n + 1))) (aM φ Z n) p q (p + 1)
    (fun r hr => by rw [ent_aM]; unfold aE; rw [dif_neg hr])
  erw [R, ent_neg, ent_dtens, ent_aM]
  clear R
  by_cases h1 : q = p + 1
  · subst h1
    erw [ent_comp_one' (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange (cone φ).lo (cone φ).hi) (nd _ _) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 + 1 - q)))
      (aM φ Z (n + 1)) ((tens (cone φ) Z).d n) p (p + 1) p
      (fun r hr => by rw [ent_aM]; unfold aE; rw [dif_neg (by omega)])]
    erw [ent_aM, ent_dcone, Ec_diag, E_diag X Z (n + 1) (p + 1) (p + 1) rfl]
    unfold aE
    rw [dif_pos rfl, dif_pos rfl, c_comp_zsmul, c_neg_comp, c_zsmul_comp, sg_succ, neg_smul, neg_neg]
    simp only [← C.tensor_comp]
    congr 2
    · simp only [eqHom_rfl, C.id_comp, C.comp_id]
    · simp only [← C.comp_assoc, dword_r, dword_r', eqHom_comp_eqHom]
  by_cases h2 : q = p + 1 + 1
  · subst h2
    erw [ent_comp_one' (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange (cone φ).lo (cone φ).hi) (nd _ _) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 + 1 - q)))
      (aM φ Z (n + 1)) ((tens (cone φ) Z).d n) p (p + 1 + 1) (p + 1)
      (fun r hr => by rw [ent_aM]; unfold aE; rw [dif_neg (by omega)])]
    erw [ent_aM, ent_dcone, Ec_succ, E_succ X Z (n + 1) (p + 1) (p + 1 + 1) rfl]
    unfold aE
    rw [dif_pos rfl, dif_pos rfl, c_neg_comp]
    erw [← C.tensor_comp, ← C.tensor_comp]
    rw [← c_tensor_neg_left]
    congr 2
    · simp only [eqHom_rfl, C.id_comp, C.comp_id, ← C.comp_assoc]
      erw [fst_coneDiff, c_neg_comp]
  · rw [E_other X Z (n + 1) (p + 1) q h1 h2, neg_zero, c_zero_comp]
    refine ent_comp_zero (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange (cone φ).lo (cone φ).hi) (nd _ _) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n + 1 - p))) (intRange X.lo X.hi)
      (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 + 1 - q)))
      (aM φ Z (n + 1)) ((tens (cone φ) Z).d n) p q (fun r => ?_)
    erw [ent_aM, ent_dcone]
    unfold aE
    split_ifs with h
    · rw [E_other (cone φ) Z n p r (by omega) (by omega)]
      erw [c_comp_zero]
    · exact c_zero_comp _

theorem eR_hB {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (bM φ Z (n + 1)) ((tens (cone φ) Z).d n) =
      C.comp ((tensMap φ (idChainMap Z)).f (n + 1)) (aM φ Z n) + C.comp ((tens Y Z).d n) (bM φ Z n) := by
  refine ent_ext (intRange (cone φ).lo (cone φ).hi) (nd _ _) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange Y.lo Y.hi) (nd _ _)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - q))) _ _ (fun p q => ?_)
  have R1 := ent_comp_one (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange X.lo X.hi) (nd _ _)
    (fun q => C.tensorObj (X.obj q) (Z.obj (n + 1 - q))) (intRange Y.lo Y.hi)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - q)))
    ((tensMap φ (idChainMap Z)).f (n + 1)) (aM φ Z n) p q (p + 1)
    (fun r hr => by rw [ent_aM]; unfold aE; rw [dif_neg hr])
  have R2 := ent_comp_one (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange Y.lo Y.hi) (nd _ _)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n - q))) (intRange Y.lo Y.hi)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - q)))
    ((tens Y Z).d n) (bM φ Z n) p q p
    (fun r hr => by rw [ent_bM]; unfold bE; rw [dif_neg hr])
  have L1 := ent_comp_one' (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange (cone φ).lo (cone φ).hi) (nd _ _) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n + 1 - p))) (intRange Y.lo Y.hi)
      (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - q)))
      (bM φ Z (n + 1)) ((tens (cone φ) Z).d n) p q q
      (fun r hr => by rw [ent_bM]; unfold bE; rw [dif_neg (Ne.symm hr)])
  erw [ent_add (intRange (cone φ).lo (cone φ).hi) (fun p => C.tensorObj (C.biprod (X.obj (p + 1)) (Y.obj p)) (Z.obj (n - p))) (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n + 1 - q))), R1, R2,
    L1, ent_aM, ent_bM, ent_bM, ent_dcone, ent_tmap, ent_dtens]
  clear R1 R2 L1
  unfold aE bE
  rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
  by_cases h0 : q = p
  · subst h0
    rw [mEnt_other _ _ (n + 1) (q + 1) q (by omega), c_zero_comp, zero_add, Ec_diag,
      E_diag Y Z n q q rfl, c_comp_zsmul, c_zsmul_comp]
    congr 1
    simp only [← C.tensor_comp]
    congr 1
    · simp only [eqHom_rfl, C.id_comp, C.comp_id]
    · simp only [← C.comp_assoc, dword_r, dword_r', eqHom_comp_eqHom]
  by_cases h1 : q = p + 1
  · subst h1
    rw [mEnt_self, Ec_succ, E_succ Y Z n p (p + 1) rfl]
    erw [← C.tensor_comp]
    simp only [← C.tensor_comp]
    simp only [eqHom_rfl, C.id_comp, C.comp_id]
    erw [snd_coneDiff, C.tensor_add_left]
    congr 1
    · show _ = C.tensorHom (C.comp (φ.f (p + 1)) C.fst) (C.comp (C.id _) _)
      rw [C.id_comp]
      congr 1
  · rw [mEnt_other _ _ (n + 1) (p + 1) q h1, E_other Y Z n p q h0 h1,
      E_other (cone φ) Z n p q h0 h1, c_zero_comp, c_zero_comp, add_zero]
    erw [c_comp_zero]

end ConeR2

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section ConeL

variable {C : AddMonoidalCat}

def eR {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) :
    ChainIso (tens (cone φ) Z) (cone (tensMap φ (idChainMap Z))) :=
  mkIso ⟨fun n => C.comp C.inl (aM φ Z n) + C.comp C.inr (bM φ Z n), fun n =>
      cone_chain_gen (aM φ Z n) (bM φ Z n) (aM φ Z (n + 1)) (bM φ Z (n + 1))
        ((tens (cone φ) Z).d n) ((tens X Z).d (n + 1)) ((tensMap φ (idChainMap Z)).f (n + 1))
        ((tens Y Z).d n) (eR_hA φ Z n) (eR_hB φ Z n)⟩
    (fun n => C.comp (aIM φ Z n) C.fst + C.comp (bIM φ Z n) C.snd)
    (fun n => split_inv1 _ _ _ _ (eR_S φ Z n))
    (fun n => split_inv2 _ _ _ _ (eR_AA φ Z n) (eR_AB φ Z n) (eR_BA φ Z n) (eR_BB φ Z n))

theorem fst_eqHomCone {X Y : BoundedComplex C} (φ : ChainMap X Y) {a b : ℤ} (h : a = b)
    {W : C.Obj} (f : C.Hom W (C.biprod (X.obj (a + 1)) (Y.obj a))) :
    C.comp (C.fst (X := X.obj (b + 1)) (Y := Y.obj b)) (C.comp (eqHom C (cone φ).obj h) f) =
      C.comp (eqHom C X.obj (congrArg (· + 1) h)) (C.comp C.fst f) := by
  subst h; rw [eqHom_rfl, eqHom_rfl]; erw [C.id_comp, C.id_comp]

theorem snd_eqHomCone {X Y : BoundedComplex C} (φ : ChainMap X Y) {a b : ℤ} (h : a = b)
    {W : C.Obj} (f : C.Hom W (C.biprod (X.obj (a + 1)) (Y.obj a))) :
    C.comp (C.snd (X := X.obj (b + 1)) (Y := Y.obj b)) (C.comp (eqHom C (cone φ).obj h) f) =
      C.comp (eqHom C Y.obj h) (C.comp C.snd f) := by
  subst h; rw [eqHom_rfl, eqHom_rfl]; erw [C.id_comp, C.id_comp]

theorem fst_coneDiff' {X Y : BoundedComplex C} (φ : ChainMap X Y) (p : ℤ) :
    C.comp (C.fst (X := X.obj (p + 1 + 1)) (Y := Y.obj (p + 1))) (coneDiff φ p) =
      C.comp (-(X.d (p + 1))) C.fst := fst_coneDiff φ p

def cE (X Y Z : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
      (C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) :=
  if h : q = p then
    sg p • C.tensorHom (eqHom C Z.obj h.symm) (C.comp (eqHom C X.obj (by omega))
      (C.fst (X := X.obj (n - p + 1)) (Y := Y.obj (n - p))))
  else 0

def dE (X Y Z : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
      (C.tensorObj (Z.obj q) (Y.obj (n - q))) :=
  if h : q = p then
    C.tensorHom (eqHom C Z.obj h.symm) (C.comp (eqHom C Y.obj (by omega))
      (C.snd (X := X.obj (n - p + 1)) (Y := Y.obj (n - p))))
  else 0

def cI (X Y Z : BoundedComplex C) (n q p : ℤ) :
    C.Hom (C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
      (C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) :=
  if h : q = p then
    sg p • C.tensorHom (eqHom C Z.obj h) (C.comp (C.inl (X := X.obj (n - p + 1)) (Y := Y.obj (n - p)))
      (eqHom C X.obj (by omega)))
  else 0

def dI (X Y Z : BoundedComplex C) (n q p : ℤ) :
    C.Hom (C.tensorObj (Z.obj q) (Y.obj (n - q)))
      (C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) :=
  if h : q = p then
    C.tensorHom (eqHom C Z.obj h) (C.comp (C.inr (X := X.obj (n - p + 1)) (Y := Y.obj (n - p)))
      (eqHom C Y.obj (by omega)))
  else 0

def cM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens Z (cone φ)).obj n) ((tens Z X).obj (n + 1)) :=
  biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) (cE X Y Z n)

def dM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens Z (cone φ)).obj n) ((tens Z Y).obj n) :=
  biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) (dE X Y Z n)

def cIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens Z X).obj (n + 1)) ((tens Z (cone φ)).obj n) :=
  biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (cI X Y Z n)

def dIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens Z Y).obj n) ((tens Z (cone φ)).obj n) :=
  biprodMatrix C (intRange Z.lo Z.hi) (intRange Z.lo Z.hi)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (dI X Y Z n)

theorem ent_cM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    ent (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
      (cM φ Z n) p q = cE X Y Z n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens Z (cone φ) n) (ZO_tens Z X (n + 1)) _ p q

theorem ent_dM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    ent (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
      (dM φ Z n) p q = dE X Y Z n p q :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens Z (cone φ) n) (ZO_tens Z Y n) _ p q

theorem ent_cIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n q p : ℤ) :
    ent (intRange Z.lo Z.hi) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
      (cIM φ Z n) q p = cI X Y Z n q p :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens Z X (n + 1)) (ZO_tens Z (cone φ) n) _ q p

theorem ent_dIM {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n q p : ℤ) :
    ent (intRange Z.lo Z.hi) (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
      (dIM φ Z n) q p = dI X Y Z n q p :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens Z Y n) (ZO_tens Z (cone φ) n) _ q p

theorem eL_AA {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (cM φ Z n) (cIM φ Z n) = C.id ((tens Z X).obj (n + 1)) := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
    (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) _ _ (cM φ Z n) (cIM φ Z n) q q' q
    (fun r hr => by rw [ent_cIM]; unfold cI; rw [dif_neg (Ne.symm hr)])).trans ?_
  erw [ent_cM, ent_cIM, ent_id _ (nd _ _) _ (ZO_tens Z X (n + 1))]
  unfold cE cI
  rw [dif_pos rfl]
  by_cases h : q = q'
  · subst h
    rw [dif_pos rfl, dif_pos rfl, c_zsmul_comp, c_comp_zsmul, smul_smul, sg_sq, one_smul]
    erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [fst_inl']
    rw [eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id, eqHom_rfl]
  · rw [dif_neg (Ne.symm h), dif_neg h, c_zero_comp]

theorem eL_AB {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (cM φ Z n) (dIM φ Z n) = 0 := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
    (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) _ _ (cM φ Z n) (dIM φ Z n) q q' q
    (fun r hr => by rw [ent_dIM]; unfold dI; rw [dif_neg (Ne.symm hr)])).trans ?_
  erw [ent_cM, ent_dIM, ent_zero]
  unfold cE dI
  rw [dif_pos rfl]
  split_ifs with h
  · rw [c_zsmul_comp]
    erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [fst_inr', c_comp_zero, c_tensor_zero_right, smul_zero]
  · exact c_zero_comp _

theorem eL_BA {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (dM φ Z n) (cIM φ Z n) = 0 := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q)))
    (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) _ _ (dM φ Z n) (cIM φ Z n) q q' q
    (fun r hr => by rw [ent_cIM]; unfold cI; rw [dif_neg (Ne.symm hr)])).trans ?_
  erw [ent_dM, ent_cIM, ent_zero]
  unfold dE cI
  rw [dif_pos rfl]
  split_ifs with h
  · rw [c_comp_zsmul]
    erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [snd_inl', c_comp_zero, c_tensor_zero_right, smul_zero]
  · exact c_zero_comp _

theorem eL_BB {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (dM φ Z n) (dIM φ Z n) = C.id ((tens Z Y).obj n) := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q)))
    (intRange Z.lo Z.hi) (nd _ _) (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) _ _
    (fun q q' => ?_)
  refine (ent_comp_one _ _ (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) _ _ (dM φ Z n) (dIM φ Z n) q q' q
    (fun r hr => by rw [ent_dIM]; unfold dI; rw [dif_neg (Ne.symm hr)])).trans ?_
  erw [ent_dM, ent_dIM, ent_id _ (nd _ _) _ (ZO_tens Z Y n)]
  unfold dE dI
  rw [dif_pos rfl]
  by_cases h : q = q'
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    erw [← C.tensor_comp]
    simp only [← C.comp_assoc]
    erw [snd_inr']
    rw [eqHom_trans, eqHom_trans, eqHom_rfl, eqHom_rfl, C.tensor_id, eqHom_rfl]
  · rw [dif_neg (Ne.symm h), dif_neg h, c_zero_comp]

theorem eL_S {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (cIM φ Z n) (cM φ Z n) + C.comp (dIM φ Z n) (dM φ Z n) =
      C.id ((tens Z (cone φ)).obj n) := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) _ _
    (fun p p' => ?_)
  refine (ent_add (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
    (C.comp (cIM φ Z n) (cM φ Z n)) (C.comp (dIM φ Z n) (dM φ Z n)) p p').trans ?_
  erw [ent_comp_one (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
    (cIM φ Z n) (cM φ Z n) p p' p
    (fun r hr => by rw [ent_cM]; unfold cE; rw [dif_neg hr]),
    ent_comp_one (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
    (dIM φ Z n) (dM φ Z n) p p' p
    (fun r hr => by rw [ent_dM]; unfold dE; rw [dif_neg hr])]
  erw [ent_cM, ent_dM, ent_cIM, ent_dIM, ent_id _ (nd _ _) _ (ZO_tens Z (cone φ) n)]
  unfold cE dE cI dI
  rw [dif_pos rfl, dif_pos rfl]
  by_cases h : p = p'
  · subst h
    rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, c_zsmul_comp, c_comp_zsmul, smul_smul, sg_sq, one_smul]
    erw [← C.tensor_comp, ← C.tensor_comp]
    simp only [← C.comp_assoc]
    simp only [eqHom_comp_eqHom, eqHom_trans, eqHom_rfl, C.id_comp]
    rw [← C.tensor_add_right]
    erw [C.biprod_id, C.tensor_id]
    rfl
  · simp only [dif_neg h]
    erw [c_zero_comp, c_zero_comp, add_zero]
    rfl

theorem fst_eqHomCone0 {X Y : BoundedComplex C} (φ : ChainMap X Y) {a b : ℤ} (h : a = b) :
    C.comp (C.fst (X := X.obj (b + 1)) (Y := Y.obj b)) (eqHom C (cone φ).obj h) =
      C.comp (eqHom C X.obj (congrArg (· + 1) h)) C.fst := by
  subst h; rw [eqHom_rfl, eqHom_rfl]; erw [C.id_comp, C.comp_id]

theorem snd_eqHomCone0 {X Y : BoundedComplex C} (φ : ChainMap X Y) {a b : ℤ} (h : a = b) :
    C.comp (C.snd (X := X.obj (b + 1)) (Y := Y.obj b)) (eqHom C (cone φ).obj h) =
      C.comp (eqHom C Y.obj h) C.snd := by
  subst h; rw [eqHom_rfl, eqHom_rfl]; erw [C.id_comp, C.comp_id]

theorem fstE {X Y : BoundedComplex C} {a b : ℤ} (h : a = b) {W : C.Obj}
    (f : C.Hom W (C.biprod (X.obj (a + 1)) (Y.obj a))) :
    C.comp (C.fst (X := X.obj (b + 1)) (Y := Y.obj b))
      (C.comp (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h) f) =
      C.comp (eqHom C X.obj (congrArg (· + 1) h)) (C.comp C.fst f) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]

theorem sndE {X Y : BoundedComplex C} {a b : ℤ} (h : a = b) {W : C.Obj}
    (f : C.Hom W (C.biprod (X.obj (a + 1)) (Y.obj a))) :
    C.comp (C.snd (X := X.obj (b + 1)) (Y := Y.obj b))
      (C.comp (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h) f) =
      C.comp (eqHom C Y.obj h) (C.comp C.snd f) := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]

theorem fstE0 {X Y : BoundedComplex C} {a b : ℤ} (h : a = b) :
    C.comp (C.fst (X := X.obj (b + 1)) (Y := Y.obj b))
      (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h) =
      C.comp (eqHom C X.obj (congrArg (· + 1) h)) C.fst := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

theorem sndE0 {X Y : BoundedComplex C} {a b : ℤ} (h : a = b) :
    C.comp (C.snd (X := X.obj (b + 1)) (Y := Y.obj b))
      (eqHom C (fun k => C.biprod (X.obj (k + 1)) (Y.obj k)) h) =
      C.comp (eqHom C Y.obj h) C.snd := by
  subst h; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

theorem ent_dconeL {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    ent (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n + 1 - p + 1)) (Y.obj (n + 1 - p)))) ((tens Z (cone φ)).d n) p q =
      totalTensorDiffEntry Z (cone φ) n p q :=
  ent_tdiff Z (cone φ) n p q

theorem EL_diag {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p : ℤ) :
    totalTensorDiffEntry Z (cone φ) n p p = sg p • C.tensorHom (C.id (Z.obj p))
      (C.comp (eqHom C (cone φ).obj (show n - p + 1 = n + 1 - p by omega)) (coneDiff φ (n - p))) := by
  rw [E_diag Z (cone φ) n p p rfl, eqHom_rfl]
  rfl

theorem EL_succ {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p : ℤ) :
    totalTensorDiffEntry Z (cone φ) n p (p + 1) = C.tensorHom (Z.d p)
      (eqHom C (cone φ).obj (show n - p = n + 1 - (p + 1) by omega)) := by
  rw [E_succ Z (cone φ) n p (p + 1) rfl, eqHom_rfl, C.id_comp]

def dLE {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    C.Hom (C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p))))
      (C.tensorObj (Z.obj q) (C.biprod (X.obj (n + 1 - q + 1)) (Y.obj (n + 1 - q)))) :=
  if h : q = p then
    sg p • C.tensorHom (eqHom C Z.obj h.symm)
      (C.comp C.inl (C.comp (eqHom C X.obj (by omega)) (C.comp (-(X.d (n - p + 1))) C.fst)) +
        C.comp C.inr (C.comp (eqHom C Y.obj (by omega))
          (C.comp (φ.f (n - p + 1)) C.fst + C.comp (Y.d (n - p)) C.snd)))
  else if h2 : q = p + 1 then
    C.tensorHom (C.comp (eqHom C Z.obj h2.symm) (Z.d p))
      (C.comp C.inl (C.comp (eqHom C X.obj (by omega)) C.fst) +
        C.comp C.inr (C.comp (eqHom C Y.obj (by omega)) C.snd))
  else 0

theorem coneEq {X Y : BoundedComplex C} (φ : ChainMap X Y) {a b : ℤ} (e : a + 1 = b) :
    C.comp (eqHom C (cone φ).obj e) (coneDiff φ a) =
      C.comp C.inl (C.comp (eqHom C X.obj (congrArg (· + 1) e)) (C.comp (-(X.d (a + 1))) C.fst)) +
        C.comp C.inr (C.comp (eqHom C Y.obj e) (C.comp (φ.f (a + 1)) C.fst + C.comp (Y.d a) C.snd)) := by
  subst e
  rw [eqHom_rfl, eqHom_rfl, eqHom_rfl]
  erw [C.id_comp, C.id_comp, C.id_comp]
  rfl

theorem coneEq0 {X Y : BoundedComplex C} (φ : ChainMap X Y) {a b : ℤ} (e : a = b) :
    eqHom C (cone φ).obj e =
      C.comp C.inl (C.comp (eqHom C X.obj (congrArg (· + 1) e)) C.fst) +
        C.comp C.inr (C.comp (eqHom C Y.obj e) C.snd) := by
  subst e
  rw [eqHom_rfl, eqHom_rfl, eqHom_rfl, C.id_comp, C.id_comp]
  exact C.biprod_id.symm

theorem tde_eq {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n p q : ℤ) :
    totalTensorDiffEntry Z (cone φ) n p q = dLE φ Z n p q := by
  unfold dLE
  by_cases h : q = p
  · subst h
    rw [E_diag Z (cone φ) n q q rfl, dif_pos rfl]
    congr 2
    exact coneEq φ _
  by_cases h2 : q = p + 1
  · subst h2
    rw [E_succ Z (cone φ) n p (p + 1) rfl, dif_neg h, dif_pos rfl]
    congr 1
    exact coneEq0 φ _
  · rw [E_other Z (cone φ) n p q h h2, dif_neg h, dif_neg h2]
    rfl

theorem idCM_f (Z : BoundedComplex C) (k : ℤ) : (idChainMap Z).f k = C.id (Z.obj k) := rfl

theorem fst_split {A B W : C.Obj} (f : C.Hom W A) (g : C.Hom W B) :
    C.comp (C.fst (X := A) (Y := B)) (C.comp C.inl f + C.comp C.inr g) = f := by
  rw [C.comp_add, fst_inl', fst_inr', add_zero]

theorem snd_split {A B W : C.Obj} (f : C.Hom W A) (g : C.Hom W B) :
    C.comp (C.snd (X := A) (Y := B)) (C.comp C.inl f + C.comp C.inr g) = g := by
  rw [C.comp_add, snd_inl', snd_inr', zero_add]

theorem eL_hA {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (cM φ Z (n + 1)) ((tens Z (cone φ)).d n) = C.comp (-((tens Z X).d (n + 1))) (cM φ Z n) := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 + 1 - q))) _ _ (fun p q => ?_)
  have R := ent_comp_one (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) (intRange Z.lo Z.hi)
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 + 1 - q)))
    (-((tens Z X).d (n + 1))) (cM φ Z n) p q p
    (fun r hr => by rw [ent_cM]; unfold cE; rw [dif_neg hr])
  have L := ent_comp_one' (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n + 1 - p + 1)) (Y.obj (n + 1 - p))))
    (intRange Z.lo Z.hi) (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 + 1 - q)))
    (cM φ Z (n + 1)) ((tens Z (cone φ)).d n) p q q
    (fun r hr => by rw [ent_cM]; unfold cE; rw [dif_neg (Ne.symm hr)])
  erw [R, L, ent_neg, ent_dtens, ent_cM, ent_cM, ent_dconeL, tde_eq]
  clear R L
  unfold cE dLE
  rw [dif_pos rfl, dif_pos rfl]
  by_cases h0 : q = p
  · subst h0
    rw [dif_pos rfl, E_diag Z X (n + 1) q q rfl]
    simp only [c_zsmul_comp, c_comp_zsmul, c_neg_comp, smul_neg, smul_smul, sg_sq, one_smul]
    simp only [← C.tensor_comp]
    rw [← c_tensor_neg_right]
    congr 1
    all_goals (simp only [← C.comp_assoc, fst_split])
    all_goals (simp only [← C.comp_assoc, c_comp_neg, c_neg_comp, eqHom_comp_eqHom,
        dword_r', eqHom_rfl, C.id_comp])
  by_cases h1 : q = p + 1
  · subst h1
    rw [dif_neg h0, dif_pos rfl, E_succ Z X (n + 1) p (p + 1) rfl, c_zsmul_comp, c_neg_comp,
      c_comp_zsmul, sg_succ, neg_smul]
    simp only [← C.tensor_comp]
    congr 3
    · simp only [eqHom_rfl, C.id_comp, C.comp_id]
    · simp only [← C.comp_assoc, fst_split, eqHom_comp_eqHom]
  · rw [dif_neg h0, dif_neg h1, E_other Z X (n + 1) p q h0 h1, neg_zero, c_zero_comp, c_comp_zero]

theorem eL_hB {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) (n : ℤ) :
    C.comp (dM φ Z (n + 1)) ((tens Z (cone φ)).d n) =
      C.comp ((tensMap (idChainMap Z) φ).f (n + 1)) (cM φ Z n) + C.comp ((tens Z Y).d n) (dM φ Z n) := by
  refine ent_ext (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n + 1 - q))) _ _ (fun p q => ?_)
  have R1 := ent_comp_one (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (X.obj (n + 1 - q))) (intRange Z.lo Z.hi)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n + 1 - q)))
    ((tensMap (idChainMap Z) φ).f (n + 1)) (cM φ Z n) p q p
    (fun r hr => by rw [ent_cM]; unfold cE; rw [dif_neg hr])
  have R2 := ent_comp_one (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n - q))) (intRange Z.lo Z.hi)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n + 1 - q)))
    ((tens Z Y).d n) (dM φ Z n) p q p
    (fun r hr => by rw [ent_dM]; unfold dE; rw [dif_neg hr])
  have L := ent_comp_one' (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi) (nd _ _) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n + 1 - p + 1)) (Y.obj (n + 1 - p))))
    (intRange Z.lo Z.hi) (fun q => C.tensorObj (Z.obj q) (Y.obj (n + 1 - q)))
    (dM φ Z (n + 1)) ((tens Z (cone φ)).d n) p q q
    (fun r hr => by rw [ent_dM]; unfold dE; rw [dif_neg (Ne.symm hr)])
  erw [ent_add (intRange Z.lo Z.hi) (fun p => C.tensorObj (Z.obj p) (C.biprod (X.obj (n - p + 1)) (Y.obj (n - p)))) (intRange Z.lo Z.hi)
    (fun q => C.tensorObj (Z.obj q) (Y.obj (n + 1 - q))), R1, R2, L, ent_cM, ent_dM, ent_dM,
    ent_dconeL, ent_tmap, ent_dtens, tde_eq]
  clear R1 R2 L
  unfold cE dE dLE
  rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
  by_cases h0 : q = p
  · subst h0
    rw [dif_pos rfl, mEnt_self, E_diag Z Y n q q rfl, c_comp_zsmul, c_comp_zsmul, c_zsmul_comp,
      ← smul_add]
    congr 1
    simp only [← C.tensor_comp, idCM_f, eqHom_rfl, C.id_comp, C.comp_id]
    rw [← C.tensor_add_right]
    congr 1
    all_goals (try simp only [← C.comp_assoc, snd_split])
    all_goals (simp only [← C.comp_assoc, snd_split, C.comp_add, eqHom_comp_eqHom, gnat_r', dword_r',
        eqHom_rfl, C.id_comp])
  by_cases h1 : q = p + 1
  · subst h1
    rw [dif_neg h0, dif_pos rfl, mEnt_other _ _ (n + 1) p (p + 1) h0, c_zero_comp, zero_add,
      E_succ Z Y n p (p + 1) rfl]
    simp only [← C.tensor_comp]
    congr 1
    · simp only [eqHom_rfl, C.id_comp, C.comp_id]
    · simp only [← C.comp_assoc, snd_split, eqHom_comp_eqHom]
  · rw [dif_neg h0, dif_neg h1, mEnt_other _ _ (n + 1) p q h0, E_other Z Y n p q h0 h1,
      c_zero_comp, c_zero_comp, add_zero, c_comp_zero]

def eL {X Y : BoundedComplex C} (φ : ChainMap X Y) (Z : BoundedComplex C) :
    ChainIso (tens Z (cone φ)) (cone (tensMap (idChainMap Z) φ)) :=
  mkIso ⟨fun n => C.comp C.inl (cM φ Z n) + C.comp C.inr (dM φ Z n), fun n =>
      cone_chain_gen (cM φ Z n) (dM φ Z n) (cM φ Z (n + 1)) (dM φ Z (n + 1))
        ((tens Z (cone φ)).d n) ((tens Z X).d (n + 1)) ((tensMap (idChainMap Z) φ).f (n + 1))
        ((tens Z Y).d n) (eL_hA φ Z n) (eL_hB φ Z n)⟩
    (fun n => C.comp (cIM φ Z n) C.fst + C.comp (dIM φ Z n) C.snd)
    (fun n => split_inv1 _ _ _ _ (eL_S φ Z n))
    (fun n => split_inv2 _ _ _ _ (eL_AA φ Z n) (eL_AB φ Z n) (eL_BA φ Z n) (eL_BB φ Z n))

end ConeL

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section AssocInfra

variable {C : AddMonoidalCat}

theorem pi_zo (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (hF : ZO L F) (a b : ℤ) :
    C.comp (prj L F b) (inj L F a) = if h : a = b then eqHom C F h else 0 := by
  have := ent_id L hL F hF a b
  unfold ent at this
  rwa [C.id_comp] at this

theorem tensor_listsum_left {A A' B B' : C.Obj} {ι : Type} (L : List ι) (f : ι → C.Hom A A')
    (g : C.Hom B B') : C.tensorHom (L.map f).sum g = (L.map fun i => C.tensorHom (f i) g).sum := by
  have := map_list_sum (tensL C (X := A) (X' := A') g) (L.map f)
  simpa [tensL, List.map_map, Function.comp_def] using this

theorem tensor_listsum_right {A A' B B' : C.Obj} {ι : Type} (L : List ι) (f : C.Hom A A')
    (g : ι → C.Hom B B') : C.tensorHom f (L.map g).sum = (L.map fun i => C.tensorHom f (g i)).sum := by
  have := map_list_sum (tensR C (Y := B) (Y' := B') f) (L.map g)
  simpa [tensR, List.map_map, Function.comp_def] using this

theorem ext_tl (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (B : C.Obj) {W : C.Obj}
    (f g : C.Hom (C.tensorObj (finBiprod C L F) B) W)
    (h : ∀ a ∈ L, C.comp f (C.tensorHom (inj L F a) (C.id B)) =
      C.comp g (C.tensorHom (inj L F a) (C.id B))) : f = g := by
  have hid : C.id (C.tensorObj (finBiprod C L F) B) =
      (L.map fun a => C.comp (C.tensorHom (inj L F a) (C.id B)) (C.tensorHom (prj L F a) (C.id B))).sum := by
    rw [← C.tensor_id, id_sum L hL F, tensor_listsum_left]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [← C.tensor_comp, C.id_comp]
  rw [← C.comp_id f, ← C.comp_id g, hid, c_comp_listsum, c_comp_listsum]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [C.comp_assoc, C.comp_assoc, h a ha]

theorem ext_tr (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (A : C.Obj) {W : C.Obj}
    (f g : C.Hom W (C.tensorObj A (finBiprod C L F)))
    (h : ∀ b ∈ L, C.comp (C.tensorHom (C.id A) (prj L F b)) f =
      C.comp (C.tensorHom (C.id A) (prj L F b)) g) : f = g := by
  have hid : C.id (C.tensorObj A (finBiprod C L F)) =
      (L.map fun a => C.comp (C.tensorHom (C.id A) (inj L F a)) (C.tensorHom (C.id A) (prj L F a))).sum := by
    rw [← C.tensor_id, id_sum L hL F, tensor_listsum_right]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [← C.tensor_comp, C.id_comp]
  rw [← C.id_comp f, ← C.id_comp g, hid, c_listsum_comp, c_listsum_comp]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [← C.comp_assoc, ← C.comp_assoc, h a ha]

theorem tensor_split_l {A A' B B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') :
    C.tensorHom f g = C.comp (C.tensorHom (C.id A') g) (C.tensorHom f (C.id B)) := by
  rw [← C.tensor_comp, C.id_comp, C.comp_id]

theorem tensor_split_r {A A' B B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') :
    C.tensorHom f g = C.comp (C.tensorHom f (C.id B')) (C.tensorHom (C.id A) g) := by
  rw [← C.tensor_comp, C.id_comp, C.comp_id]

theorem ent_comp_two' (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (N : List ℤ) (H : ℤ → C.Obj)
    (g : C.Hom (finBiprod C M G) (finBiprod C N H)) (f : C.Hom (finBiprod C L F) (finBiprod C M G))
    (p r q₁ q₂ : ℤ) (hne : q₁ ≠ q₂) (hg : ∀ q, q ≠ q₁ → q ≠ q₂ → ent M G N H g q r = 0) :
    ent L F N H (C.comp g f) p r = C.comp (ent M G N H g q₁ r) (ent L F M G f p q₁) +
      C.comp (ent M G N H g q₂ r) (ent L F M G f p q₂) := by
  rw [ent_comp L F M hM G N H]
  exact sum_two M hM _ q₁ q₂ hne (fun q h1 h2 => by rw [hg q h1 h2, c_zero_comp])
    (fun h => by rw [ent_zero_src M G N H g q₁ r h, c_zero_comp])
    (fun h => by rw [ent_zero_src M G N H g q₂ r h, c_zero_comp])

theorem sg_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  unfold sg
  split_ifs <;> omega

end AssocInfra

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section AssocA

variable {C : AddMonoidalCat}

theorem tens_lo (X Y : BoundedComplex C) : (tens X Y).lo = X.lo + Y.lo := rfl
theorem tens_hi (X Y : BoundedComplex C) : (tens X Y).hi = X.hi + Y.hi := rfl
theorem tens_d (X Y : BoundedComplex C) (n : ℤ) : (tens X Y).d n = totalTensorDiff X Y n := rfl

theorem assoc_inv_nat {A A' B B' D D' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') (h : C.Hom D D') :
    C.comp (C.assocInv A' B' D') (C.tensorHom f (C.tensorHom g h)) =
      C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv A B D) := by
  calc C.comp (C.assocInv A' B' D') (C.tensorHom f (C.tensorHom g h))
      = C.comp (C.assocInv A' B' D') (C.comp (C.comp (C.tensorHom f (C.tensorHom g h))
          (C.assocHom A B D)) (C.assocInv A B D)) := by
        rw [← C.comp_assoc _ (C.assocHom A B D), C.assoc_hom_inv, C.comp_id]
    _ = C.comp (C.assocInv A' B' D') (C.comp (C.comp (C.assocHom A' B' D')
          (C.tensorHom (C.tensorHom f g) h)) (C.assocInv A B D)) := by
        rw [C.assoc_nat]
    _ = _ := by simp only [C.comp_assoc, C.assoc_inv_hom, C.id_comp]

theorem ent_ext' (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup)
    (G : ℤ → C.Obj) (f g : C.Hom (finBiprod C L F) (finBiprod C M G))
    (h : ∀ p ∈ L, ∀ q ∈ M, ent L F M G f p q = ent L F M G g p q) : f = g := by
  apply ext_from L hL F
  intro p hp
  apply ext_to M hM G
  intro q hq
  exact h p hp q hq

theorem eqHom_prj (L : List ℤ) (F : ℤ → C.Obj) {a b : ℤ} (h : a = b) :
    C.comp (eqHom C F h) (prj L F a) = prj L F b := by
  subst h; rw [eqHom_rfl, C.id_comp]

theorem inj_eqHom (L : List ℤ) (F : ℤ → C.Obj) {a b : ℤ} (h : a = b) :
    C.comp (inj L F b) (eqHom C F h) = inj L F a := by
  subst h; rw [eqHom_rfl, C.comp_id]

def gA (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.Hom (C.tensorObj (C.tensorObj (X.obj p) (Y.obj (r - p))) (Z.obj (n - r)))
      (C.tensorObj (X.obj p) (C.tensorObj (Y.obj (r - p)) (Z.obj (n - p - (r - p))))) :=
  C.comp (C.tensorHom (C.id (X.obj p)) (C.tensorHom (C.id (Y.obj (r - p)))
    (eqHom C Z.obj (show n - r = n - p - (r - p) by omega)))) (C.assocHom _ _ _)

def hB (X Y Z : BoundedComplex C) (n p r : ℤ) :
    C.Hom (C.tensorObj (X.obj p) (C.tensorObj (Y.obj (r - p)) (Z.obj (n - p - (r - p)))))
      (C.tensorObj (C.tensorObj (X.obj p) (Y.obj (r - p))) (Z.obj (n - r))) :=
  C.comp (C.tensorHom (C.tensorHom (C.id (X.obj p)) (C.id (Y.obj (r - p))))
    (eqHom C Z.obj (show n - p - (r - p) = n - r by omega))) (C.assocInv _ _ _)

theorem hB_gA (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.comp (hB X Y Z n p r) (gA X Y Z n r p) = C.id _ := by
  unfold hB gA
  simp only [C.comp_assoc]
  rw [← C.comp_assoc _ (C.assocInv _ _ _) _, assoc_inv_nat]
  simp only [C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id, eqHom_trans, eqHom_rfl,
    C.tensor_id, C.assoc_inv_hom]

theorem gA_hB (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.comp (gA X Y Z n r p) (hB X Y Z n p r) = C.id _ := by
  unfold hB gA
  simp only [C.comp_assoc]
  rw [← C.comp_assoc _ (C.assocHom _ _ _) _, C.assoc_nat]
  simp only [C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id, eqHom_trans, eqHom_rfl,
    C.tensor_id, C.assoc_hom_inv]

def asE (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.Hom (C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
      (C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) :=
  C.comp (C.tensorHom (C.id (X.obj p))
      (inj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) (r - p)))
    (C.comp (gA X Y Z n r p)
      (C.tensorHom (prj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) p)
        (C.id (Z.obj (n - r)))))

def bsE (X Y Z : BoundedComplex C) (n p r : ℤ) :
    C.Hom (C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))
      (C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r))) :=
  C.comp (C.tensorHom (inj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) p)
        (C.id (Z.obj (n - r))))
    (C.comp (hB X Y Z n p r)
      (C.tensorHom (C.id (X.obj p))
        (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) (r - p))))

def asM (X Y Z : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens (tens X Y) Z).obj n) ((tens X (tens Y Z)).obj n) :=
  biprodMatrix C (intRange (tens X Y).lo (tens X Y).hi) (intRange X.lo X.hi)
    (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
    (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) (asE X Y Z n)

def bsM (X Y Z : BoundedComplex C) (n : ℤ) :
    C.Hom ((tens X (tens Y Z)).obj n) ((tens (tens X Y) Z).obj n) :=
  biprodMatrix C (intRange X.lo X.hi) (intRange (tens X Y).lo (tens X Y).hi)
    (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))
    (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r))) (bsE X Y Z n)

theorem ent_asM (X Y Z : BoundedComplex C) (n r p : ℤ) :
    ent (intRange (tens X Y).lo (tens X Y).hi) (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
      (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))
      (asM X Y Z n) r p = asE X Y Z n r p :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens (tens X Y) Z n) (ZO_tens X (tens Y Z) n) _ r p

theorem ent_bsM (X Y Z : BoundedComplex C) (n p r : ℤ) :
    ent (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))
      (intRange (tens X Y).lo (tens X Y).hi) (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
      (bsM X Y Z n) p r = bsE X Y Z n p r :=
  ent_matrix _ (nd _ _) _ _ (nd _ _) _ (ZO_tens X (tens Y Z) n) (ZO_tens (tens X Y) Z n) _ p r

theorem ba_same (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.comp (bsE X Y Z n p r) (asE X Y Z n r p) =
      C.tensorHom (C.comp (inj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) p)
        (prj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) p)) (C.id (Z.obj (n - r))) := by
  unfold asE bsE
  simp only [← C.comp_assoc]
  erw [C.comp_assoc (C.tensorHom (C.id _) (prj _ _ _)), ← C.tensor_comp, C.id_comp,
    pi_zo _ (nd _ _) _ (ZO_tens Y Z _), dif_pos rfl, eqHom_rfl, C.tensor_id, C.id_comp,
    C.comp_assoc (hB X Y Z n p r), hB_gA, C.id_comp, ← C.tensor_comp, C.id_comp]

theorem ba_ne (X Y Z : BoundedComplex C) (n r r' p : ℤ) (h : r ≠ r') :
    C.comp (bsE X Y Z n p r') (asE X Y Z n r p) = 0 := by
  unfold asE bsE
  simp only [← C.comp_assoc]
  erw [C.comp_assoc (C.tensorHom (C.id _) (prj _ _ _)), ← C.tensor_comp,
    pi_zo _ (nd _ _) _ (ZO_tens Y Z _), dif_neg (by omega), c_tensor_zero_right, c_zero_comp,
    c_comp_zero, c_comp_zero]

theorem ab_same (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.comp (asE X Y Z n r p) (bsE X Y Z n p r) =
      C.tensorHom (C.id (X.obj p))
        (C.comp (inj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) (r - p))
          (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) (r - p))) := by
  unfold asE bsE
  simp only [← C.comp_assoc]
  erw [C.comp_assoc (C.tensorHom (prj _ _ _) (C.id _)), ← C.tensor_comp, C.id_comp,
    pi_zo _ (nd _ _) _ (ZO_tens X Y r), dif_pos rfl, eqHom_rfl, C.tensor_id, C.id_comp,
    C.comp_assoc (gA X Y Z n r p), gA_hB, C.id_comp, ← C.tensor_comp, C.id_comp]

theorem ab_ne (X Y Z : BoundedComplex C) (n r p p' : ℤ) (h : p ≠ p') :
    C.comp (asE X Y Z n r p') (bsE X Y Z n p r) = 0 := by
  unfold asE bsE
  simp only [← C.comp_assoc]
  erw [C.comp_assoc (C.tensorHom (prj _ _ _) (C.id _)), ← C.tensor_comp,
    pi_zo _ (nd _ _) _ (ZO_tens X Y r), dif_neg h, c_tensor_zero_left, c_zero_comp,
    c_comp_zero, c_comp_zero]

theorem sum_shift_id (X Y Z : BoundedComplex C) (n p : ℤ) (hp : p ∈ intRange X.lo X.hi) :
    ((intRange (tens X Y).lo (tens X Y).hi).map fun r =>
      C.comp (inj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) (r - p))
          (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) (r - p))).sum =
      C.id (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))) := by
  apply ext_to _ (nd _ _) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))
  intro q hq
  rw [c_comp_listsum, C.comp_id]
  refine (sum_one _ (nd _ _) _ (q + p) ?_ ?_).trans ?_
  · intro b hb
    beta_reduce
    rw [C.comp_assoc, pi_zo _ (nd _ _) _ (ZO_tens Y Z (n - p)), dif_neg (by omega), c_zero_comp]
  · intro hn
    exfalso; apply hn
    rw [mem_intRange] at hp hq ⊢
    rw [tens_lo, tens_hi]; omega
  · beta_reduce
    rw [C.comp_assoc, pi_zo _ (nd _ _) _ (ZO_tens Y Z (n - p)), dif_pos (by omega), eqHom_prj]

theorem ab_inv1 (X Y Z : BoundedComplex C) (n : ℤ) :
    C.comp (bsM X Y Z n) (asM X Y Z n) = C.id _ := by
  apply ent_ext' _ (nd _ _) (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r))) _ (nd _ _)
    (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
  intro r _ r' _
  erw [ent_comp _ _ (intRange X.lo X.hi) (nd _ _) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))]
  simp only [ent_asM, ent_bsM]
  erw [ent_id _ (nd _ _) _ (ZO_tens (tens X Y) Z n)]
  by_cases h : r = r'
  · subst h
    rw [dif_pos rfl, eqHom_rfl]
    simp only [ba_same]
    erw [← tensor_listsum_left, ← id_sum _ (nd _ _), C.tensor_id]
    rfl
  · rw [dif_neg h]
    have hz : ∀ p, C.comp (bsE X Y Z n p r') (asE X Y Z n r p) = 0 := fun p => ba_ne X Y Z n r r' p h
    simp [hz]
    rfl

theorem ab_inv2 (X Y Z : BoundedComplex C) (n : ℤ) :
    C.comp (asM X Y Z n) (bsM X Y Z n) = C.id _ := by
  apply ent_ext' _ (nd _ _) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) _ (nd _ _)
    (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q)))))
  intro p hp p' _
  erw [ent_comp _ _ (intRange (tens X Y).lo (tens X Y).hi) (nd _ _)
    (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))]
  simp only [ent_asM, ent_bsM]
  erw [ent_id _ (nd _ _) _ (ZO_tens X (tens Y Z) n)]
  by_cases h : p = p'
  · subst h
    rw [dif_pos rfl, eqHom_rfl]
    simp only [ab_same]
    erw [← tensor_listsum_right, sum_shift_id X Y Z n p hp, C.tensor_id]
    rfl
  · rw [dif_neg h]
    have hz : ∀ r, C.comp (asE X Y Z n r p') (bsE X Y Z n p r) = 0 := fun r => ab_ne X Y Z n r p p' h
    simp [hz]
    rfl

end AssocA

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section AssocB

variable {C : AddMonoidalCat}

theorem tensor_comp_assoc {A A' A'' B B' B'' W : C.Obj} (f₂ : C.Hom A' A'') (g₂ : C.Hom B' B'')
    (f₁ : C.Hom A A') (g₁ : C.Hom B B') (k : C.Hom W (C.tensorObj A B)) :
    C.comp (C.tensorHom f₂ g₂) (C.comp (C.tensorHom f₁ g₁) k) =
      C.comp (C.tensorHom (C.comp f₂ f₁) (C.comp g₂ g₁)) k := by
  rw [C.comp_assoc, ← C.tensor_comp]

theorem inj_sum (L : List ℤ) (F : ℤ → C.Obj) (M : List ℤ) (hM : M.Nodup) (G : ℤ → C.Obj)
    (f : C.Hom (finBiprod C L F) (finBiprod C M G)) (p : ℤ) :
    C.comp f (inj L F p) = (M.map fun q => C.comp (inj M G q) (ent L F M G f p q)).sum := by
  calc C.comp f (inj L F p) = C.comp (C.id _) (C.comp f (inj L F p)) := (C.id_comp _).symm
    _ = _ := by
      rw [id_sum M hM G, c_listsum_comp]
      simp only [ent, C.comp_assoc]

theorem prj_sum (L : List ℤ) (hL : L.Nodup) (F : ℤ → C.Obj) (M : List ℤ) (G : ℤ → C.Obj)
    (f : C.Hom (finBiprod C L F) (finBiprod C M G)) (q : ℤ) :
    C.comp (prj M G q) f = (L.map fun p => C.comp (ent L F M G f p q) (prj L F p)).sum := by
  calc C.comp (prj M G q) f = C.comp (C.comp (prj M G q) f) (C.id _) := (C.comp_id _).symm
    _ = _ := by
      rw [id_sum L hL F, c_comp_listsum]
      simp only [ent, C.comp_assoc]

theorem dT_inj (X Y : BoundedComplex C) (n p : ℤ) :
    C.comp (totalTensorDiff X Y n) (inj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p))) p) =
      C.comp (inj (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) p)
          (totalTensorDiffEntry X Y n p p) +
        C.comp (inj (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (p + 1))
          (totalTensorDiffEntry X Y n p (p + 1)) := by
  erw [inj_sum _ _ _ (nd _ _) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) (totalTensorDiff X Y n) p]
  simp only [ent_tdiff]
  refine (sum_two _ (nd _ _) _ p (p + 1) (by omega) ?_ ?_ ?_)
  · intro b h1 h2
    beta_reduce
    rw [E_other X Y n p b h1 h2, c_comp_zero]; try rfl
  · intro h; beta_reduce; rw [inj_out _ _ _ h, c_zero_comp]; try rfl
  · intro h; beta_reduce; rw [inj_out _ _ _ h, c_zero_comp]; try rfl

theorem prj_dT (X Y : BoundedComplex C) (n q : ℤ) :
    C.comp (prj (intRange X.lo X.hi) (fun q => C.tensorObj (X.obj q) (Y.obj (n + 1 - q))) q)
        (totalTensorDiff X Y n) =
      C.comp (totalTensorDiffEntry X Y n q q)
          (prj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p))) q) +
        C.comp (totalTensorDiffEntry X Y n (q - 1) q)
          (prj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p))) (q - 1)) := by
  erw [prj_sum _ (nd _ _) (fun p => C.tensorObj (X.obj p) (Y.obj (n - p))) _ _ (totalTensorDiff X Y n) q]
  simp only [ent_tdiff]
  refine (sum_two _ (nd _ _) _ q (q - 1) (by omega) ?_ ?_ ?_)
  · intro b h1 h2
    beta_reduce
    rw [E_other X Y n b q (by omega) (by omega), c_zero_comp]; try rfl
  · intro h; beta_reduce; rw [prj_out _ _ _ h, c_comp_zero]; try rfl
  · intro h; beta_reduce; rw [prj_out _ _ _ h, c_comp_zero]; try rfl

theorem prj_eqHomT (Y Z : BoundedComplex C) {m k : ℤ} (h : m = k) (q : ℤ) :
    C.comp (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (k - q))) q)
        (eqHom C (tens Y Z).obj h) =
      C.comp (C.tensorHom (C.id (Y.obj q)) (eqHom C Z.obj (show m - q = k - q by omega)))
        (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - q))) q) := by
  subst h
  rw [eqHom_rfl, eqHom_rfl, C.tensor_id, C.id_comp]
  exact C.comp_id _

def iS (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.Hom (C.tensorObj (C.tensorObj (X.obj p) (Y.obj (r - p))) (Z.obj (n - r)))
      ((tens (tens X Y) Z).obj n) :=
  C.comp (inj (intRange (tens X Y).lo (tens X Y).hi)
      (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r))) r)
    (C.tensorHom (inj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) p)
      (C.id (Z.obj (n - r))))

def pT (X Y Z : BoundedComplex C) (n p q : ℤ) :
    C.Hom ((tens X (tens Y Z)).obj n)
      (C.tensorObj (X.obj p) (C.tensorObj (Y.obj q) (Z.obj (n - p - q)))) :=
  C.comp (C.tensorHom (C.id (X.obj p))
      (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))) q))
    (prj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (n - p - q))))) p)

theorem pT_f_iS (X Y Z : BoundedComplex C) (m n r p p' q : ℤ)
    (f : C.Hom ((tens (tens X Y) Z).obj n) ((tens X (tens Y Z)).obj m)) :
    C.comp (pT X Y Z m p' q) (C.comp f (iS X Y Z n r p)) =
      C.comp (C.tensorHom (C.id (X.obj p'))
        (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - p' - q))) q))
      (C.comp (ent (intRange (tens X Y).lo (tens X Y).hi)
          (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
          (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - p - q))))) f r p')
        (C.tensorHom (inj (intRange X.lo X.hi) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) p)
          (C.id (Z.obj (n - r))))) := by
  unfold pT iS ent
  exact (C.comp_assoc _ _ _).symm.trans (congrArg (C.comp _)
    ((congrArg (C.comp _) (C.comp_assoc _ _ _)).trans (C.comp_assoc _ _ _)))

theorem alpha_cmp (X Y Z : BoundedComplex C) (n r p p' q : ℤ) (h1 : p = p') (h2 : r - p = q) :
    C.comp (pT X Y Z n p' q) (C.comp (asM X Y Z n) (iS X Y Z n r p)) =
      C.comp (C.tensorHom (eqHom C X.obj h1) (C.tensorHom (eqHom C Y.obj h2)
        (eqHom C Z.obj (show n - r = n - p' - q by omega))))
        (C.assocHom (X.obj p) (Y.obj (r - p)) (Z.obj (n - r))) := by
  subst h1 h2
  rw [pT_f_iS, ent_asM]
  unfold asE gA
  simp only [← C.comp_assoc]
  erw [tensor_comp_assoc, C.id_comp, pi_zo _ (nd _ _) _ (ZO_tens Y Z _), dif_pos rfl, eqHom_rfl,
    C.tensor_id, C.id_comp]
  erw [← C.tensor_comp, C.comp_id, pi_zo _ (nd _ _) _ (ZO_tens X Y _), dif_pos rfl, eqHom_rfl,
    C.tensor_id, C.comp_id, eqHom_rfl, eqHom_rfl]

theorem alpha_cmp_zero (X Y Z : BoundedComplex C) (n r p p' q : ℤ) (h : ¬ (p = p' ∧ r - p = q)) :
    C.comp (pT X Y Z n p' q) (C.comp (asM X Y Z n) (iS X Y Z n r p)) = 0 := by
  rw [pT_f_iS, ent_asM]
  unfold asE gA
  simp only [← C.comp_assoc]
  by_cases h1 : p = p'
  · erw [tensor_comp_assoc, pi_zo _ (nd _ _) _ (ZO_tens Y Z _), dif_neg (by omega),
      c_tensor_zero_right, c_zero_comp]
  · erw [← C.tensor_comp, pi_zo _ (nd _ _) _ (ZO_tens X Y _), dif_neg h1, c_tensor_zero_left]
    repeat erw [c_comp_zero]

end AssocB

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section AssocC

variable {C : AddMonoidalCat}

theorem prjYZ_d (Y Z : BoundedComplex C) (m k : ℤ) (h : m + 1 = k) (q : ℤ) :
    C.comp (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (k - q))) q)
      (C.comp (eqHom C (tens Y Z).obj h) ((tens Y Z).d m)) =
    C.comp (sg q • C.tensorHom (C.id (Y.obj q))
        (C.comp (eqHom C Z.obj (show m - q + 1 = k - q by omega)) (Z.d (m - q))))
      (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - q))) q) +
    C.comp (C.tensorHom (C.comp (eqHom C Y.obj (show q - 1 + 1 = q by omega)) (Y.d (q - 1)))
        (eqHom C Z.obj (show m - (q - 1) = k - q by omega)))
      (prj (intRange Y.lo Y.hi) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - q))) (q - 1)) := by
  subst h
  rw [eqHom_rfl]
  erw [C.id_comp, tens_d, prj_dT Y Z m q]
  rw [E_diag Y Z m q q rfl, E_succ Y Z m (q - 1) q (by omega), eqHom_rfl]

theorem pT_dT (X Y Z : BoundedComplex C) (n p q : ℤ) :
    C.comp (pT X Y Z (n + 1) p q) ((tens X (tens Y Z)).d n) =
      C.comp (sg p • C.tensorHom (C.id (X.obj p)) (sg q • C.tensorHom (C.id (Y.obj q))
          (C.comp (eqHom C Z.obj (show n - p - q + 1 = n + 1 - p - q by omega)) (Z.d (n - p - q)))))
        (pT X Y Z n p q) +
      C.comp (sg p • C.tensorHom (C.id (X.obj p))
          (C.tensorHom (C.comp (eqHom C Y.obj (show q - 1 + 1 = q by omega)) (Y.d (q - 1)))
            (eqHom C Z.obj (show n - p - (q - 1) = n + 1 - p - q by omega))))
        (pT X Y Z n p (q - 1)) +
      C.comp (C.tensorHom (C.comp (eqHom C X.obj (show p - 1 + 1 = p by omega)) (X.d (p - 1)))
          (C.tensorHom (C.id (Y.obj q)) (eqHom C Z.obj (show n - (p - 1) - q = n + 1 - p - q by omega))))
        (pT X Y Z n (p - 1) q) := by
  unfold pT
  rw [tens_d]
  erw [← C.comp_assoc, prj_dT X (tens Y Z) n p]
  rw [E_diag X (tens Y Z) n p p rfl, E_succ X (tens Y Z) n (p - 1) p (by omega), eqHom_rfl]
  erw [C.comp_add]
  congr 1
  · erw [c_zsmul_comp, c_comp_zsmul, C.comp_assoc, ← C.tensor_comp, C.id_comp,
      prjYZ_d Y Z (n - p) (n + 1 - p) _ q, C.tensor_add_right, C.add_comp, smul_add]
    congr 1
    · conv_rhs => erw [c_zsmul_comp, C.comp_assoc, ← C.tensor_comp, C.id_comp, c_zsmul_comp]
      conv_lhs => erw [c_zsmul_comp]
      rfl
    · conv_rhs => erw [c_zsmul_comp, C.comp_assoc, ← C.tensor_comp, C.id_comp]
      rfl
  · erw [C.comp_assoc, ← C.tensor_comp, C.id_comp, prj_eqHomT Y Z _ q, C.comp_assoc, ← C.tensor_comp,
      C.comp_id]
    rfl


theorem dS_iS (X Y Z : BoundedComplex C) (n r p : ℤ) :
    C.comp ((tens (tens X Y) Z).d n) (iS X Y Z n r p) =
      C.comp (iS X Y Z (n + 1) r p)
        (sg r • C.tensorHom (C.tensorHom (C.id (X.obj p)) (C.id (Y.obj (r - p))))
          (C.comp (eqHom C Z.obj (show n - r + 1 = n + 1 - r by omega)) (Z.d (n - r)))) +
      C.comp (iS X Y Z (n + 1) (r + 1) p)
        (C.tensorHom (sg p • C.tensorHom (C.id (X.obj p))
            (C.comp (eqHom C Y.obj (show r - p + 1 = r + 1 - p by omega)) (Y.d (r - p))))
          (eqHom C Z.obj (show n - r = n + 1 - (r + 1) by omega))) +
      C.comp (iS X Y Z (n + 1) (r + 1) (p + 1))
        (C.tensorHom (C.tensorHom (X.d p) (eqHom C Y.obj (show r - p = r + 1 - (p + 1) by omega)))
          (eqHom C Z.obj (show n - r = n + 1 - (r + 1) by omega))) := by
  unfold iS
  rw [tens_d]
  erw [C.comp_assoc, dT_inj (tens X Y) Z n r]
  rw [E_diag (tens X Y) Z n r r rfl, E_succ (tens X Y) Z n r (r + 1) rfl, eqHom_rfl, eqHom_rfl, tens_d]
  erw [C.add_comp]
  rw [add_assoc]
  congr 1
  · conv_lhs => erw [← C.comp_assoc, c_zsmul_comp, ← C.tensor_comp, C.comp_id, C.id_comp, c_comp_zsmul]
    conv_rhs => erw [← C.comp_assoc, c_comp_zsmul, ← C.tensor_comp, C.tensor_id, C.comp_id, C.id_comp,
      c_comp_zsmul]
    rfl
  · conv_lhs => erw [← C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id, dT_inj X Y r p]
    rw [E_diag X Y r p p rfl, E_succ X Y r p (p + 1) rfl, eqHom_rfl, eqHom_rfl]
    conv_lhs => erw [C.id_comp, C.tensor_add_left, C.comp_add]
    congr 1
    · conv_rhs => erw [← C.comp_assoc, ← C.tensor_comp, C.id_comp]
      rfl
    · conv_rhs => erw [← C.comp_assoc, ← C.tensor_comp, C.id_comp]
      rfl

end AssocC

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section AssocD

variable {C : AddMonoidalCat}

theorem juggle {A B D E F G : C.Obj} (a : C.Hom F G) (b : C.Hom E F) (f : C.Hom D E)
    (i : C.Hom B D) (j : C.Hom A B) :
    C.comp (C.comp a b) (C.comp f (C.comp i j)) = C.comp a (C.comp b (C.comp (C.comp f i) j)) := by
  simp only [C.comp_assoc]

theorem ext_ST (X Y Z : BoundedComplex C) (m n : ℤ)
    (f g : C.Hom ((tens (tens X Y) Z).obj n) ((tens X (tens Y Z)).obj m))
    (h : ∀ r ∈ intRange (tens X Y).lo (tens X Y).hi, ∀ p ∈ intRange X.lo X.hi,
      ∀ p' ∈ intRange X.lo X.hi, ∀ q ∈ intRange Y.lo Y.hi,
      C.comp (pT X Y Z m p' q) (C.comp f (iS X Y Z n r p)) =
        C.comp (pT X Y Z m p' q) (C.comp g (iS X Y Z n r p))) : f = g := by
  apply ext_from _ (nd _ _) (fun r => C.tensorObj (finBiprod C (intRange X.lo X.hi)
    (fun p => C.tensorObj (X.obj p) (Y.obj (r - p)))) (Z.obj (n - r)))
  intro r hr
  apply ext_tl _ (nd _ _) (fun p => C.tensorObj (X.obj p) (Y.obj (r - p))) (Z.obj (n - r))
  intro p hp
  apply ext_to _ (nd _ _) (fun p => C.tensorObj (X.obj p) (finBiprod C (intRange Y.lo Y.hi)
    (fun q => C.tensorObj (Y.obj q) (Z.obj (m - p - q)))))
  intro p' hp'
  apply ext_tr _ (nd _ _) (fun q => C.tensorObj (Y.obj q) (Z.obj (m - p' - q))) (X.obj p')
  intro q hq
  have := h r hr p hp p' hp' q hq
  unfold pT iS at this
  exact (juggle _ _ _ _ _).symm.trans (this.trans (juggle _ _ _ _ _))

theorem term1 (X Y Z : BoundedComplex C) (n r p p' q : ℤ) :
    C.comp (sg p' • C.tensorHom (C.id (X.obj p')) (sg q • C.tensorHom (C.id (Y.obj q))
          (C.comp (eqHom C Z.obj (show n - p' - q + 1 = n + 1 - p' - q by omega)) (Z.d (n - p' - q)))))
        (C.comp (pT X Y Z n p' q) (C.comp (asM X Y Z n) (iS X Y Z n r p))) =
      C.comp (C.comp (pT X Y Z (n + 1) p' q) (C.comp (asM X Y Z (n + 1)) (iS X Y Z (n + 1) r p)))
        (sg r • C.tensorHom (C.tensorHom (C.id (X.obj p)) (C.id (Y.obj (r - p))))
          (C.comp (eqHom C Z.obj (show n - r + 1 = n + 1 - r by omega)) (Z.d (n - r)))) := by
  by_cases hc : p = p' ∧ r - p = q
  · obtain ⟨rfl, rfl⟩ := hc
    rw [alpha_cmp X Y Z n r p p (r - p) rfl rfl, alpha_cmp X Y Z (n + 1) r p p (r - p) rfl rfl]
    simp only [eqHom_rfl, c_zsmul_comp, c_comp_zsmul, c_tensor_zsmul_right, c_tensor_zsmul_left,
      smul_smul]
    rw [← sg_add, show p + (r - p) = r by omega]
    congr 1
    rw [← C.comp_assoc, C.assoc_nat]
    simp only [C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
    congr 2
    simp only [← C.comp_assoc, eqHom_comp_eqHom, dword_r, dword_r', eqHom_trans]
  · rw [alpha_cmp_zero X Y Z n r p p' q hc, alpha_cmp_zero X Y Z (n + 1) r p p' q hc, c_comp_zero,
      c_zero_comp]

theorem term2 (X Y Z : BoundedComplex C) (n r p p' q : ℤ) :
    C.comp (sg p' • C.tensorHom (C.id (X.obj p'))
          (C.tensorHom (C.comp (eqHom C Y.obj (show q - 1 + 1 = q by omega)) (Y.d (q - 1)))
            (eqHom C Z.obj (show n - p' - (q - 1) = n + 1 - p' - q by omega))))
        (C.comp (pT X Y Z n p' (q - 1)) (C.comp (asM X Y Z n) (iS X Y Z n r p))) =
      C.comp (C.comp (pT X Y Z (n + 1) p' q) (C.comp (asM X Y Z (n + 1)) (iS X Y Z (n + 1) (r + 1) p)))
        (C.tensorHom (sg p • C.tensorHom (C.id (X.obj p))
            (C.comp (eqHom C Y.obj (show r - p + 1 = r + 1 - p by omega)) (Y.d (r - p))))
          (eqHom C Z.obj (show n - r = n + 1 - (r + 1) by omega))) := by
  by_cases hc : p = p' ∧ r + 1 - p = q
  · obtain ⟨rfl, rfl⟩ := hc
    rw [alpha_cmp X Y Z n r p p (r + 1 - p - 1) rfl (by omega),
      alpha_cmp X Y Z (n + 1) (r + 1) p p (r + 1 - p) rfl rfl]
    simp only [eqHom_rfl, c_zsmul_comp, c_comp_zsmul, c_tensor_zsmul_right, c_tensor_zsmul_left,
      smul_smul]
    congr 1
    rw [← C.comp_assoc, C.assoc_nat]
    simp only [C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
    congr 2
    all_goals simp only [← C.comp_assoc, eqHom_comp_eqHom, dword_r, dword_r', eqHom_trans]
  · rw [alpha_cmp_zero X Y Z n r p p' (q - 1) (by omega),
      alpha_cmp_zero X Y Z (n + 1) (r + 1) p p' q hc, c_comp_zero, c_zero_comp]

theorem term3 (X Y Z : BoundedComplex C) (n r p p' q : ℤ) :
    C.comp (C.tensorHom (C.comp (eqHom C X.obj (show p' - 1 + 1 = p' by omega)) (X.d (p' - 1)))
          (C.tensorHom (C.id (Y.obj q)) (eqHom C Z.obj (show n - (p' - 1) - q = n + 1 - p' - q by omega))))
        (C.comp (pT X Y Z n (p' - 1) q) (C.comp (asM X Y Z n) (iS X Y Z n r p))) =
      C.comp (C.comp (pT X Y Z (n + 1) p' q)
          (C.comp (asM X Y Z (n + 1)) (iS X Y Z (n + 1) (r + 1) (p + 1))))
        (C.tensorHom (C.tensorHom (X.d p) (eqHom C Y.obj (show r - p = r + 1 - (p + 1) by omega)))
          (eqHom C Z.obj (show n - r = n + 1 - (r + 1) by omega))) := by
  by_cases hc : p + 1 = p' ∧ r - p = q
  · obtain ⟨rfl, rfl⟩ := hc
    rw [alpha_cmp X Y Z n r p (p + 1 - 1) (r - p) (by omega) rfl,
      alpha_cmp X Y Z (n + 1) (r + 1) (p + 1) (p + 1) (r - p) rfl (by omega)]
    rw [← C.comp_assoc, C.assoc_nat]
    simp only [C.comp_assoc, ← C.tensor_comp, C.id_comp, C.comp_id]
    congr 2
    all_goals simp only [← C.comp_assoc, eqHom_comp_eqHom, dword_r, dword_r', eqHom_trans, eqHom_rfl,
      C.id_comp, C.comp_id]
  · rw [alpha_cmp_zero X Y Z n r p (p' - 1) q (by omega),
      alpha_cmp_zero X Y Z (n + 1) (r + 1) (p + 1) p' q (by omega), c_comp_zero, c_zero_comp]

end AssocD

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

section AssocE

variable {C : AddMonoidalCat}

theorem as_comm (X Y Z : BoundedComplex C) (n : ℤ) :
    C.comp ((tens X (tens Y Z)).d n) (asM X Y Z n) =
      C.comp (asM X Y Z (n + 1)) ((tens (tens X Y) Z).d n) := by
  apply ext_ST X Y Z (n + 1) n
  intro r _ p _ p' _ q _
  rw [← C.comp_assoc ((tens X (tens Y Z)).d n), C.comp_assoc (pT X Y Z (n + 1) p' q), pT_dT,
    ← C.comp_assoc (asM X Y Z (n + 1)), dS_iS]
  simp only [C.add_comp, C.comp_add, ← C.comp_assoc]
  rw [term1, term2, term3]
  simp only [← C.comp_assoc]

def assocIso (X Y Z : BoundedComplex C) : ChainIso (tens (tens X Y) Z) (tens X (tens Y Z)) :=
  mkIso ⟨asM X Y Z, as_comm X Y Z⟩ (bsM X Y Z) (ab_inv1 X Y Z) (ab_inv2 X Y Z)

end AssocE

end OMA.X382082


namespace OMA.X382082

open OMA.S_mo_382082

theorem assoc_nonempty {C : AddMonoidalCat} (X Y Z : BoundedComplex C) :
    Nonempty (ChainIso (tens (tens X Y) Z) (tens X (tens Y Z))) := ⟨assocIso X Y Z⟩

theorem full_thm : type_of% @OMA.S_mo_382082.main := by
  refine ⟨fun C => ?_, ses_acyclic, part4b⟩
  refine ⟨tens, fun φ ψ => tensMap φ ψ, fun φ => cone φ, fun {X Y} _ => zeroCM Y _,
    fun {X Y} φ => zeroCM (cone φ) (shiftComplex X), leftShift, rightShift,
    fun X Y n => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun φ ψ n => ⟨rfl, rfl, rfl⟩,
    tensMap_id, tensMap_comp, fun f₁ f₂ g₁ g₂ hf hg => htpy_tens f₁ f₂ g₁ g₂ hf hg,
    fun X => ⟨leftUnitor X⟩, fun X => ⟨rightUnitor X⟩, assoc_nonempty, tc3,
    fun {X Y} φ Z => ⟨fun n => ⟨rfl, rfl, rfl⟩, ⟨eR φ Z, fun n => ?_, fun n => ?_⟩,
      ⟨eL φ Z, fun n => ?_, fun n => ?_⟩⟩⟩
  · show C.comp _ (totalTensorMapDeg (zeroCM Y (cone φ)) (idChainMap Z) n) = 0
    rw [tmd_zero_left]; erw [c_comp_zero]
  · show C.comp 0 _ = C.comp _ (totalTensorMapDeg (zeroCM (cone φ) (shiftComplex X)) (idChainMap Z) n)
    rw [tmd_zero_left]; erw [c_comp_zero, c_zero_comp]
  · show C.comp _ (totalTensorMapDeg (idChainMap Z) (zeroCM Y (cone φ)) n) = 0
    rw [tmd_zero_right]; erw [c_comp_zero]
  · show C.comp 0 _ = C.comp _ (totalTensorMapDeg (idChainMap Z) (zeroCM (cone φ) (shiftComplex X)) n)
    rw [tmd_zero_right]; erw [c_comp_zero, c_zero_comp]

end OMA.X382082

theorem OMA.solution : type_of% @OMA.S_mo_382082.main := OMA.X382082.full_thm
