import OMAStatements.S_mo_278223

open OMA.S_mo_278223

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_278223.main := by
  intro G _
  refine ⟨?_, ?_⟩
  · intro f g hf hg
    unfold Almost at *
    apply ((hf.mul (hg.image f)).mul hf).subset
    rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = g (x * y) * (g x * g y)⁻¹ := ⟨_, rfl⟩
    have hge : g (x * y) = e * (g x * g y) := by rw [he]; group
    have h1 : f (e * (g x * g y)) * (f e * f (g x * g y))⁻¹ ∈
        Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹ :=
      ⟨(e, g x * g y), rfl⟩
    have h2 : f (g x * g y) * (f (g x) * f (g y))⁻¹ ∈
        Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹ :=
      ⟨(g x, g y), rfl⟩
    have h3 : f e ∈ f '' (Set.range fun p : G × G => g (p.1 * p.2) * (g p.1 * g p.2)⁻¹) :=
      ⟨e, ⟨(x, y), he.symm⟩, rfl⟩
    have mem := Set.mul_mem_mul (Set.mul_mem_mul h1 h3) h2
    convert mem using 1
    simp only [Function.comp_apply]
    rw [hge]
    group
  · constructor
    · intro H
      have hid : Almost (id : G → G) := by
        apply (Set.finite_singleton (1 : G)).subset
        rintro _ ⟨p, rfl⟩
        simp
      have := H id id hid hid
      apply this.subset
      rintro _ ⟨⟨a, b⟩, rfl⟩
      refine ⟨(b, b⁻¹ * a * b), ?_⟩
      simp only [id]
      group
    · intro hC f g hf hg
      unfold Almost at *
      apply ((((hf.mul hC).mul hC).mul hg).mul hC).subset
      rintro _ ⟨⟨x, y⟩, rfl⟩
      have hd : f (x * y) * (f x * f y)⁻¹ ∈
          Set.range fun p : G × G => f (p.1 * p.2) * (f p.1 * f p.2)⁻¹ := ⟨(x, y), rfl⟩
      have he : g (x * y) * (g x * g y)⁻¹ ∈
          Set.range fun p : G × G => g (p.1 * p.2) * (g p.1 * g p.2)⁻¹ := ⟨(x, y), rfl⟩
      have hk : ∀ u v : G, u * v * u⁻¹ * v⁻¹ ∈
          Set.range fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ := fun u v => ⟨(u, v), rfl⟩
      have mem := Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hd
        (hk (f x) ((f y * (g (x * y) * (g x * g y)⁻¹) * (f y)⁻¹ * (g (x * y) * (g x * g y)⁻¹)⁻¹)
          * (g (x * y) * (g x * g y)⁻¹) * (f y * g x * (f y)⁻¹ * (g x)⁻¹))))
        (hk (f y) (g (x * y) * (g x * g y)⁻¹))) he) (hk (f y) (g x))
      convert mem using 1
      group
