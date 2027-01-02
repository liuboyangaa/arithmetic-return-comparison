import Gaussian.KernelMaps
noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GaussianFoundations Function Set
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open CentralKernel (Separated)
open scoped Classical
variable {W : Candidate}
  {G H T : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group T] [TopologicalSpace T]
  {φ : G →ₜ* W.W} {ψ : H →ₜ* W.W}

theorem blind_map (q : G →ₜ* H) (s : Surjective q) {x : G}
    (u : x ∈ CentralKernel.invisible G) : q x ∈ CentralKernel.invisible H := by
  intro J _ _ _ _ g b r
  exact u J (g.comp q) (b.comp s) r

theorem natural (q : G →ₜ* H) (s : Surjective q) (l : ∀ x, ψ (q x) = φ x) :
    (defect φ).map q.toMonoidHom ≤ defect ψ := by
  rintro _ ⟨_,⟨x,t,rfl⟩,rfl⟩
  exact ⟨_,blind_map (onKernel q l) (onKernel_onto q l s) t,rfl⟩

theorem minimal (q : G →ₜ* H) (s : Surjective q) (l : ∀ x, ψ (q x) = φ x)
    (a : Separated ψ.toMonoidHom.ker) : defect φ ≤ q.toMonoidHom.ker := by
  rintro _ ⟨x,t,rfl⟩
  have b := blind_map (onKernel q l) (onKernel_onto q l s) t
  suffices onKernel q l x = 1 from congrArg Subtype.val this
  by_contra n
  obtain ⟨T,_,_,_,_,f,v,c,d⟩ := a _ n
  exact d (b T f v c)

theorem via (q : G →ₜ* H) (p : IsOpenMap q) (s : Surjective q) (f : G →ₜ* T)
    (a : ∀ x, q x = 1 → f x = 1) :
    ∃! g : H →ₜ* T, ∀ x, g (q x) = f x := by
  have y (x z : G) (k : q x = q z) : f x = f z := by
    have r := a (x*z⁻¹) (by rw [map_mul,map_inv,k,mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at r
  have t := s
  choose u b using t
  let g := MonoidHom.mk' (fun x => f (u x)) (fun x z =>
    (y (u (x*z)) (u x * u z) (by rw [b,map_mul,b,b])).trans (map_mul f _ _))
  have m (x) : g (q x) = f x := y _ _ (b _)
  have c : Continuous g := (p.isQuotientMap q.continuous s).continuous_iff.mpr
    (f.continuous.congr fun x => (m x).symm)
  refine ⟨⟨g,c⟩,m,fun g' l => ?_⟩
  ext z
  obtain ⟨x,rfl⟩ := s z
  exact (l x).trans (m x).symm

theorem separated (q : G →ₜ* H) (s : Surjective q) (p : IsOpenMap q)
    (l : ∀ x, ψ (q x) = φ x) (k : q.toMonoidHom.ker = defect φ) :
    Separated ψ.toMonoidHom.ker := by
  intro y n
  obtain ⟨x,rfl⟩ := onKernel_onto q l s y
  have d : x ∉ CentralKernel.invisible φ.toMonoidHom.ker := by
    intro u
    exact n (Subtype.ext (k.ge (show x.val ∈ defect φ from ⟨x,u,rfl⟩)))
  by_contra e
  apply d
  intro T _ _ _ _ f v c
  have a (z) (j : onKernel q l z = 1) : f z = 1 := by
    have b : z.val ∈ q.toMonoidHom.ker := congrArg Subtype.val j
    obtain ⟨w,t,r⟩ := k.le b
    have u : w = z := Subtype.ext r
    exact u ▸ t _ f v c
  obtain ⟨g,m,_⟩ := via (onKernel q l) (onKernel_open q l p) (onKernel_onto q l s) f a
  have onto : Surjective g := by
    intro u
    obtain ⟨z,rfl⟩ := v u
    exact ⟨_,m z⟩
  by_contra r
  exact e ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,g,onto,c,by rw [m];exact r⟩

end Reduction
end ReturnComparison.Gaussian
