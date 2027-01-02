import Gaussian.IntegralPacket

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open NumberField

def integerDiag (u : ℕ → ℤ) := diag (fun D => (u D : Qbar))

def shared (M : Mx A) (N : Mx B) (s : Finset (ℕ → ℤ)) : Prop :=
  ∃ u : L.Map Unit Unit, u ∈ bounded L ∧ u ≠ 0 ∧
    ∀ t ∈ s, N.op (integerDiag t) * u = u * M.op (integerDiag t)

def Packet (z : 𝓞 Qbar) (s : Finset (ℕ → ℤ)) : Prop :=
  (∀ t ∈ s, (integerDiag t).Admissible) ∧
  ∀ i ∈ (poly z).support, ∃ t ∈ s, integerDiag t = diag ((poly z).coeff i).val

theorem packet_exists (z : 𝓞 Qbar) : ∃ s, Packet z s := by
  choose k h using integer_coeff z
  have d (i : ℕ) : integerDiag (k i) = diag ((poly z).coeff i).val :=
    congrArg diag (funext fun D => (h i D).symm)
  refine ⟨(poly z).support.image k,?_,fun i hi =>
    ⟨_,Finset.mem_image_of_mem k hi,d i⟩⟩
  intro t m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  rw [d]
  exact admissible ((poly z).coeff i).property

theorem root_intertwines {M : Mx A} {N : Mx B} {z : 𝓞 Qbar} {s : Finset (ℕ → ℤ)}
    (k : Packet z s) (h : shared M N s) :
    ∃ σ : GalQ, ∃ v : L.Map Unit Unit, v ∈ bounded L ∧ v ≠ 0 ∧
      N.op (scalar (σ z.val)) * v = v * M.op (scalar z.val) := by
  obtain ⟨u,m,n,b⟩ := h
  have r : z ∈ support z := (support_iff z z).mpr ⟨1,one_smul ..⟩
  let w : bounded L := ⟨u,m⟩
  have e (i) (l : i ∈ (poly z).support) :
      rep N ((poly z).coeff i) * w = w * rep M ((poly z).coeff i) := by
    obtain ⟨t,g,p⟩ := k.2 i l
    have j := b t g
    rw [p] at j
    exact Subtype.ext j
  obtain ⟨y,a,v,d,c⟩ := Sylvester.root_acts (rep N) (rep M) (powers z)
    powers r rfl w (fun q => n (congrArg Subtype.val q)) e
  obtain ⟨σ,rfl⟩ := (support_iff z y).mp a
  exact ⟨σ,v.val,v.property,fun q => d (Subtype.ext q),congrArg Subtype.val c⟩

end ScalarActions
end ReturnComparison.Gaussian
