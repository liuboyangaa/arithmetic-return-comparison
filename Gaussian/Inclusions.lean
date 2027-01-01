import Gaussian.Presentations

/-! A restriction of covers in the original sense determines a unique
inclusion between any two operator presentations over the same ambient
field. No prior identification of their constant fields is needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

def OverMap (φ : OpsIn L Λ) (ψ : OpsIn K Λ) (i : K →ₒ L) : Prop :=
  ∀ a, φ (i a) = ψ a

theorem overMap_unique {j : K →ₒ L} (e : OverMap φ ψ i) (h : OverMap φ ψ j) :
    i = j := OpHom.ext fun a => φ.toOpHom.injective ((e a).trans (h a).symm)

theorem overMap_exists (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) : ∃! i, OverMap φ ψ i := by
  obtain ⟨i,e⟩ := OpHom.exists_comp_eq ψ.toOpHom φ.toOpHom fun c =>
    a.mem_range.mpr (r.mem.mp (b.mem_range.mp ⟨c,rfl⟩)).1
  have k : OverMap φ ψ i := DFunLike.congr_fun e
  exact ⟨i,k,fun _ h => overMap_unique h k⟩

theorem overMap_act (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) (e : OverMap φ ψ i) (z : Z) (c : K) :
    α z (i c) = i (β (q z) c) := by
  apply φ.toOpHom.injective
  apply Op.graph_inj.mp
  change (φ (α z (i c))).graph = (φ (i _)).graph
  rw [a.act,e c,e _,b.act,r.act (b.mem_range.mp ⟨c,rfl⟩)]

theorem overMap_consts (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (e : OverMap φ ψ i) (c : L) : c ∈ consts L ↔ ∃ d ∈ consts K, i d = c := by
  constructor
  · intro m
    obtain ⟨d,t⟩ := b.mem_range.mpr (M.act.constants_le (a.mem_consts.mp m))
    exact ⟨d,b.mem_consts.mpr (by rw [t]; exact a.mem_consts.mp m),
      φ.toOpHom.injective ((e d).trans t)⟩
  · rintro ⟨d,h,rfl⟩
    exact a.mem_consts.mpr (by rw [e]; exact b.mem_consts.mp h)

theorem overMap_fixed (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) (e : OverMap φ ψ i) (c : L) :
    c ∈ range i ↔ ∀ z, q z = 1 → α z c = c := by
  constructor
  · rintro ⟨d,rfl⟩ z h
    rw [overMap_act a b r e,h,β.one_apply]
  · intro h
    obtain ⟨d,t⟩ := b.mem_range.mpr (r.mem.mpr ⟨a.mem_range.mp ⟨c,rfl⟩,fun z k =>
      (a.act z c).symm.trans (by rw [h z k])⟩)
    exact ⟨d,φ.toOpHom.injective ((e d).trans t)⟩

theorem restriction_kernel_compact (q : Onto Z Y) :
    CompactSpace q.hom.toMonoidHom.ker := by
  apply isCompact_iff_compactSpace.mp
  apply (Z.isCompact_preimage_pos (isCompact_singleton (x := (0:ℝ)))).of_isClosed_subset
  · exact isClosed_singleton.preimage q.hom.continuous
  · intro z m
    change q z = 1 at m
    show Z.pos z = 0
    rw [← q.pos_hom,m]
    simp

end ReturnComparison.Gaussian
