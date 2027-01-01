import GaussianModel.Foundations.CompactLieGroups.SimpleFactors

/-! Realize maximal closed proper K-normal subgroups by cutting K
with simple quotients. All lattices below are in the ambient group. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations Function Subgroup Set
namespace CentralKernel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {K : Subgroup G}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

def cut (φ : K →ₜ* H) : Subgroup G := φ.toMonoidHom.ker.map K.subtype

variable {φ : K →ₜ* H}

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [IsTopologicalGroup H] [T2Space H] in
theorem cut_mem (x : K) : (x : G) ∈ cut φ ↔ φ x = 1 := by
  constructor
  · rintro ⟨y,m,e⟩
    exact (congrArg φ (show x = y from Subtype.ext e.symm)).trans m
  · exact fun m => ⟨x,m,rfl⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem cut_closed (c : IsClosed (K : Set G)) (φ : K →ₜ* H) :
    IsClosed (cut φ : Set G) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp c.isCompact
  have t : IsClosed (φ.toMonoidHom.ker : Set K) := isClosed_eq φ.continuous continuous_const
  exact (t.isCompact.image (continuous_subtype_val (p := (· ∈ K)))).isClosed

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [IsTopologicalGroup H] [T2Space H] in
theorem cut_lt (s : Lie.IsSimple H) (u : Surjective φ) : cut φ < K := by
  refine lt_of_le_not_ge (map_subtype_le _) fun h => ?_
  have e (a : H) : a = 1 := by
    obtain ⟨x,rfl⟩ := u a
    exact (cut_mem x).mp (h x.property)
  obtain ⟨a,b,m⟩ := s.noncomm
  exact m (by rw [e a,one_mul,mul_one])

end CentralKernel
end ReturnComparison.Gaussian
