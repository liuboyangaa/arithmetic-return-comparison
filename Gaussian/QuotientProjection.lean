import Gaussian.UpperNumbering
import Gaussian.RamificationLimit

/-! The actual quotient by time and the Galois projection carries
the required Frobenius predicate without additional structure on
the ambient world. -/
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

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open LanglandsGroupTheory (IsFrobenius)

theorem descends_galois {δ : Y →ₜ* GalQ} (h : CoversGal N γ) (r : Restricts N M q)
    (eq : ∀ z, δ (q z) = γ z) : CoversGal M δ := by
  obtain ⟨_,_,_,_,⟨R⟩⟩ := CoversAreCurves.out N
  have test := matches_of_cover R h
  intro U o
  obtain ⟨W,π,l,k⟩ := exists_lie_hom (δ.continuous.tendsto' 1 1 (map_one δ) o)
  filter_upwards [LanglandsGroupTheory.eventually_conj M π.toContinuousMonoidHom l]
    with p a y m
  obtain ⟨x,b,f⟩ := good_witness test p
  have c : IsFrobenius M p (q x) :=
    b.restrict (f := q.hom) ⟨r.le,q.surjective,q.pos_hom,fun u _ n => r.act n u⟩
  obtain ⟨g,e⟩ := a _ _ c m
  refine ⟨δ (g * q x * g⁻¹),?_,?_⟩
  · rw [map_mul,map_mul,map_inv,eq]
    exact f.conj _
  · have s := k ((g * q x * g⁻¹)⁻¹ * y) (by rw [map_mul,map_inv,inv_mul_eq_one]; exact e.symm)
    change δ _ ∈ U at s
    rwa [map_mul,map_inv] at s

theorem quotient_galois (h : CoversGal N γ) {T : Cover Θ (.prod GalQ)}
    (r : Restricts N T (coverQuotient h)) : CoversGal T (Flow.snd GalQ) :=
  descends_galois h r fun _ => rfl

theorem quotient_presentation (h : CoversGal N γ) (a : φ.PresentsCover N α) :
    ∃ (T : Cover Θ (.prod GalQ)) (K : Type) (_ : CField K)
      (δ : Translations K (Flow.prod GalQ)) (ψ : OpsIn K Λ) (i : K →ₒ L),
      Restricts N T (coverQuotient h) ∧ ψ.PresentsCover T δ ∧ OverMap φ ψ i ∧
      CoversGal T (Flow.snd GalQ) := by
  obtain ⟨T,r⟩ := exists_quotient N (coverQuotient h)
  obtain ⟨K,_,δ,ψ,b⟩ := exists_presentsCover T
  obtain ⟨i,e,_⟩ := overMap_exists a b r
  exact ⟨T,K,_,δ,ψ,i,r,b,e,quotient_galois h r⟩

theorem period_quotient (t : TowerAction α β q i) (h : LiesOver i x y) :
    IsOpenQuotientMap (periodMap t h) := by
  have s := period_onto t h
  have c := (periodMap t h).continuous
  exact ⟨s,c,MonoidHom.isOpenMap_of_sigmaCompact (periodMap t h : x.D →* y.D) s c⟩

theorem bijective_arithmetic :
    BijOn (Flow.snd GalQ) {z | (Flow.prod GalQ).pos z = 0} univ := by
  exact ⟨mapsTo_univ ..,fun _ a _ b e => Flow.prod_ext (Eq.trans a (Eq.symm b)) e,
    fun g _ => ⟨Flow.inr GalQ g,rfl,rfl⟩⟩

end ReturnComparison.Gaussian
