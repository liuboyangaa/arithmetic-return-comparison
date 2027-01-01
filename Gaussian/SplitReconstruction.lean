import Gaussian.GeometricSplit

/-! Recovery of every split stabilizer and the unique compatible mark,
from the upstream conductor setting and geometric decomposition. -/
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

def Carries (γ : Z →ₜ* GalQ) (H : Subgroup Z) (p : Nat.Primes) (v : AlgebraicPrime) : Prop :=
  v.p = p ∧ ∃ hp : v.p.Prime, along γ H p = localGroup v hp ∧
    H.map (motion γ) = (localGroup v hp).map (scale GalQ (Real.log p))

theorem carries_unique {H : Subgroup Z} {w : AlgebraicPrime}
    (m : Carries γ H p v) (l : Carries γ H p w) : v = w := by
  obtain ⟨e,h,a,_⟩ := m
  obtain ⟨f,k,b,_⟩ := l
  have z := frob_slice h 1
  have q := z
  rw [← a, b] at q
  exact marks_unique one_pos ⟨e,h,z⟩ ⟨f,k,q⟩

theorem split_select [Zeros.Riemann] (data : Setting E κ S γ)
    (s : Splits κ D μ) (p : Nat.Primes) (n : 0 < j)
    {g : GalQ} (h : g ∈ slice (along γ (D p) p) j) : Somewhere p j g := by
  obtain ⟨u,m,e,rfl⟩ := along_iff.mp h
  obtain ⟨x,k⟩ := split_support s p n m (by simpa using e)
  have b := AlgebraicPrime.base_p (.inr p.property)
  have q : (AlgebraicPrime.base p).p.Prime := by rw [b]; exact p.property
  rw [← b] at k
  obtain ⟨w,f,t,r⟩ := support_somewhere data q n k
  refine ⟨(γ x)⁻¹ • w,f.trans b,t,?_⟩
  simpa [mul_assoc] using local_conj t r (γ x)⁻¹

theorem split_reconstruction (data : Setting E κ S γ) (sur : Function.Surjective γ)
    (s : Splits κ D μ) (p : Nat.Primes) : ∃! v, Carries γ (D p) p v := by
  have := Zeros.riemann Main.riemann
  have l := split_length s p
  let M := marked γ sur (D p) (s.closed _) _ l.mem l.dvd
  obtain ⟨w,e,sel⟩ := select_from_positive (D := along γ (D p) p) M.first_label
    (fun _ n _ h => split_select data s p n h)
  have hp : w.p.Prime := by rw [e]; exact p.property
  have eq : along γ (D p) p = localGroup w hp := by
    refine from_setting data hp _ M.first_label sel M.compact_slice fun j n => ?_
    rw [e]
    exact split_carry sur s p n
  have c : Carries γ (D p) p w := by
    refine ⟨e,hp,eq,?_⟩
    rw [← eq]
    exact (reassemble (motion γ) _ _ l.dvd).symm
  exact ⟨w,c,fun _ a => carries_unique a c⟩

end ReturnComparison.Gaussian
