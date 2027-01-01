import Gaussian.AbsoluteExact
import Gaussian.AlignedTransport
import GaussianModel.Foundations.Integers.AbsoluteGalois.Main

/-! An absolute cover after extension contains the image of ANY
original cover. No distinguished tower or preservation of slopes. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

def Contains (φ : Ext L Ω) (N : Cover Θ Z) (J : Cover (Θ.map φ.weak) Y) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → J.field (φ X)

theorem absolute_contains [HasCopies L]
    (c : IsAbsolute J) (N : Cover Θ Z) : Contains φ N J := by
  have g : IsGaloisExt (Θ.map φ.weak).field
      ((Θ.map φ.weak).field ⊔ N.field.image φ.toFieldEmbedding) :=
    (N.galExt.isGaloisExt.hasRoots (Integers.rich Θ.constants_le)
      (φ.toFieldEmbedding.toPartialFieldEmb N.field) fun _ _ _ => theta_mem).isGaloisExt
      (Integers.hasPackings (Θ.map φ.weak).constants_le)
  unfold IsAbsolute at c
  intro ι _ X m
  apply c.le g
  exact SubField.sup_right ⟨X,m,rfl⟩

end Independent

end ReturnComparison.Gaussian
