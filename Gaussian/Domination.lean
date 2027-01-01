import Gaussian.TrueCover
import GaussianModel.LanglandsGroup.Group.ExtensionInvariance
import GaussianModel.LanglandsGroup.CountableCovers.Main
import GaussianModel.FiniteCovers.Assembly.GroundField
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.BaseField
import GaussianModel.Foundations.Motives.Readings.Splitting.Main

/-! An absolute presentation for the *given* projection, obtained by
enlarging the environment, preserving the group and its Galois marking,
then taking an absolute cover. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (HasReadings ChargedBitReadingsExist Onto)

variable {L : Lin} [World L] [Integers.Large L] [HasReadings L]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {γ : Z →ₜ* GalQ}

theorem ascend (k : CoversGal N γ) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L')
      (M : Cover (Θ.map φ.weak) Z) (D : PrimeDivisors L' Nat.Primes),
      Enlarges N φ M ∧ Integers.Large L' ∧ HasReadings L' ∧ Saturated L' ∧
      Spread (Θ.map φ.weak) D ∧ CoversGal M γ := by
  obtain ⟨L', _, _, _, φ, D, keeps, h, sat, spr⟩ :=
    SteinbergRankThree.Full.exists_spread_keeps Θ Integers.Large.swaps
  have read : HasReadings L' := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm
    φ.neutral_iff.2 (inferInstance : HasReadings L)
  obtain ⟨M, e⟩ := exists_enlarges N keeps.slopes
  refine ⟨L', _, _, _, φ, M, D, e, h, read, sat, spr, ?_⟩
  intro U o
  filter_upwards [k U o] with p t z m
  exact t _ (e.isFrobenius m)

theorem absolute_above (k : CoversGal N γ) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (Y : Flow)
      (q : Onto Y Z) (T : Integers.Theta L') (F : Motives.Frobenii T.primes)
      (E : SlidingFunctions.Extension T F Y),
      Saturated L' ∧ Spread T T.primes ∧ SlidingFunctions.Ground T F ∧
      IsAbsolute E.toCover ∧ E.galois = γ.comp q.hom := by
  obtain ⟨L', _, _, _, φ, M, D, _, _, _, sat, s, h⟩ := ascend k
  obtain ⟨M₀, r, t⟩ := true_cover h
  obtain ⟨T, F, same, spread, ground, ext⟩ := FiniteCoverTheory.Join.exists_spread_ground s t
  obtain ⟨Y, K, ab⟩ := CountablyMany.exists_absolute (Θ.map φ.weak)
  obtain ⟨q, e⟩ := exists_restricts K M (ab.le M)
  have both := e.trans r (b := (coverQuotient h).comp q) (fun _ => rfl)
  obtain ⟨E, eq, gal⟩ := ext K both
  refine ⟨L', _, _, _, Y, q, T, F, E, sat, spread, ground, ?_, gal⟩
  rw [eq]
  unfold IsAbsolute
  rw [same.field]
  exact ab

end ReturnComparison.Gaussian
