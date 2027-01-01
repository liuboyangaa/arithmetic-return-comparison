import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.AbelianPart
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterFactorisation
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliser
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Corestriction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.FlatSubgroup
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Isogeny
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Pieces
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ProjectiveLifting
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CanonicalRelation
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CharacterOperations
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ClosureOfPowers
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ConjugacyClasses
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Constancy
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CorrespondingCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CyclicCase
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ExtensionByZero
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.GoursatLemma
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.LieGroupCase
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.LieQuotients
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModuloCentre
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.NormalSubgroups
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.NormaliserCosets
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SeparatingCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.UltrafilterLimit
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnPinning
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.CliffordSchur
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ComponentElements
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.GantmacherDeSiebenthal
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.MaximalTori
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.McMullen
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.RigidElement
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRootOrbit
import Gaussian.OpenGroupInputs

/-! Compact character theory, through isogeny, assembled entirely
from the pinned group-theoretic results. These are independent of
the arithmetic inputs of the two models. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

theorem pair_theory : St_pair := s_pair s_char
theorem classes_theory : St_classes := s_classes pair_theory
theorem match_theory : St_match := s_match (s_fin s_char)
theorem strong_theory : St_strong := by
  have c := s_const pair_theory
  exact s_strong classes_theory c (s_twin s_ops pair_theory c s_small)

theorem limit_theory : St_limit := by
  have p := s_pin s_simple s_indep s_roots
  have t := s_top s_words
  have x := enough_highest_weights t (s_ext s_char s_wt)
  have a := s_act s_wt s_indep s_words s_roots t x inner_theory
  have c := s_cliff s_char
  have l := s_full s_char
  have m := mcMullen_theorem_of_lie_theory s_char pair_theory classes_theory s_wt
    s_indep s_words p t x (s_tori pair_theory classes_theory s_mono)
  have f := s_twist inner_theory a (s_orbit s_wt s_words t x a c)
  have r := s_rig s_wt s_mono s_roots p t
    (gantmacher_de_siebenthal_by_hunt_of_roots s_roots) a f
  have y := s_cyclic inner_theory c r l (s_coset s_char c l)
  exact s_limit l (s_lie m y) (s_quot s_small)

theorem same_theory : St_same :=
  s_same s_char match_theory classes_theory strong_theory limit_theory
    (s_adjoint (s_full s_char) limit_theory) rigid_theory

theorem isogeny_theory : St_isog := by
  have a := s_s (s_cliff s_char)
  have k := s_cut (s_dual s_char) (s_piece a) s_cor
  exact s_isog s_char rigid_theory centres a k s_iso cocycle_theory (s_abel centres) flat_theory

end OpenGroups

end ReturnComparison.Gaussian
