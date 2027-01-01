import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CentralCharactersOfFactor
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Centre
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.InvariantCentralCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.LocallyTrivialCocycles
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.PontryaginDuality
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.TateCharacter
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Rigidity
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SmallSubgroups
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ActionOnSimpleRoots
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.CartanHighestWeightTheorem
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.DynkinAutomorphisms
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.EnoughHighestWeights
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.ExteriorPowers
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.InnerAutomorphisms
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.LinearIndependence
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.OuterAutomorphisms
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Pinnings
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Roots
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleFactors
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRoots
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.StableRepresentation
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.TopWeight
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.TopologicalGenerators
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Weights
import AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Words

/-! Assemble only the compact-group rigidity and central character
results needed here. There is no comparison of Langlands models among
the inputs to these results. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

theorem inner_theory : St_inner :=
  s_inner s_mono s_roots (s_pin s_simple s_indep s_roots)

theorem rigid_theory : St_rigid := s_rigid s_char inner_theory

theorem centres : St_centre := s_centre s_char s_small

theorem cocycle_theory : LocallyTrivialCocycleTrivial :=
  locallyTrivialCocycleTrivial_of_dual (s_dual s_char)

theorem flat_theory : St_flat := by
  have t := s_top s_words
  have e := s_ext s_char s_wt
  have p := s_pin s_simple s_indep s_roots
  have h := s_chamber s_indep s_roots e inner_theory
  have s := s_six s_roots p t inner_theory h s_tree
  have d := s_dual s_char
  have k := s_stable s_roots p t (enough_highest_weights t e) inner_theory d h
    (s_cartan s_words t)
  exact s_flat centres (s_real s_char centres k (s_tate d centres)) (s_factor centres s)

end OpenGroups

end ReturnComparison.Gaussian
