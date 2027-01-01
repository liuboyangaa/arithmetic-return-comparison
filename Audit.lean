import Comparison
import Arithmetic
import Covers
import TraceBridge
import ClassMass
import Marking
import Rigidity
import Global
import Obstructions
import Windows
import Profiles
import Slopes
import Spectral
import Disjoint
import Anchored

/-! Dependency audit for every theorem in this package. -/

#print axioms ReturnComparison.separate_compact
#print axioms ReturnComparison.Clock.probe_open
#print axioms ReturnComparison.Clock.detect
#print axioms ReturnComparison.compact_saturation
#print axioms ReturnComparison.TraceData.flip
#print axioms ReturnComparison.TraceData.recover
#print axioms ReturnComparison.no_proper_conjugate_cover
#print axioms ReturnComparison.slice_mul
#print axioms ReturnComparison.slice_inv
#print axioms ReturnComparison.slice_pow
#print axioms ReturnComparison.first_zpow
#print axioms ReturnComparison.same_degree
#print axioms ReturnComparison.from_inertia
#print axioms ReturnComparison.generated
#print axioms ReturnComparison.first_suffices
#print axioms ReturnComparison.unique_place
#print axioms ReturnComparison.same_place
#print axioms ReturnComparison.inertia_at_level
#print axioms ReturnComparison.reconstruct
#print axioms ReturnComparison.same_fibres
#print axioms ReturnComparison.kernel_orbit
#print axioms ReturnComparison.reduce_orbit
#print axioms ReturnComparison.compare_orbits
#print axioms ReturnComparison.equivariance
#print axioms ReturnComparison.scale_injective
#print axioms ReturnComparison.read_slice
#print axioms ReturnComparison.reassemble
#print axioms ReturnComparison.Marked.compact_slice
#print axioms ReturnComparison.Marked.first_label
#print axioms ReturnComparison.marked_comparison
#print axioms ReturnComparison.scale_frobenius
#print axioms ReturnComparison.clock_order
#print axioms ReturnComparison.clock_period
#print axioms ReturnComparison.ResidueInput.chi_torsion
#print axioms ReturnComparison.ResidueInput.chi_mul
#print axioms ReturnComparison.ResidueInput.chi_at
#print axioms ReturnComparison.arrow_comp
#print axioms ReturnComparison.arrow_inverse
#print axioms ReturnComparison.arrow_natural
#print axioms ReturnComparison.arrow_prod
#print axioms ReturnComparison.common_label
#print axioms ReturnComparison.hits_iff_fixed
#print axioms ReturnComparison.first_translate
#print axioms ReturnComparison.branch_eq
#print axioms ReturnComparison.moves_iff
#print axioms ReturnComparison.branch_respects
#print axioms ReturnComparison.step_independent
#print axioms ReturnComparison.step_mul
#print axioms ReturnComparison.step_natural
#print axioms ReturnComparison.hit_iff_return
#print axioms ReturnComparison.support_const
#print axioms ReturnComparison.hits_saturated
#print axioms ReturnComparison.positive_trace
#print axioms ReturnComparison.SliceInput.toTrace
#print axioms ReturnComparison.measured_comparison
#print axioms ReturnComparison.same_probe_action
#print axioms ReturnComparison.probe_count_eq
#print axioms ReturnComparison.probe_count_zero
#print axioms ReturnComparison.probe_formula
#print axioms ReturnComparison.class_mass
#print axioms ReturnComparison.fixed_mark
#print axioms ReturnComparison.weakMark_twist
#print axioms ReturnComparison.separates_weak
#print axioms ReturnComparison.weakMark_iff
#print axioms ReturnComparison.BranchMap.one_point
#print axioms ReturnComparison.common_probe
#print axioms ReturnComparison.BranchMap.global_element
#print axioms ReturnComparison.same_branches
#print axioms ReturnComparison.BranchMap.same_map
#print axioms ReturnComparison.BranchMap.carries
#print axioms ReturnComparison.BranchMap.classify
#print axioms ReturnComparison.inertia_antichain
#print axioms ReturnComparison.carries_place
#print axioms ReturnComparison.movePlace_realizes
#print axioms ReturnComparison.transport_step
#print axioms ReturnComparison.transport_bijective
#print axioms ReturnComparison.branch_rigidity
#print axioms ReturnComparison.branch_parametrization
#print axioms ReturnComparison.independent_mark_test
#print axioms ReturnComparison.finite_branch_witness
#print axioms ReturnComparison.square_criterion
#print axioms ReturnComparison.forced_by_step
#print axioms ReturnComparison.common_observation
#print axioms ReturnComparison.finite_power
#print axioms ReturnComparison.no_branch_map
#print axioms ReturnComparison.discrete_descent
#print axioms ReturnComparison.flat_vanishes
#print axioms ReturnComparison.trivial_quotient
#print axioms ReturnComparison.lift_isogeny
#print axioms ReturnComparison.joint_test
#print axioms ReturnComparison.simultaneous_conjugacy
#print axioms ReturnComparison.LocalExample.actions
#print axioms ReturnComparison.LocalExample.separate
#print axioms ReturnComparison.LocalExample.no_joint
#print axioms ReturnComparison.invisible_factor
#print axioms ReturnComparison.hidden_isotropy
#print axioms ReturnComparison.interval_formula
#print axioms ReturnComparison.neutral_capacity
#print axioms ReturnComparison.raw_nonnegative
#print axioms ReturnComparison.positive_twist_obstruction
#print axioms ReturnComparison.raw_tensor_obstruction
#print axioms ReturnComparison.raw_tensor_no_map
#print axioms ReturnComparison.independent_product
#print axioms ReturnComparison.joint_rank
#print axioms ReturnComparison.order_recovery
#print axioms ReturnComparison.recover_cost
#print axioms ReturnComparison.wide_distance
#print axioms ReturnComparison.mass_strict
#print axioms ReturnComparison.mass_l1
#print axioms ReturnComparison.profileIso_apply
#print axioms ReturnComparison.profileIso_unique
#print axioms ReturnComparison.profileIso_comp
#print axioms ReturnComparison.profileIso_rank
#print axioms ReturnComparison.profileIso_meet
#print axioms ReturnComparison.cylinder_shift
#print axioms ReturnComparison.cylinder_reverse
#print axioms ReturnComparison.cylinder_refine
#print axioms ReturnComparison.cylinder_join
#print axioms ReturnComparison.isolate
#print axioms ReturnComparison.atomic_defect
#print axioms ReturnComparison.local_mass
#print axioms ReturnComparison.all_widths
#print axioms ReturnComparison.linear_formula
#print axioms ReturnComparison.eventually_linear
#print axioms ReturnComparison.nonnegative_widths
#print axioms ReturnComparison.missing_negative
#print axioms ReturnComparison.waveMean_bound
#print axioms ReturnComparison.waveMean_zero
#print axioms ReturnComparison.atomic_limit
#print axioms ReturnComparison.spectral_atom
#print axioms ReturnComparison.spectral_comparison
#print axioms ReturnComparison.cost_comparison
#print axioms ReturnComparison.prior_cancels
#print axioms ReturnComparison.match_waves
#print axioms ReturnComparison.regular_and_cost
#print axioms ReturnComparison.modification_pairing
#print axioms ReturnComparison.norm_transpose
#print axioms ReturnComparison.TwoPlaces.root_near
#print axioms ReturnComparison.TwoPlaces.separated
#print axioms ReturnComparison.TwoPlaces.all_roots_fixed
#print axioms ReturnComparison.TwoPlaces.fixed_separator
#print axioms ReturnComparison.TwoPlaces.fixed_parameters
#print axioms ReturnComparison.TwoPlaces.perturb
#print axioms ReturnComparison.TwoPlaces.disjoint
#print axioms ReturnComparison.TwoPlaces.normalized
#print axioms ReturnComparison.cofinal_full_level
#print axioms ReturnComparison.recover_selected
#print axioms ReturnComparison.selected_comparison
