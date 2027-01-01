import Gaussian.Decomposition

/-! The mark is an intrinsic connected component. On the orbit modulo
the kernel of the motion, that same component is the closure of every
one of its real time trajectories. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set Topology MulAction

variable {v w : AlgebraicPrime} (hp : v.p.Prime)

abbrev periodGroup := (localGroup v hp).map (scale GalQ (Real.log v.p))
abbrev ReturnOrbit := Motion GalQ ⧸ periodGroup hp

def trajectoryMark (x : ReturnOrbit hp) : AlgebraicPrime := x.out.2 • v

theorem trajectoryMark_mk (a : Motion GalQ) :
    trajectoryMark hp (↑a) = a.2 • v := by
  let x := (↑a : ReturnOrbit hp)
  have e : (↑x.out : ReturnOrbit hp) = ↑a := Quotient.out_eq x
  obtain ⟨⟨n,g⟩,m,h⟩ := QuotientGroup.eq.mp e
  have q : g = x.out.2⁻¹ * a.2 := congrArg Prod.snd h
  change x.out.2 • v = a.2 • v
  exact ((inv_smul_eq_iff.mp (by
    rw [← mul_smul,← q]; exact local_fixed hp (j := n.toAdd) m)) : a.2 • v = x.out.2 • v).symm

theorem mark_clopen {P : AlgebraicPrime → Prop} (l : AlgebraicPrime.LocConst P) :
    IsClopen {x : ReturnOrbit hp | P (trajectoryMark hp x)} := by
  have q := QuotientGroup.isQuotientMap_mk (periodGroup hp)
  have e : (fun a : Motion GalQ => (↑a : ReturnOrbit hp)) ⁻¹'
      {x | P (trajectoryMark hp x)} = Prod.snd ⁻¹' {g : GalQ | P (g • v)} := by
    ext a
    simp [trajectoryMark_mk]
  have c : IsClopen {g : GalQ | P (g • v)} :=
    by simpa using (l.isLocallyConstant v).isClopen_fiber True
  exact ⟨q.isClosed_preimage.mp (e.symm ▸ (c.preimage continuous_snd).1),
    q.isOpen_preimage.mp (e.symm ▸ (c.preimage continuous_snd).2)⟩

theorem component_mark {x y : ReturnOrbit hp} (m : y ∈ connectedComponent x) :
    trajectoryMark hp x = trajectoryMark hp y := by
  have p (z : ReturnOrbit hp) : (trajectoryMark hp z).p = v.p := rfl
  apply AlgebraicPrime.ext ((p x).trans (p y).symm)
  apply AbsoluteValue.ext
  intro b
  exact (mark_clopen hp ((AlgebraicPrime.locConst_abs b).map
    (fun a => (trajectoryMark hp x).abs b = a))).connectedComponent_subset (x := x) rfl m

def timeTrajectory (x : ReturnOrbit hp) : Set (ReturnOrbit hp) :=
  range fun t : ℝ => ((Multiplicative.ofAdd t,(1 : GalQ)) : Motion GalQ) • x

theorem time_connected (x : ReturnOrbit hp) :
    closure (timeTrajectory hp x) ⊆ connectedComponent x := by
  have c : Continuous (fun t : ℝ =>
        ((Multiplicative.ofAdd t,(1 : GalQ)) : Motion GalQ) • x) :=
    by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
      exact QuotientGroup.continuous_mk.comp
        ((continuous_ofAdd.prodMk continuous_const).mul_const a)
  exact (isConnected_range c).closure.subset_connectedComponent
    (subset_closure ⟨0,one_smul (Motion GalQ) x⟩)

theorem time_dense {x y : ReturnOrbit hp}
    (e : trajectoryMark hp x = trajectoryMark hp y) : y ∈ closure (timeTrajectory hp x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  rw [trajectoryMark_mk,trajectoryMark_mk] at e
  let f (g : GalQ) := (↑((b.1,a.2*g) : Motion GalQ) : ReturnOrbit hp)
  have cf : Continuous f := QuotientGroup.continuous_mk.comp
    (continuous_const.prodMk (continuous_const_mul _))
  have m : a.2⁻¹ * b.2 ∈ closure (⋃ n : ℕ, slice (localGroup v hp) n) := by
    rw [dense_return_labels,SetLike.mem_coe,mem_stabilizer_iff,mul_smul,
      inv_smul_eq_iff]
    exact e.symm
  have sub : f '' (⋃ n : ℕ, slice (localGroup v hp) n) ⊆ timeTrajectory hp (↑a) := by
    rintro _ ⟨g,h,rfl⟩
    obtain ⟨n,k⟩ := mem_iUnion.mp h
    let t := b.1.toAdd - a.1.toAdd - n * Real.log v.p
    refine ⟨t,QuotientGroup.eq.mpr ⟨(Multiplicative.ofAdd (n : ℤ),g),k,
      Prod.ext ?_ ?_⟩⟩
    · apply Multiplicative.toAdd.injective
      simp [scale,t]
      ring
    · simp [scale]
  have eq : f (a.2⁻¹ * b.2) = ↑b := by simp [f]
  exact eq ▸ closure_mono sub (image_closure_subset_closure_image cf
    (mem_image_of_mem f m))

theorem components_intrinsic (x : ReturnOrbit hp) :
    closure (timeTrajectory hp x) = connectedComponent x ∧
    connectedComponent x = {y | trajectoryMark hp x = trajectoryMark hp y} :=
  ⟨Subset.antisymm (time_connected hp x) (fun _ m => time_dense hp (component_mark hp m)),
    Subset.antisymm (fun _ m => component_mark hp m) fun _ e =>
      time_connected hp x (time_dense hp e)⟩

end ReturnComparison.Gaussian
