import Gaussian.ThreeLines

/-! Under one independent packing the three lines become neutral
half-rank cuts, pairwise disjoint inside one coordinate. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}

omit [World L] in
theorem line_class (P : Class L) :
    P (horizontal L) ∧ P (vertical L) ∧ P (diagonal L) :=
  ⟨P.prod P.top P.bot,P.prod P.bot P.top,P.map P.top⟩

omit [World L] in
theorem packed_class (P : Class L) {Φ : L.Sub ((Unit ⊕ Unit) ⊕ Unit)} (p : P Φ)
    {X : Plane L} (x : P X) : P (pack Φ X) :=
  P.map (P.inf p (P.comap x))

theorem packed (L : Lin) [World L] (c : S.Countable) :
    ∃ U V W : L.Sub Unit, (Neutral U ∧ On Sᶜ U ∧ rk U = 1/2) ∧
      (Neutral V ∧ On Sᶜ V ∧ rk V = 1/2) ∧ (Neutral W ∧ On Sᶜ W ∧ rk W = 1/2) ∧
      U ⊓ V = ⊥ ∧ U ⊓ W = ⊥ ∧ V ⊓ W = ⊥ := by
  obtain ⟨Φ,p,b,h,a⟩ := exists_fresh_packing L (Unit ⊕ Unit) c
  have k {D : Plane L} (n : Neutral D) (m : On S D) (o : On Sᶜ D) (r : rk D = 1) :
      Neutral (pack Φ D) ∧ On Sᶜ (pack Φ D) ∧ rk (pack Φ D) = 1/2 := by
    refine ⟨packed_class Neutral ⟨b,h⟩ n,packed_class (On _) a o,?_⟩
    rw [p.rk_pack ⟨S,m,a⟩,r]
    norm_num [Nat.card_sum]
  obtain ⟨n,j,v⟩ := line_class (Neutral (L := L))
  obtain ⟨f,g,u⟩ := line_class (On (L := L) S)
  obtain ⟨f',g',u'⟩ := line_class (On (L := L) Sᶜ)
  refine ⟨_,_,_,k n f f' (by simp [horizontal]),k j g g' (by simp [vertical]),
    k v u u' (diagonal_rank L),?_⟩
  simp only [← p.packs.pack_inf,axes,first_diag,second_diag,p.packs.pack_bot,and_self]

end Cuts
end ReturnComparison.Gaussian
