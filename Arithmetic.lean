import Comparison
import Mathlib.Data.ZMod.Basic

/-! Reductions of the arithmetic inputs. The remaining field-theoretic
conditions concern a single finite extension and residue computations,
and contain no statement about the unknown return subgroup. -/

set_option autoImplicit false
namespace ReturnComparison
noncomputable section

theorem clock_order {a n : ℕ} (ha : 1 < a) (hn : 0 < n)
    (b : (ZMod (a^n - 1))ˣ) (hb : b.val = a) : orderOf b = n := by
  apply (orderOf_eq_iff hn).mpr
  constructor
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hb, ← Nat.cast_pow]
    have eq : a^n = a^n - 1 + 1 := (Nat.sub_add_cancel (Nat.one_lt_pow hn.ne' ha).le).symm
    conv_lhs => arg 1; rw [eq]
    simp
  · intro k hk pos eq
    have high : a^k * 2 ≤ a^n := by
      calc
        a^k * 2 ≤ a^k * a := Nat.mul_le_mul_left _ ha
        _ = a^(k+1) := (pow_succ _ _).symm
        _ ≤ a^n := Nat.pow_le_pow_right (by omega) hk
    have low := Nat.one_lt_pow pos.ne' ha
    have cast := congrArg Units.val eq
    rw [Units.val_pow_eq_pow_val, Units.val_one, hb, ← Nat.cast_pow] at cast
    have cong : a^k ≡ 1 [MOD a^n - 1] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using cast)
    exact low.ne (cong.eq_of_lt_of_lt (by omega) (by omega)).symm

theorem clock_period {p j n : ℕ} (hp : 1 < p) (hj : 0 < j) (hn : 0 < n)
    (b : (ZMod ((p^j)^(2*n)-1))ˣ) (hb : b.val = (p : ZMod _)^j) :
    ∀ k : ℤ, b^k = 1 → (n : ℤ) ∣ k := by
  have h := clock_order (Nat.one_lt_pow hj.ne' hp) (show 0 < 2*n by omega) b
    (by simpa using hb)
  intro k hk
  apply dvd_trans _ (orderOf_dvd_iff_zpow_eq_one.mpr hk)
  rw [h]
  exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)

variable {G W : Type} [Group G] {S : W → Returns G} {w v : W} {j : ℕ}

/-- A is the group of algebraic numbers that are units at every prime over p.
R is a common algebraic closure of the residue field, in multiplicative units.
The reduction maps need not be compatible between different prolongations. -/
structure ResidueInput (S : W → Returns G) (w v : W) (j : ℕ) where
  Q : Type
  [finite : Finite Q]
  [group : Group Q]
  restriction : G →* Q
  A : Type
  [units : CommGroup A]
  act : G →* (A ≃* A)
  R : Type
  [resUnits : CommGroup R]
  red : W → (A →* R)
  ell : ℕ
  k : ℕ
  root : A
  delta : A
  ne : delta ≠ 1
  torsion : delta^ell = 1
  fixPower : ∀ g ∈ restriction.ker, act g (root^ell) = root^ell
  fixMu : ∀ g ∈ restriction.ker, ∀ a : A, a^ell = 1 → act g a = a
  inject : ∀ u a b, a^ell = 1 → b^ell = 1 → red u a = red u b → a = b
  frob : ∀ u g, g ∈ slice (S u) ((Nat.card Q : ℤ)*j) →
    red u (act g root) = (red u root)^(ell*k+1)
  /-- The CRT input is evaluated on the base element, not its radical. -/
  left : (red w (root^ell))^k = red w delta
  right : (red v (root^ell))^k = 1
  residues : ∀ u, (red u (root^ell))^k = red u delta ∨ (red u (root^ell))^k = 1

attribute [instance] ResidueInput.finite ResidueInput.group ResidueInput.units ResidueInput.resUnits

namespace ResidueInput
variable (D : ResidueInput S w v j)

def chi (g : G) := D.act g D.root / D.root

theorem chi_torsion {g : G} (hg : g ∈ D.restriction.ker) : (D.chi g)^D.ell = 1 := by
  rw [chi, div_pow, ← map_pow, D.fixPower g hg, div_self']

theorem chi_mul {x y : G} (hx : x ∈ D.restriction.ker) (hy : y ∈ D.restriction.ker) :
    D.chi (x*y) = D.chi x * D.chi y := by
  have e := D.fixMu x hx (D.chi y) (D.chi_torsion hy)
  rw [chi, map_div] at e
  rw [chi, chi, chi, map_mul, ← e]
  change D.act x (D.act y D.root) / D.root =
    D.act x D.root / D.root * (D.act x (D.act y D.root) / D.act x D.root)
  rw [mul_comm, div_mul_div_cancel]

theorem chi_at (u : W) (b : D.A) (hb : b^D.ell = 1)
    (e : (D.red u (D.root^D.ell))^D.k = D.red u b)
    (g : G) (s : g ∈ slice (S u) ((Nat.card D.Q : ℤ)*j)) (hg : g ∈ D.restriction.ker) :
    D.chi g = b := by
  apply D.inject u _ _ (D.chi_torsion hg) hb
  rw [chi, map_div, D.frob u g s, pow_succ, mul_div_cancel_right, pow_mul, ← map_pow, e]

def marker : Marker S w v j where
  r := Nat.card D.Q
  pos := Nat.card_pos
  C := D.A
  read := D.chi
  d := D.delta
  ne := D.ne
  N := D.restriction.ker
  power_mem g := by rw [MonoidHom.mem_ker, map_pow]; exact pow_card_eq_one'
  mul := D.chi_mul
  atLeft := D.chi_at w _ D.torsion D.left
  atRight := D.chi_at v 1 (one_pow _) (D.right.trans (map_one _).symm)
  binary u := (D.residues u).imp (D.chi_at u _ D.torsion)
    (fun e => D.chi_at u 1 (one_pow _) (e.trans (map_one _).symm))

end ResidueInput
end
end ReturnComparison
