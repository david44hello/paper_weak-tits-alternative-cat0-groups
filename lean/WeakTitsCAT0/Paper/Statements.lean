-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Defs

import WeakTitsCAT0.Proofs.BuildingTitsAlt
import WeakTitsCAT0.Proofs.DriftConcentration
import WeakTitsCAT0.Proofs.VolumeAndLaw

/-!
# Main Formalized Statements (Proposition 6.1, Theorem 1.3, and Theorem 1.5)

Theorem numbers follow version 1 of *The weak Tits alternative for CAT(0) groups*.
-/

@[expose] public section

namespace WeakTitsCAT0

/-- Proposition 6.1: Let `G` act by isometries on a CAT(0) space `X` with base point `o`,
and let `μ` be a finitely supported symmetric probability distribution on `G` whose random
walk drift `ℓ = lim_{n → ∞} (1/n) 𝔼[d(o, w_n • o)]` is strictly positive (`0 < ℓ`).
Then for every `N : ℕ`, there exist `a, b : G` such that no nontrivial reduced word of
length at most `N` in `a^{±1}, b^{±1}` fixes `o`. -/
theorem proposition_6_1 {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) (μ : FinSuppProb G) (hsym : μ.IsSymmetric)
    (ℓ : ℝ) (hℓ_pos : 0 < ℓ)
    (hℓ : Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ))
      Filter.atTop (nhds ℓ)) :
    ∀ N : ℕ, ∃ a b : G, ∀ w : FreeGroup (Fin 2), w ≠ 1 → FreeGroup.norm w ≤ N →
      (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b) w) • o ≠ o :=
  proposition_6_1_proof hcat hiso o μ hsym ℓ hℓ_pos hℓ

/-- Theorem 1.3: Let `Γ` act geometrically on a nonempty proper CAT(0) space `X`, and assume
the cited external input of Adams–Ballmann (1998, Cor. B) / Caprace (2009, Cor. 1.3) that
every amenable subgroup of `Γ` is virtually abelian. For every subgroup `H ≤ Γ`:
(1) If `H` is not virtually abelian, then for every `N : ℕ`, there exist `a, b : H` such that
no nontrivial reduced word of length at most `N` in `a^{±1}, b^{±1}` represents `1`.
(2) In particular, if `H` satisfies a nontrivial group law, then `H` is virtually abelian. -/
theorem theorem_1_3 {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hAB : AdamsBallmannCaprace Γ X hact) (H : Subgroup Γ) :
    (¬ IsVirtuallyAbelian H →
      ∀ N : ℕ, ∃ a b : H, ∀ w : FreeGroup (Fin 2), w ≠ 1 → FreeGroup.norm w ≤ N →
        FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b) w ≠ 1) ∧
    (SatisfiesNontrivialLaw H → IsVirtuallyAbelian H) :=
  theorem_1_3_proof hact hAB H

/-- Theorem 1.5: Let `X` be a proper CAT(0) space with base point `o` whose Tits boundary
`(∂X, ∠_T)` is a thick spherical building (in the metric sense of Kleiner–Leeb §3.2), and let
`G` be a group acting by isometries on `X` whose limit set is all of `∂X`. Assume the cited
classical building theory (`SphericalBuildingWeylTheory`: AB08 Ch. 5, KL97 §3.2 & Prop. 3.7.1 /
Cor. 3.7.4, CM15 Lems. 2.10 & 3.1). Then `G` fixes a point of `∂X` or contains a nonabelian
free subgroup. -/
theorem theorem_1_5 {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) (hbuild : IsThickSphericalBuilding (GeodesicRay o) titsAngle)
    (hlim : HasFullLimitSet G o)
    (hB : SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    FixesBoundaryPoint G o ∨ ContainsFreeSubgroup2 G :=
  Building.theorem_1_5_proof hcat hiso o hbuild hlim hB

end WeakTitsCAT0
