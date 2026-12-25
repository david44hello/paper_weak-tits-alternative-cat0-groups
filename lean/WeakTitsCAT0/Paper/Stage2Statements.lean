-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Stage2Defs

import WeakTitsCAT0.Proofs.MainTheorems

/-!
# Formalized Statements for Theorems 1.4, 1.1, and 1.2 (Sections 2, 4, and 5)

Theorem numbers follow version 1 of *The weak Tits alternative for CAT(0) groups*.
The statements of `proposition_6_1`, `theorem_1_3`, and `theorem_1_5` reside in
`WeakTitsCAT0.Paper.Statements`.
-/

@[expose] public section

namespace WeakTitsCAT0

universe u

/-- Theorem 1.4 (Boundary alternative without discreteness): Let `G` act cocompactly by
isometries on an unbounded proper CAT(0) space `X` with basepoint `o`, without global boundary
fixed points and without rank-one isometries. Assuming `BoundaryPublishedInputs` and the
Section 2.4 non-discrete adaptation core `CLS26NonDiscreteCore`, the Tits boundary `∂_T X` is
a nontrivial spherical join or a thick irreducible spherical building of dimension `≥ 1`. -/
theorem theorem_1_4 {X : Type u} [MetricSpace X] [ProperSpace X] (o : X)
    (hcat : IsCAT0 X) (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    {G : Type u} [Group G] [MulAction G X]
    (hcoc : IsCocompactAction G X)
    (hnofix : ¬ FixesBoundaryPoint G o)
    (hnorank1 : ¬ ∃ g : G, IsRankOneIsometry X g)
    (hpub : BoundaryPublishedInputs.{u})
    (hcls : CLS26NonDiscreteCore.{u}) :
    IsNontrivialSphericalJoin (GeodesicRay o) titsAngle ∨
      IsThickIrreducibleSphericalBuilding (GeodesicRay o) titsAngle :=
  Stage2.theorem_1_4_proof o hcat hunb hcoc hnofix hnorank1 hpub hcls

/-- Theorem 1.1 (Weak Tits alternative for CAT(0) groups): Every group `Γ` acting geometrically
on a nonempty proper CAT(0) space `X` is either virtually abelian or contains a nonabelian free
subgroup `F₂`, conditional on the declared external inputs `BoundaryPublishedInputs`,
`Section4PublishedInputs`, `CLS26NonDiscreteCore` (§2.4), and `SphericalBuildingWeylTheory`. -/
theorem theorem_1_1 {Γ X : Type u} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (hcls : CLS26NonDiscreteCore.{u})
    (hB : ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y →
      SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    IsVirtuallyAbelian Γ ∨ ContainsFreeSubgroup2 Γ :=
  Stage2.theorem_1_1_proof hact hpub2 hpub4 hcls hB

/-- Theorem 1.1 (Irreducible minimal specialization directly from printed discrete `[CLS26b, Theorem 1]`):
for any geometric minimal action on an irreducible proper CAT(0) space `X`, `Γ` is virtually
abelian or contains `F₂`, conditional on `BoundaryPublishedInputs`, `Section4PublishedInputs`,
`CLS26bTheorem1Discrete X o`, and `SphericalBuildingWeylTheory` (without assuming any Section 2.4
non-discrete adaptation `CLS26NonDiscreteCore` or any extra boundary-fixed-point hypothesis). -/
theorem theorem_1_1_irreducible {Γ X : Type u} [Group Γ] [MetricSpace X] [ProperSpace X]
    (o : X) [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hirr : IsIrreducibleMetric X)
    (hmin : IsMinimalAction Γ X)
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (hcls1 : CLS26bTheorem1Discrete X o)
    (hB : SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    IsVirtuallyAbelian Γ ∨ ContainsFreeSubgroup2 Γ :=
  Stage2.theorem_1_1_irreducible_proof o hact hirr hmin hpub2 hpub4 hcls1 hB

/-- Theorem 1.2 (Weak Tits alternative for cocompact subgroups of `Is(X)`): Let `G ≤ Is(X)` act
cocompactly on a nonempty proper CAT(0) space `X`. Conditional on `BoundaryPublishedInputs`,
`Section4PublishedInputs`, `TransverseSpaceInputs X`, `CLS26NonDiscreteCore`, and
`SphericalBuildingWeylTheory`, `G` contains a nonabelian free subgroup `F₂` or has amenable
closure in `Is(X)` (with the compact-open topology). -/
theorem theorem_1_2 {X : Type u} [MetricSpace X] [ProperSpace X] [Nonempty X]
    (hcat : IsCAT0 X) (G : Subgroup (X ≃ᵢ X))
    (hcoc : @IsCocompactAction G X _ _ (isometrySubgroupMulAction G))
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (htrans : TransverseSpaceInputs X)
    (hcls : CLS26NonDiscreteCore.{u})
    (hB : ∀ (Z : Type u) [MetricSpace Z] [ProperSpace Z] (o : Z), IsCAT0 Z →
      SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    ContainsFreeSubgroup2 G ∨ HasAmenableClosure G :=
  Stage2.theorem_1_2_proof hcat G hcoc hpub2 hpub4 htrans hcls hB

end WeakTitsCAT0
