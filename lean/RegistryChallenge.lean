-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions for CAT(0) Groups, Amenability, Group Laws, and Random Walks

All definitions appearing in the compared theorem statements live in this single file
so that `RegistryChallenge.lean` and the proof library share identical elaborations.
-/

@[expose] public section

namespace WeakTitsCAT0

open scoped BoundedContinuousFunction

/-- A geodesic segment from `x` to `y` in a metric space `X`, parametrized proportionally
to arclength on `[0, 1]`. -/
def IsGeodesicSegment {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y

/-- A metric space `X` is CAT(0) if every pair of points is joined by a geodesic segment
and every geodesic triangle satisfies the Euclidean comparison inequality: for segments
`γ` from `x` to `y` and `η` from `x` to `z`, and `t, u ∈ [0, 1]`,
`d(γ(t), η(u))² ≤ (t² - t u) d(x, y)² + (u² - t u) d(x, z)² + t u d(y, z)²`. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment x y γ) ∧
  ∀ (x y z : X) (γ η : ℝ → X), IsGeodesicSegment x y γ → IsGeodesicSegment x z η →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      dist (γ t) (η u) ^ 2 ≤
        (t ^ 2 - t * u) * dist x y ^ 2 +
        (u ^ 2 - t * u) * dist x z ^ 2 + t * u * dist y z ^ 2

/-- A group `Γ` acts geometrically on a metric space `X` if `X` is a CAT(0) space and the action
is by isometries, properly discontinuous (for every compact `K`, `{g : Γ | g • K ∩ K ≠ ∅}`
is finite), and cocompact (there exists a compact `K` whose `Γ`-translates cover `X`).
Properness (`[ProperSpace X]`) and nonemptiness (`[Nonempty X]`) are supplied by callers
rather than bundled inside `IsGeometricAction`. -/
def IsGeometricAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop :=
  IsCAT0 X ∧
  (∀ g : Γ, Isometry (fun x : X => g • x)) ∧
  (∀ K : Set X, IsCompact K → {g : Γ | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, g • k = x

/-- A group `G` is virtually abelian if it contains a commutative subgroup of finite index. -/
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, (∀ x y : A, x * y = y * x) ∧ A.FiniteIndex

/-- Left translation of a bounded complex-valued function on a discrete group `G`. -/
noncomputable def leftTranslateDisc {G : Type*} [Group G] (g : G)
    (f : @BoundedContinuousFunction G ℂ ⊥ _) :
    @BoundedContinuousFunction G ℂ ⊥ _ :=
  letI : TopologicalSpace G := ⊥
  f.compContinuous ⟨fun x => g⁻¹ * x, continuous_bot⟩

/-- A discrete group `G` is amenable if there exists a positive normalized left-invariant
complex linear mean on bounded functions `G →ᵇ ℂ` (equipped with the discrete topology). -/
def IsAmenableGroup (G : Type*) [Group G] : Prop :=
  letI : TopologicalSpace G := ⊥
  ∃ m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ,
    m (BoundedContinuousFunction.const G 1) = 1 ∧
    (∀ f : G →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      0 ≤ (m f).re ∧ (m f).im = 0) ∧
    ∀ (g : G) (f : G →ᵇ ℂ), m (leftTranslateDisc g f) = m f

/-- External cited input (Adams–Ballmann 1998, Cor. B; Caprace 2009, Cor. 1.3):
every amenable subgroup of a group acting geometrically on a nonempty proper CAT(0) space
is virtually abelian. -/
def AdamsBallmannCaprace (Γ X : Type*) [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (_hact : IsGeometricAction Γ X) : Prop :=
  ∀ H : Subgroup Γ, IsAmenableGroup H → IsVirtuallyAbelian H

/-- A group `H` satisfies a nontrivial group law if there exist `n : ℕ` and a nontrivial word
`w : FreeGroup (Fin n)` (`w ≠ 1`) that every group homomorphism `FreeGroup (Fin n) →* H`
maps to `1`. -/
def SatisfiesNontrivialLaw (H : Type*) [Group H] : Prop :=
  ∃ (n : ℕ) (w : FreeGroup (Fin n)), w ≠ 1 ∧ ∀ φ : FreeGroup (Fin n) →* H, φ w = 1

/-- A finitely supported probability distribution on a group `G`, given by a finite carrier
`supp : Finset G` and weights `weight : G → ℝ` that are nonnegative, vanish outside `supp`,
and sum to `1`. -/
structure FinSuppProb (G : Type*) where
  supp : Finset G
  weight : G → ℝ
  nonneg : ∀ g, 0 ≤ weight g
  support_subset : ∀ g, g ∉ supp → weight g = 0
  sum_eq_one : ∑ g ∈ supp, weight g = 1

/-- A finitely supported probability distribution on a group `G` is symmetric if
`μ(g⁻¹) = μ(g)` for all `g : G`. -/
def FinSuppProb.IsSymmetric {G : Type*} [Group G] (μ : FinSuppProb G) : Prop :=
  ∀ g : G, μ.weight g⁻¹ = μ.weight g

/-- The product `v 0 * v 1 * ... * v (n - 1)` of an `n`-step path in `G`. -/
def walkProd {G : Type*} [Group G] {n : ℕ} (v : Fin n → G) : G :=
  (List.ofFn v).prod

/-- The product probability weight of an `n`-step path in `μ.supp`. -/
def pathWeight {G : Type*} (μ : FinSuppProb G) {n : ℕ} (v : Fin n → μ.supp) : ℝ :=
  ∏ i : Fin n, μ.weight (v i).1

/-- The expected displacement `𝔼[d(o, w_n • o)]` of the `n`-step random walk with step law `μ`. -/
noncomputable def walkExpectedDist {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) (o : X) (n : ℕ) : ℝ :=
  ∑ v : Fin n → μ.supp, pathWeight μ v * dist o ((walkProd (fun i => (v i).1)) • o)

/-! ### Visual Boundary, Cone Topology, Tits Angle, and Limit Sets (Section 3) -/

/-- A unit-speed geodesic ray in a metric space `X` starting at base point `o`. -/
@[ext]
structure GeodesicRay {X : Type*} [MetricSpace X] (o : X) where
  toFun : NNReal → X
  map_zero' : toFun 0 = o
  dist_eq : ∀ s t : NNReal, dist (toFun s) (toFun t) = |(s : ℝ) - (t : ℝ)|

instance {X : Type*} [MetricSpace X] {o : X} : CoeFun (GeodesicRay o) (fun _ => NNReal → X) where
  coe := GeodesicRay.toFun

/-- Every unit-speed geodesic ray is continuous (1-Lipschitz). -/
def GeodesicRay.toContinuousMap {X : Type*} [MetricSpace X] {o : X} (ξ : GeodesicRay o) :
    C(NNReal, X) :=
  ⟨ξ.toFun, (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [ξ.dist_eq, NNReal.coe_one, one_mul, NNReal.dist_eq]).continuous⟩

/-- The cone topology on the visual boundary `∂X` (identified with rays starting at `o`),
induced from the compact-open topology on `C(ℝ≥0, X)`. -/
instance {X : Type*} [MetricSpace X] {o : X} : TopologicalSpace (GeodesicRay o) :=
  TopologicalSpace.induced GeodesicRay.toContinuousMap inferInstance

/-- The Tits angle `∠_T(ξ, η) ∈ [0, π]` between two geodesic rays starting at `o` (for a CAT(0)
space, characterized by `2 sin(∠_T(ξ, η) / 2) = lim_{t → ∞} d(ξ(t), η(t)) / t = sup_{t > 0} d(ξ(t), η(t)) / t`;
defined here for any metric space). -/
noncomputable def titsAngle {X : Type*} [MetricSpace X] {o : X}
    (ξ η : GeodesicRay o) : ℝ :=
  2 * Real.arcsin (⨆ t : Set.Ioi (0 : ℝ),
    dist (ξ ⟨t.1, t.2.le⟩) (η ⟨t.1, t.2.le⟩) / (2 * t.1))

/-- A sequence `x : ℕ → X` converges to a visual boundary point `ξ ∈ ∂X` in `X ∪ ∂X` if
`d(o, x_n) → ∞` and for every `r ≥ 0`, the point at distance `r` on the geodesic segment from
`o` to `x_n` converges to `ξ(r)`. -/
def TendstoRay {X : Type*} [MetricSpace X] (o : X) (x : ℕ → X) (ξ : GeodesicRay o) : Prop :=
  Filter.Tendsto (fun n => dist o (x n)) Filter.atTop Filter.atTop ∧
  ∀ (r : NNReal) (γ : ℕ → ℝ → X), (∀ n, IsGeodesicSegment o (x n) (γ n)) →
    Filter.Tendsto (fun n => γ n (min 1 ((r : ℝ) / dist o (x n)))) Filter.atTop (nhds (ξ r))

/-- The limit set of a group `G` acting on `X` is all of `∂X`: every boundary ray is an
accumulation point of the orbit `G • o` in `X ∪ ∂X`. -/
def HasFullLimitSet (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) : Prop :=
  ∀ ξ : GeodesicRay o, ∃ g : ℕ → G, TendstoRay o (fun n => g n • o) ξ

/-- `G` fixes a point of the visual boundary `∂X`: there exists a ray `ξ` from `o` whose
`G`-translates stay at bounded distance from `ξ` (equivalently, `g • [ξ] = [ξ]` for all `g : G`). -/
def FixesBoundaryPoint (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) : Prop :=
  ∃ ξ : GeodesicRay o, ∀ g : G, ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (g • ξ t) ≤ C

/-- A group `G` contains a nonabelian free subgroup (equivalently, an embedded copy of `F₂`). -/
def ContainsFreeSubgroup2 (G : Type*) [Group G] : Prop :=
  ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f

/-! ### Thick Spherical Buildings via the Kleiner–Leeb §3.2 Atlas -/

/-- The unit sphere `S^{d-1} ⊂ ℝ^d`. -/
abbrev SphereVec (d : ℕ) := {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1}

/-- The spherical angle distance `arccos ⟪u, v⟫ ∈ [0, π]` on `S^{d-1}`. -/
noncomputable def sphereDist {d : ℕ} (u v : SphereVec d) : ℝ :=
  Real.arccos (inner ℝ u.1 v.1)

/-- Action of a linear isometry `w ∈ O(ℝ^d)` on the unit sphere `S^{d-1}`. -/
def applyOrth {d : ℕ} (w : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : SphereVec d) : SphereVec d :=
  ⟨w u.1, by simpa using u.2⟩

/-- An orthogonal reflection across the hyperplane orthogonal to a nonzero vector `α`. -/
def IsOrthoReflection {d : ℕ}
    (r : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ α : EuclideanSpace ℝ (Fin d), α ≠ 0 ∧
    ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α

/-- A nonzero normal vector to a reflecting hyperplane (wall) of a reflection group `W`. -/
def IsWallNormal {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d)) : Prop :=
  α ≠ 0 ∧ ∃ r ∈ W, ∀ v, r v = v - (2 * inner ℝ v α / ‖α‖ ^ 2) • α

/-- A finite reflection group `W ≤ O(ℝ^d)` without nonzero fixed vectors (excluding round-sphere
join factors, per Section 1 and Section 3 of the paper). -/
def IsFiniteReflectionGroup {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  Finite W ∧
  W = Subgroup.closure {r | r ∈ W ∧ IsOrthoReflection r} ∧
  ∀ v : EuclideanSpace ℝ (Fin d), (∀ w ∈ W, w v = v) → v = 0

/-- A regular unit vector on `S^{d-1}` lies on no reflecting hyperplane of `W`. -/
def IsRegularVec {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Prop :=
  ∀ α, IsWallNormal W α → inner ℝ v₀.1 α ≠ 0

/-- The closed model chamber (Weyl chamber on `S^{d-1}`) containing a regular vector `v₀`. -/
def modelChamber {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (v₀ : SphereVec d) : Set (SphereVec d) :=
  {u | ∀ α, IsWallNormal W α → 0 ≤ inner ℝ v₀.1 α → 0 ≤ inner ℝ u.1 α}

/-- A subset `K ⊆ S^{d-1}` is spherically convex if for every non-antipodal pair `u, v ∈ K`,
every normalized positive real convex combination of `u` and `v` lies in `K`. -/
def IsSphericallyConvex {d : ℕ} (K : Set (SphereVec d)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u.1 + v.1 ≠ 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : SphereVec d,
      (∃ c : ℝ, 0 < c ∧ w.1 = c • ((1 - t) • u.1 + t • v.1)) → w ∈ K

/-- The Kleiner–Leeb §3.2 atlas axioms for a thick spherical building `(Z, dZ)` (with ambient
metric triangle inequality on `dZ`, intended for a CAT(1) angular metric such as `titsAngle`)
modeled on `(S^{d-1}, W)`: nonempty atlas of isometric charts, `W`-invariance, coordinate changes
in `W` with spherically convex overlaps, every two points in a common apartment, thickness (every
panel lies in at least three distinct chambers; in dimension 0, at least three points), and the
ambient triangle inequality on `dZ`. -/
def IsKleinerLeebThickAtlas {Z : Type*} (dZ : Z → Z → ℝ) {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)) : Prop :=
  1 ≤ d ∧
  IsFiniteReflectionGroup W ∧
  A.Nonempty ∧
  (∀ ι ∈ A, ∀ u v : SphereVec d, dZ (ι u) (ι v) = sphereDist u v) ∧
  (∀ ι ∈ A, ∀ w ∈ W, (fun u => ι (applyOrth w u)) ∈ A) ∧
  (∀ ι₁ ∈ A, ∀ ι₂ ∈ A,
    IsSphericallyConvex (ι₁ ⁻¹' Set.range ι₂) ∧
    ∃ w ∈ W, ∀ u : SphereVec d, ι₁ u ∈ Set.range ι₂ → ι₂ (applyOrth w u) = ι₁ u) ∧
  (∀ x y : Z, ∃ ι ∈ A, x ∈ Set.range ι ∧ y ∈ Set.range ι) ∧
  (∀ ι ∈ A, ∀ v₀ : SphereVec d, IsRegularVec W v₀ →
    ∀ α, IsWallNormal W α →
      let Δ := modelChamber W v₀
      let P := Δ ∩ {u : SphereVec d | inner ℝ u.1 α = 0}
      ((∀ β, IsWallNormal W β → (∀ u ∈ P, inner ℝ u.1 β = 0) → ∃ c : ℝ, β = c • α) ∨ d = 1) →
      ∃ ι₁ ∈ A, ∃ ι₂ ∈ A, ∃ ι₃ ∈ A,
        ι '' P ⊆ ι₁ '' Δ ∧ ι '' P ⊆ ι₂ '' Δ ∧ ι '' P ⊆ ι₃ '' Δ ∧
        ι₁ '' Δ ≠ ι₂ '' Δ ∧ ι₁ '' Δ ≠ ι₃ '' Δ ∧ ι₂ '' Δ ≠ ι₃ '' Δ) ∧
  (∀ x y z : Z, dZ x z ≤ dZ x y + dZ y z)

/-- `(Z, dZ)` is a thick spherical building (in the metric sense of Kleiner–Leeb §3.2 and
Caprace–Monod §3.A), nonempty and with no round-sphere join factor. -/
def IsThickSphericalBuilding (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∃ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)),
    IsKleinerLeebThickAtlas dZ W A

/-- The set of chambers `ι '' Δ` of a Kleiner–Leeb atlas `A` with model chamber `Δ`. -/
def BuildingChambers {Z : Type*} {d : ℕ} (A : Set (SphereVec d → Z)) (Δ : Set (SphereVec d)) :
    Set (Set Z) :=
  {C | ∃ ι ∈ A, C = ι '' Δ}

/-- External cited classical building theory bridging a Kleiner–Leeb §3.2 thick spherical building
atlas to its Coxeter/Weyl-distance structure, apartment antipode formula, and isometry rigidity:
- Abramenko–Brown (2008, Ch. 5, Thm. 5.134) & Bourbaki: finite reflection group Coxeter system,
  fundamental chamber geometry, type map `θ`, thick Weyl-distance axioms `(WD1)–(WD3)`, panel/face
  incidence, and metric opposition criterion (while `(B1)`, `(B2)`, the thickness descent half of
  `(B3)`, Tits 1974 Prop. 3.30 common opposites, `(B5)` gate projections, and AB08 §2.3 parabolic
  coset decompositions are proved directly in Lean from `(WD1)–(WD3)` and thickness);
- Caprace–Monod (2015, Lem. 2.10) together with the triangle inequality: apartment antipodal
  distance formula;
- Kleiner–Leeb (1997, Prop. 3.7.1 & Cor. 3.7.4) & Caprace–Monod (2015, Lem. 3.1): metric
  isometries of a thick spherical building preserve chambers and induce simplex isometries of `Δ`. -/
def SphericalBuildingWeylTheory (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∀ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)),
    IsKleinerLeebThickAtlas dZ W A →
    ∃ (v₀ : SphereVec d), IsRegularVec W v₀ ∧
      let Δ := modelChamber W v₀
      let Ch := BuildingChambers A Δ
      ∃ (t : Δ) (op : Δ → Δ) (M : CoxeterMatrix (Fin d)) (cs : CoxeterSystem M W)
        (θ : Z → Δ) (δ : Ch → Ch → W),
        -- Fundamental chamber & opposition geometry (Bourbaki / AB08 §§1–2)
        IsRegularVec W t.1 ∧
        (∀ u v : Δ, 0 ≤ inner ℝ u.1.1 v.1.1) ∧
        (∀ s : Δ, op (op s) = s) ∧
        (∀ u v : Δ, sphereDist (op u).1 (op v).1 = sphereDist u.1 v.1) ∧
        (∀ (w : W) (s : Δ),
          inner ℝ t.1.1 (applyOrth w.1 s.1).1 ≤ inner ℝ t.1.1 s.1.1 ∧
          (inner ℝ t.1.1 (applyOrth w.1 s.1).1 = inner ℝ t.1.1 s.1.1 →
            applyOrth w.1 s.1 = s.1)) ∧
        Finite {f : Δ ≃ Δ | ∀ u v : Δ, sphereDist (f u).1 (f v).1 = sphereDist u.1 v.1} ∧
        -- Type map `θ` (KL97 §3.2 / AB08 Ch. 5)
        (∀ x y : Z, sphereDist (θ x).1 (θ y).1 ≤ dZ x y) ∧
        (∀ ι ∈ A, ∀ u : SphereVec d, ∃ w ∈ W, (θ (ι u)).1 = applyOrth w u) ∧
        (∀ ι ∈ A, ∀ u : Δ, θ (ι u.1) = u) ∧
        (∀ ι ∈ A, ∀ u : SphereVec d, θ (ι ⟨-u.1, by simp [u.2]⟩) = op (θ (ι u))) ∧
        (∀ C D : Ch, (∃ x ∈ C.1 ∩ D.1, θ x = t) → C = D) ∧
        -- Weyl-distance building axioms `(WD1)–(WD3)` & thickness (AB08 Ch. 5, Thm. 5.134)
        (∀ C D : Ch, δ C D = 1 ↔ C = D) ∧
        (∀ C D E : Ch, ∀ i : Fin d,
          δ D E = cs.simple i → δ C E = δ C D * cs.simple i ∨ δ C E = δ C D) ∧
        (∀ C D E : Ch, ∀ i : Fin d,
          ¬ cs.IsRightDescent (δ C D) i → δ D E = cs.simple i → δ C E = δ C D * cs.simple i) ∧
        (∀ C D : Ch, ∀ i : Fin d,
          ∃ E : Ch, δ D E = cs.simple i ∧ δ C E = δ C D * cs.simple i) ∧
        (∀ C : Ch, ∀ i : Fin d,
          ∃ D₁ D₂ : Ch, D₁ ≠ C ∧ D₂ ≠ C ∧ D₁ ≠ D₂ ∧
            δ C D₁ = cs.simple i ∧ δ C D₂ = cs.simple i) ∧
        -- Panel, face, and opposition correspondence with `Δ` and `dZ`
        (∀ i : Fin d,
          (d = 1 ∧ ∀ C D : Ch, δ C D = 1 ∨ δ C D = cs.simple i) ∨
          ∃ u : Δ, ∀ C D : Ch,
            (δ C D = 1 ∨ δ C D = cs.simple i) ↔ ∀ x ∈ C.1, θ x = u → x ∈ D.1) ∧
        (∀ J : Set (Fin d), J ≠ Set.univ →
          ∃ p : Δ, ∀ C D : Ch, δ C D ∈ Subgroup.closure (cs.simple '' J) →
            ∀ x ∈ C.1, θ x = p → x ∈ D.1) ∧
        (∀ w₀ : W, (∀ w : W, cs.length w ≤ cs.length w₀) →
          ∀ C D : Ch, δ C D = w₀ ↔
            ∀ x ∈ C.1, θ x = t → ∀ y ∈ D.1, θ y = op t → dZ x y = Real.pi) ∧
        -- Apartment antipode distance formula (Caprace–Monod 2015, Lem. 2.10 + triangle inequality)
        (∀ ξ : Z, ∀ ι ∈ A,
          let Antσ := {u : SphereVec d | dZ ξ (ι u) = Real.pi}
          Antσ.Nonempty ∧
          ∀ u : SphereVec d, dZ ξ (ι u) = Real.pi - ⨅ a : Antσ, sphereDist u a.1) ∧
        -- Isometry rigidity of thick spherical buildings (KL97 Prop. 3.7.1 & Cor. 3.7.4 / CM15 Lem. 3.1)
        (∀ φ : Z ≃ Z, (∀ x y : Z, dZ (φ x) (φ y) = dZ x y) →
          (∀ C : Ch, (φ '' C.1) ∈ Ch) ∧
          ∃ φ_Δ : Δ ≃ Δ,
            (∀ u v : Δ, sphereDist (φ_Δ u).1 (φ_Δ v).1 = sphereDist u.1 v.1) ∧
            (∀ x : Z, θ (φ x) = φ_Δ (θ x)) ∧
            (φ_Δ = Equiv.refl Δ →
              ∀ (C D : Ch) (hC : φ '' C.1 ∈ Ch) (hD : φ '' D.1 ∈ Ch),
                δ ⟨φ '' C.1, hC⟩ ⟨φ '' D.1, hD⟩ = δ C D))


section

universe u v

/-! ### 1. Cocompact Actions, Convexity, Minimal Actions, and Product Splittings -/

/-- A group `G` acts cocompactly by isometries on a metric space `X`. -/
def IsCocompactAction (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x

/-- A subset `C ⊆ X` is geodesically convex if every geodesic segment between two points of `C`
stays inside `C`. -/
def IsGeodesicallyConvex {X : Type*} [MetricSpace X] (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ γ : ℝ → X, IsGeodesicSegment x y γ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C

/-- A group `G` acts minimally on `X` if `X` contains no proper nonempty closed geodesically
convex `G`-invariant subset. -/
def IsMinimalAction (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  ∀ C : Set X, C.Nonempty → IsClosed C → IsGeodesicallyConvex C →
    (∀ g : G, ∀ x ∈ C, g • x ∈ C) → C = Set.univ

/-- A bijection `Φ : Y₁ × Y₂ ≃ X` is an `ℓ²` metric product isometry. -/
def IsMetricProduct {X Y₁ Y₂ : Type*} [MetricSpace X] [MetricSpace Y₁] [MetricSpace Y₂]
    (Φ : Y₁ × Y₂ ≃ X) : Prop :=
  ∀ p q : Y₁ × Y₂, dist (Φ p) (Φ q) = Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)

/-- A metric space `X` is irreducible if it does not split as an `ℓ²` metric product of two
nontrivial metric spaces. -/
def IsIrreducibleMetric (X : Type u) [MetricSpace X] : Prop :=
  ¬ ∃ (Y₁ Y₂ : Type u) (_ : MetricSpace Y₁) (_ : MetricSpace Y₂),
      Nontrivial Y₁ ∧ Nontrivial Y₂ ∧ ∃ Φ : Y₁ × Y₂ ≃ X, IsMetricProduct Φ

/-- A subset `Y ⊆ X` has full visual boundary (relative to basepoint `o`) if every geodesic ray
from `o` stays at bounded distance from some geodesic ray contained in `Y`. Note: nonemptiness of
`Y` is supplied separately by callers (when `∂X = ∅`, this condition holds vacuously). -/
def HasFullBoundarySubset {X : Type*} [MetricSpace X] (o : X) (Y : Set X) : Prop :=
  ∀ ξ : GeodesicRay o, ∃ (y : X) (η : GeodesicRay y),
    (∀ t : NNReal, η t ∈ Y) ∧ ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (η t) ≤ C

/-- `X` is boundary-minimal if no proper nonempty closed geodesically convex subset has the full
visual boundary `∂X`. -/
def IsBoundaryMinimal (X : Type*) [MetricSpace X] (o : X) : Prop :=
  ∀ Y : Set X, Y.Nonempty → IsClosed Y → IsGeodesicallyConvex Y →
    HasFullBoundarySubset o Y → Y = Set.univ

/-! ### 2. Geodesic Lines, Flat Half-Planes, Flats, and Rank-One Isometries -/

/-- A unit-speed complete geodesic line `c : ℝ → X`. -/
def IsGeodesicLine {X : Type*} [MetricSpace X] (c : ℝ → X) : Prop :=
  ∀ s t : ℝ, dist (c s) (c t) = |s - t|

/-- A line `c : ℝ → X` bounds an isometrically embedded Euclidean half-plane `ℝ × ℝ≥0`. -/
def BoundsFlatHalfPlane {X : Type*} [MetricSpace X] (c : ℝ → X) : Prop :=
  ∃ f : ℝ × NNReal → X,
    (∀ p q : ℝ × NNReal,
      dist (f p) (f q) = Real.sqrt ((p.1 - q.1) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2)) ∧
    ∀ t : ℝ, f (t, 0) = c t

/-- A geodesic line has rank one if it does not bound a flat half-plane. -/
def IsRankOneLine {X : Type*} [MetricSpace X] (c : ℝ → X) : Prop :=
  IsGeodesicLine c ∧ ¬ BoundsFlatHalfPlane c

/-- An isometry `g` of `X` has rank one if it translates a rank-one line by a strictly positive
distance. -/
def IsRankOneIsometry {G : Type*} (X : Type*) [Group G] [MetricSpace X] [MulAction G X]
    (g : G) : Prop :=
  ∃ c : ℝ → X, IsRankOneLine c ∧ ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, g • c t = c (t + s)

/-- A `G`-invariant `m`-dimensional flat (`m = 0` is a single fixed point) in `X`. -/
def PreservesFlat (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  ∃ (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → X),
    Isometry f ∧ ∀ g : G, ∀ x ∈ Set.range f, g • x ∈ Set.range f

/-! ### 3. Spherical Joins and Thick Irreducible Spherical Buildings -/

/-- `(Z, dZ)` is the spherical join of two nonempty subsets `A, B ⊆ Z` (cosine join formula). -/
def IsSphericalJoinOf {Z : Type*} (dZ : Z → Z → ℝ) (A B : Set Z) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
  (∀ x y : Z, 0 ≤ dZ x y ∧ dZ x y ≤ Real.pi) ∧
  ∃ joinPt : A → B → Set.Icc (0 : ℝ) (Real.pi / 2) → Z,
    (∀ a : A, ∀ b : B,
      joinPt a b ⟨0, le_rfl, by linarith [Real.pi_pos]⟩ = a.1) ∧
    (∀ a : A, ∀ b : B,
      joinPt a b ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩ = b.1) ∧
    (∀ z : Z, ∃ a b t, joinPt a b t = z) ∧
    (∀ a₁ a₂ : A, ∀ b₁ b₂ : B, ∀ t₁ t₂ : Set.Icc (0 : ℝ) (Real.pi / 2),
      Real.cos (dZ (joinPt a₁ b₁ t₁) (joinPt a₂ b₂ t₂)) =
        Real.cos t₁.1 * Real.cos t₂.1 * Real.cos (dZ a₁.1 a₂.1) +
        Real.sin t₁.1 * Real.sin t₂.1 * Real.cos (dZ b₁.1 b₂.1))

/-- `(Z, dZ)` is a nontrivial spherical join. -/
def IsNontrivialSphericalJoin (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∃ A B : Set Z, IsSphericalJoinOf dZ A B

/-- A reflection group `W ≤ O(ℝ^d)` is irreducible if `ℝ^d` has no proper nontrivial `W`-invariant
linear subspace. -/
def IsIrreducibleReflectionGroup {d : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ w ∈ W, ∀ u ∈ U, w u ∈ U) → U = ⊥ ∨ U = ⊤

/-- `(Z, dZ)` is a thick irreducible spherical building of dimension at least one (`d ≥ 2`). -/
def IsThickIrreducibleSphericalBuilding (Z : Type*) (dZ : Z → Z → ℝ) : Prop :=
  ∃ (d : ℕ)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (A : Set (SphereVec d → Z)),
    2 ≤ d ∧ IsKleinerLeebThickAtlas dZ W A ∧ IsIrreducibleReflectionGroup W

/-! ### 4. Isometry Group Topology and Amenability of Topological Groups (Theorem 1.2) -/

/-- The compact-open topology on `Is(X) = (X ≃ᵢ X)`, induced from `C(X, X)` (uniform convergence
on compact sets when `X` is proper). -/
@[instance_reducible]
def isometryCompactOpenTopology (X : Type*) [MetricSpace X] : TopologicalSpace (X ≃ᵢ X) :=
  TopologicalSpace.induced (fun φ : X ≃ᵢ X => (⟨φ, φ.continuous⟩ : C(X, X))) inferInstance

/-- Left translation of a bounded continuous complex-valued function on a topological group `H`. -/
noncomputable def leftTranslateTop {H : Type*} [Group H] [TopologicalSpace H]
    (h : H) (f : H →ᵇ ℂ) (hl : Continuous (fun x : H => h⁻¹ * x)) : H →ᵇ ℂ :=
  f.compContinuous ⟨fun x => h⁻¹ * x, hl⟩

/-- A topological group `H` is amenable if it is a genuine topological group admitting a positive
normalized left-invariant complex linear mean on bounded continuous functions `C_b(H, ℂ)`. -/
def IsAmenableTopGroup (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  IsTopologicalGroup H ∧
  ∃ m : (H →ᵇ ℂ) →ₗ[ℂ] ℂ,
    m (BoundedContinuousFunction.const H 1) = 1 ∧
    (∀ f : H →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      0 ≤ (m f).re ∧ (m f).im = 0) ∧
    ∀ (h : H) (f : H →ᵇ ℂ) (hl : Continuous (fun x : H => h⁻¹ * x)),
      m (leftTranslateTop h f hl) = m f

/-- A subgroup `G ≤ Is(X)` has amenable closure in `Is(X)` (with the compact-open topology). -/
def HasAmenableClosure {X : Type*} [MetricSpace X] (G : Subgroup (X ≃ᵢ X)) : Prop :=
  letI : TopologicalSpace (X ≃ᵢ X) := isometryCompactOpenTopology X
  ∃ H : Subgroup (X ≃ᵢ X), (H : Set (X ≃ᵢ X)) = closure (G : Set (X ≃ᵢ X)) ∧
    IsAmenableTopGroup H

/-! ### 5. Rays, Duality, Minimal Sets, and Transverse Spaces -/

/-- A geodesic line `c : ℝ → X` has positive endpoint `ξ` and negative endpoint `η` if its
forward and backward rays stay at bounded distance from `ξ` and `η`. -/
def LineHasEndpoints {X : Type*} [MetricSpace X] {o : X} (c : ℝ → X)
    (η ξ : GeodesicRay o) : Prop :=
  IsGeodesicLine c ∧
  (∃ C : ℝ, ∀ t : NNReal, dist (c (t : ℝ)) (ξ t) ≤ C) ∧
  (∃ C : ℝ, ∀ t : NNReal, dist (c (-(t : ℝ))) (η t) ≤ C)

/-- Two boundary points `ξ, η ∈ ∂X` are `G`-dual if there is a sequence `(g_n)` in `G` with
`g_n⁻¹ • o → ξ` and `g_n • o → η`. -/
def IsGDual (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) (ξ η : GeodesicRay o) : Prop :=
  ∃ g : ℕ → G,
    TendstoRay o (fun n => (g n)⁻¹ • o) ξ ∧
    TendstoRay o (fun n => g n • o) η

/-- The set of points `G`-dual to `ξ`. -/
def GDualSet (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) (ξ : GeodesicRay o) : Set (GeodesicRay o) :=
  {η | IsGDual G o ξ η}

/-- A subset `M ⊆ ∂X` is `G`-invariant (in the asymptotic-ray sense: for every `g ∈ G` and
`ξ ∈ M`, the translated ray asymptotic to `g • ξ` lies in `M`). -/
def IsBoundaryInvariant (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) (M : Set (GeodesicRay o)) : Prop :=
  ∀ g : G, ∀ ξ ∈ M, ∀ η : GeodesicRay o,
    (∃ C : ℝ, ∀ t : NNReal, dist (g • ξ t) (η t) ≤ C) → η ∈ M

/-- A minimal set in `∂X` for `G` is a nonempty closed `G`-invariant subset containing no proper
nonempty closed `G`-invariant subset. -/
def IsBoundaryMinimalSet (G : Type*) {X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (o : X) (M : Set (GeodesicRay o)) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ IsBoundaryInvariant G o M ∧
  ∀ N : Set (GeodesicRay o), N ⊆ M → N.Nonempty → IsClosed N →
    IsBoundaryInvariant G o N → N = M

/-- A subset `A ⊆ ∂X` is symmetric if it contains every antipode (`∠_T = π`) of each of its points. -/
def IsSymmetricBoundarySet {X : Type*} [MetricSpace X] {o : X} (A : Set (GeodesicRay o)) : Prop :=
  ∀ p ∈ A, ∀ q : GeodesicRay o, titsAngle p q = Real.pi → q ∈ A

/-- Angular-metric encoding of `diam_T(∂X) ≤ 3π/2`: any two boundary points are joined by at
most three angular legs of length `≤ π/2`. -/
def TitsDiameterLeThreePiHalves {X : Type*} [MetricSpace X] (o : X) : Prop :=
  ∀ x y : GeodesicRay o, ∃ u v : GeodesicRay o,
    titsAngle x u ≤ Real.pi / 2 ∧
    titsAngle u v ≤ Real.pi / 2 ∧
    titsAngle v y ≤ Real.pi / 2

/-- Characterization of the transverse space `Y_ξ` of a CAT(0) space `Y` at a boundary point
`ξ ∈ ∂Y` (`[CM13, §3]`), together with the induced isometric action of a subgroup `H` fixing `ξ`:
`Y'` is the completion of the ray space `{r : GeodesicRay y | r asymptotic to ξ}` under the
infimum-distance pseudometric `d_ξ(r₁, r₂) = inf_{s, t ≥ 0} d(r₁(s), r₂(t))`, witnessed by a
dense map `π : Y → Y'` satisfying `d_{Y'}(π x, π y) = inf_{s, t} d(r_{x,ξ}(s), r_{y,ξ}(t))`,
isometricity of `actY'`, and equivariance `π (h • x) = h • π x`. -/
def IsTransverseSpace {Y Y' : Type*} [MetricSpace Y] [MetricSpace Y']
    (o : Y) (ξ : GeodesicRay o)
    {H : Type*} [Group H] (actY : MulAction H Y) (actY' : MulAction H Y') : Prop :=
  ∃ π : Y → Y',
    Dense (Set.range π) ∧
    CompleteSpace Y' ∧
    (letI : MulAction H Y' := actY'
     ∀ h : H, Isometry (fun y : Y' => h • y)) ∧
    (∀ (x y : Y) (rx : GeodesicRay x) (ry : GeodesicRay y),
      (∃ C, ∀ t : NNReal, dist (rx t) (ξ t) ≤ C) →
      (∃ C, ∀ t : NNReal, dist (ry t) (ξ t) ≤ C) →
      dist (π x) (π y) = ⨅ (s : NNReal) (t : NNReal), dist (rx s) (ry t)) ∧
    (∀ (h : H) (x : Y), π (@HSMul.hSMul _ _ _ (@instHSMul _ _ actY.toSMul) h x) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ actY'.toSMul) h (π x))

/-- The tautological isometric action of `X ≃ᵢ X` on `X`. -/
@[instance_reducible]
def isometryEquivMulAction (X : Type*) [MetricSpace X] : MulAction (X ≃ᵢ X) X where
  smul φ x := φ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The tautological isometric action of a subgroup `H ≤ Is(X)` on `X`. -/
@[instance_reducible]
def isometrySubgroupMulAction {X : Type*} [MetricSpace X] (H : Subgroup (X ≃ᵢ X)) :
    MulAction H X where
  smul h x := h.1 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `RefiningSequence X k H Y act` asserts that `(Y, act)` is obtained from `X` (with the canonical
action of `H ≤ Is(X)`) by iterating `k` transverse-space refinements along a refining sequence
`(ξ₁, ..., ξ_k)` fixed by `H`. -/
inductive RefiningSequence (X : Type u) [MetricSpace X] :
    ℕ → (H : Subgroup (X ≃ᵢ X)) → (Y : Type u) → [MetricSpace Y] → MulAction H Y → Prop
  | base (H : Subgroup (X ≃ᵢ X)) :
      RefiningSequence X 0 H X (isometrySubgroupMulAction H)
  | step {k : ℕ} {H : Subgroup (X ≃ᵢ X)} {Y : Type u} [MetricSpace Y] {actY : MulAction H Y}
      (hprev : RefiningSequence X k H Y actY)
      (H' : Subgroup (X ≃ᵢ X)) (hsub : H' ≤ H)
      (o : Y) (ξ : GeodesicRay o)
      (hfix : ∀ h : H', ∃ C : ℝ, ∀ t : NNReal,
        dist (ξ t) (@HSMul.hSMul _ _ _ (@instHSMul _ _ actY.toSMul) (⟨h.1, hsub h.2⟩ : H) (ξ t)) ≤ C)
      (Y' : Type u) [MetricSpace Y'] (actY' : MulAction H' Y')
      (htrans : IsTransverseSpace o ξ (MulAction.compHom Y (Subgroup.inclusion hsub)) actY') :
      RefiningSequence X (k + 1) H' Y' actY'

/-! ### 6. Published Literature Inputs for Sections 2, 4, and 5 -/

/-- Published literature inputs for Section 2.1–2.3 (Boundary alternative reductions & Tits diameter):
- `[Bal95, Lem. III.3.2]` / `[Lin18, Lem. 3.7]`: Ballmann's closing lemma for arbitrary sequences
  of isometries on a proper CAT(0) space;
- `[CM09, Prop. 1.5]` + `[Kle99, Thm. C]`: a minimal cocompact action on a proper CAT(0) space is
  boundary-minimal;
- `[Ric20, Thm. 8]`: for an irreducible proper CAT(0) space with a minimal cocompact isometric
  action without fixed points at infinity, every nonempty closed invariant `M ⊆ ∂X` has
  `inf_ξ sup_{m ∈ M} ∠_T(ξ, m) > π/2`;
- `[BH99, Prop. II.9.21]` (with angular-midpoint characterization of `d_T > π` via cone compactness
  and lower semicontinuity of `∠_T`): if `∠_T(x, m) = π` and no `z ∈ ∂Y` satisfies
  `∠_T(x, z) ≤ π/2` and `∠_T(z, m) ≤ π/2`, then `x, m` are endpoints of a rank-one line.
(Note: the half-plane parallel-set transfer for full-boundary closed convex subsets is proved
directly in Lean in `WeakTitsCAT0.Proofs.ParallelHalfPlane`, not assumed here.) -/
structure BoundaryPublishedInputs : Prop where
  closing_lemma :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (y₀ : Y), IsCAT0 Y →
      ∀ {G : Type u} [Group G] [MulAction G Y],
        (∀ g : G, Isometry (fun y : Y => g • y)) →
        ∀ (c : ℝ → Y) (η ξ : GeodesicRay y₀),
          IsRankOneLine c → LineHasEndpoints c η ξ → IsGDual G y₀ η ξ →
          ∃ g : G, IsRankOneIsometry Y g
  boundary_minimal_of_minimal_cocompact :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (y₀ : Y), IsCAT0 Y →
      ∀ {G : Type u} [Group G] [MulAction G Y],
        IsCocompactAction G Y → IsMinimalAction G Y → IsBoundaryMinimal Y y₀
  ricks_circumradius :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (y₀ : Y), IsCAT0 Y →
      IsIrreducibleMetric Y →
      ∀ {G : Type u} [Group G] [MulAction G Y],
        IsCocompactAction G Y → IsMinimalAction G Y → ¬ FixesBoundaryPoint G y₀ →
        ∀ M : Set (GeodesicRay y₀), M.Nonempty → IsClosed M → IsBoundaryInvariant G y₀ M →
          ∃ ε : ℝ, 0 < ε ∧ ∀ ξ : GeodesicRay y₀, ∃ m ∈ M, Real.pi / 2 + ε ≤ titsAngle ξ m
  rank_one_line_of_no_tits_midpoint :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (y₀ : Y), IsCAT0 Y →
      ∀ (x m : GeodesicRay y₀),
        titsAngle x m = Real.pi →
        (¬ ∃ z : GeodesicRay y₀, titsAngle x z ≤ Real.pi / 2 ∧ titsAngle z m ≤ Real.pi / 2) →
        ∃ c : ℝ → Y, IsRankOneLine c ∧ LineHasEndpoints c x m

/-- Published literature inputs for Section 4 (`Theorem 1.1`):
- Canonical product splitting `[Kle99, Thm. C]` + `[CM09, Prop. 1.5, Thm. 1.9]`;
- Fixed-point exclusion `[CM13, Thm. M]` for properly discontinuous minimal cocompact actions;
- North-south dynamics `[Bal95, Lem. III.3.3]` of a rank-one isometry on `∂Y`;
- Existence of antipodes `[CM15, Lem. 2.16]` and minimal convex core splitting `[CM09, Prop. 3.6]`
  for Lemma 4.3;
- Bieberbach's theorem for geometric actions on Euclidean space `ℝ^m`. -/
structure Section4PublishedInputs : Prop where
  canonical_splitting :
    ∀ (X' : Type u) [MetricSpace X'] [ProperSpace X'] [Nonempty X'],
      IsCAT0 X' →
      ∀ {G : Type u} [Group G] [MulAction G X'],
        IsCocompactAction G X' → IsMinimalAction G X' →
        (∀ x₀ : X', IsBoundaryMinimal X' x₀) ∧
        ∃ (m k : ℕ) (F : Fin k → Type u)
          (hM : ∀ i, MetricSpace (F i)) (_hP : ∀ i, @ProperSpace (F i) (hM i).toPseudoMetricSpace)
          (_hN : ∀ i, Nonempty (F i)),
          (∀ i, letI := hM i; IsCAT0 (F i) ∧ IsIrreducibleMetric (F i) ∧ Nontrivial (F i) ∧
            ¬ Nonempty (F i ≃ᵢ ℝ)) ∧
          ∃ (Φ : (EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, F i)) ≃ X'),
            (∀ p q, dist (Φ p) (Φ q) =
              Real.sqrt (dist p.1 q.1 ^ 2 +
                ∑ i : Fin k, (@dist (F i) (hM i).toDist (p.2 i) (q.2 i)) ^ 2)) ∧
            ∃ (G₀ : Subgroup G), G₀.FiniteIndex ∧
              (∀ g : G₀, ∃ (gE : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))
                (gF : ∀ i : Fin k, letI := hM i; F i ≃ᵢ F i),
                ∀ p, g.1 • Φ p = Φ (gE p.1, fun i => gF i (p.2 i)))
  cm13_no_factor_fixed_point :
    ∀ (X' : Type u) [MetricSpace X'] [ProperSpace X'] [Nonempty X'],
      IsCAT0 X' →
      ∀ {G : Type u} [Group G] [MulAction G X'],
        IsGeometricAction G X' → IsMinimalAction G X' →
        ∀ (m k : ℕ) (F : Fin k → Type u)
          (hM : ∀ i, MetricSpace (F i)) (_hP : ∀ i, @ProperSpace (F i) (hM i).toPseudoMetricSpace)
          (_hN : ∀ i, Nonempty (F i)),
          (∀ j, letI := hM j; IsCAT0 (F j) ∧ IsIrreducibleMetric (F j) ∧ Nontrivial (F j) ∧
            ¬ Nonempty (F j ≃ᵢ ℝ)) →
          ∀ (Φ : (EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, F i)) ≃ X'),
          (∀ p q, dist (Φ p) (Φ q) =
            Real.sqrt (dist p.1 q.1 ^ 2 +
              ∑ i : Fin k, (@dist (F i) (hM i).toDist (p.2 i) (q.2 i)) ^ 2)) →
          ∀ (i : Fin k), letI := hM i
          ∀ (oᵢ : F i) (ξ : GeodesicRay oᵢ),
            (∀ g : G, ∃ (gE : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))
              (gF : ∀ j : Fin k, letI := hM j; F j ≃ᵢ F j),
              ∀ p, g • Φ p = Φ (gE p.1, fun j => gF j (p.2 j))) →
            ¬ (∀ (g : G) (gF : F i ≃ᵢ F i),
                (∀ p, (Φ.symm (g • Φ p)).2 i = gF (p.2 i)) →
                ∃ C : ℝ, ∀ t : NNReal, dist (ξ t) (gF (ξ t)) ≤ C)
  ballmann_north_south :
    ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y →
      ∀ {G : Type u} [Group G] [MulAction G Y],
        (∀ g : G, Isometry (fun y : Y => g • y)) →
        ∀ (g : G) (c : ℝ → Y), IsRankOneLine c → (∃ s > 0, ∀ t, g • c t = c (t + s)) →
        ∃ (gp gm : GeodesicRay o), gp ≠ gm ∧
          LineHasEndpoints c gm gp ∧
          ∀ U_p U_m : Set (GeodesicRay o), IsOpen U_p → gp ∈ U_p → IsOpen U_m → gm ∈ U_m →
            ∃ N : ℕ, ∀ n ≥ N,
              (∀ ξ : GeodesicRay o, ξ ∉ U_m →
                ∀ η : GeodesicRay o, (∃ C, ∀ t : NNReal, dist ((g ^ n) • ξ t) (η t) ≤ C) → η ∈ U_p) ∧
              (∀ ξ : GeodesicRay o, ξ ∉ U_p →
                ∀ η : GeodesicRay o, (∃ C, ∀ t : NNReal, dist ((g ^ (- (n : ℤ))) • ξ t) (η t) ≤ C) → η ∈ U_m)
  cm15_antipode_exists :
    ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y →
      ¬ Bornology.IsBounded (Set.univ : Set Y) →
      ∀ {G : Type u} [Group G] [MulAction G Y],
        IsCocompactAction G Y →
        ∀ ξ : GeodesicRay o, ∃ η : GeodesicRay o, titsAngle ξ η = Real.pi
  cm09_minimal_core_splitting :
    ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y →
      ∀ (Q : Set Y) (A : Set (GeodesicRay o)),
        Q.Nonempty → IsClosed Q → IsGeodesicallyConvex Q →
        (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
          (∀ t, η t ∈ Q) ∧ ∃ C, ∀ t, dist (ξ t) (η t) ≤ C) →
        (∀ a ∈ A, ∃ a' ∈ A, titsAngle a a' = Real.pi) →
        ∃ (C U : Set Y) (C' : Type u) (_ : MetricSpace C') (_ : Nonempty C')
          (Φ : {y : Y // y ∈ C} × C' ≃ {y : Y // y ∈ U}),
          C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧
          (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
            (∀ t, η t ∈ C) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀) ∧
          (∀ D : Set Y, D ⊆ C → D.Nonempty → IsClosed D → IsGeodesicallyConvex D →
            (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
              (∀ t, η t ∈ D) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀) → D = C) ∧
          U.Nonempty ∧ IsClosed U ∧ IsGeodesicallyConvex U ∧
          (∀ D : Set Y, D.Nonempty → IsClosed D → IsGeodesicallyConvex D →
            (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
              (∀ t, η t ∈ D) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀) →
            (∀ D' : Set Y, D' ⊆ D → D'.Nonempty → IsClosed D' → IsGeodesicallyConvex D' →
              (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
                (∀ t, η t ∈ D') ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀) → D' = D) →
            D ⊆ U) ∧
          IsMetricProduct Φ
  /-- Bieberbach's theorem (with finite-kernel extension for nonfaithful geometric actions on
  `ℝ^m`): every group acting geometrically on `ℝ^m` is virtually abelian. -/
  bieberbach :
    ∀ {Γ : Type u} [Group Γ] (m : ℕ) [MulAction Γ (EuclideanSpace ℝ (Fin m))],
      IsGeometricAction Γ (EuclideanSpace ℝ (Fin m)) → IsVirtuallyAbelian Γ

/-- Published literature inputs `(T1)–(T3)` for Section 5 (`Theorem 1.2`, `[CM13, Prop. 3.3, Thm. F]`):
transverse spaces along actual refining sequences `RefiningSequence X k H Y act` (with isometric
intermediate actions) have bounded length `k ≤ max_depth`, preserve properness, CAT(0), and
cocompactness whenever the incoming restricted subgroup action is cocompact, and any cocompact
subgroup preserving a flat in a refined space has amenable closure in `Is(X)` (combining
`[CM13, Thm. F]` closed amenable stabilizer with closed-subgroup inheritance of amenability for
`closure(H) ≤ Stab(F)`). -/
structure TransverseSpaceInputs (X : Type u) [MetricSpace X] [ProperSpace X] [Nonempty X] : Prop where
  depth_bound :
    ∃ K : ℕ, ∀ {k : ℕ} {H : Subgroup (X ≃ᵢ X)} {Y : Type u} [MetricSpace Y] {actY : MulAction H Y},
      RefiningSequence X k H Y actY → k ≤ K
  transverse_exists :
    ∀ {k : ℕ} {H : Subgroup (X ≃ᵢ X)} {Y : Type u} [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
      {actY : MulAction H Y},
      RefiningSequence X k H Y actY →
      letI := actY
      IsCAT0 Y → IsCocompactAction H Y →
      ∀ (H' : Subgroup (X ≃ᵢ X)) (hsub : H' ≤ H) (o : Y) (ξ : GeodesicRay o),
        (∀ h : H', ∃ C : ℝ, ∀ t : NNReal,
          dist (ξ t) ((⟨h.1, hsub h.2⟩ : H) • ξ t) ≤ C) →
        (letI := MulAction.compHom Y (Subgroup.inclusion hsub); IsCocompactAction H' Y) →
        ∃ (Y' : Type u) (_ : MetricSpace Y') (_ : ProperSpace Y') (_ : Nonempty Y')
          (actY' : MulAction H' Y'),
          letI := actY'
          IsTransverseSpace o ξ (MulAction.compHom Y (Subgroup.inclusion hsub)) actY' ∧
          IsCAT0 Y' ∧ IsCocompactAction H' Y'
  flat_stabilizer_amenable :
    ∀ {k : ℕ} {H : Subgroup (X ≃ᵢ X)} {Y : Type u} [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
      {actY : MulAction H Y},
      RefiningSequence X k H Y actY →
      letI := actY
      IsCAT0 Y → IsCocompactAction H Y → PreservesFlat H Y → HasAmenableClosure H

/-- Principal boundary-alternative implication of printed `[CLS26b, Theorem 1]`
(`arXiv:2612.35211v1`, §1) for a discrete geometric action `Γ` on an unbounded proper CAT(0)
space `X`: if `Γ` contains no rank-one isometry (`Γ`-periodic rank-one line), then `∂_T X` is
a nontrivial spherical join or a thick irreducible spherical building of spherical rank `d ≥ 2`
(dimension `≥ 1`). (The paper's trailing "In particular" corollary is not needed here.) -/
def CLS26bTheorem1Discrete (X : Type u) [MetricSpace X] [ProperSpace X] (o : X) : Prop :=
  ∀ {Γ : Type u} [Group Γ] [MulAction Γ X],
    IsCAT0 X → ¬ Bornology.IsBounded (Set.univ : Set X) →
    IsGeometricAction Γ X → (¬ ∃ g : Γ, IsRankOneIsometry X g) →
    IsNontrivialSphericalJoin (GeodesicRay o) titsAngle ∨
      IsThickIrreducibleSphericalBuilding (GeodesicRay o) titsAngle

/-- The Section 2.4 core of the paper (non-discrete adaptations of `[CLS26a, CLS26b]`):
- `prop_2_5_antipodal`: Proposition 2.5 (existence of two antipodal minimal points under `(R0)–(R3)`
  including non-Euclidean `Y` and `diam_T(∂Y) ≤ 3π/2`);
- `prop_2_6_minimal`: Proposition 2.6 (if `G` acts minimally on `∂Y` under `(R0)–(R3)` including
  non-Euclidean `Y` and `diam_T(∂Y) ≤ 3π/2`, then `Y` contains a rank-one line);
- `prop_2_8_symmetric`: Proposition 2.8 (`[CLS26b, Prop. 8]`) together with the final `[CM15, Lem. 3.2]`
  thickness/irreducibility and dimension `≥ 1` upgrade (§2.4): a nonempty proper closed
  symmetric subset of `∂Y` implies `∂_T Y` is a nontrivial spherical join or a thick irreducible
  spherical building of dimension `≥ 1`. -/
structure CLS26NonDiscreteCore : Prop where
  prop_2_5_antipodal :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (o : Y),
      IsCAT0 Y → ¬ Bornology.IsBounded (Set.univ : Set Y) →
      IsIrreducibleMetric Y → IsBoundaryMinimal Y o →
      (¬ ∃ m : ℕ, Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin m))) →
      ¬ IsNontrivialSphericalJoin (GeodesicRay o) titsAngle →
      TitsDiameterLeThreePiHalves o →
      ∀ {G : Type u} [Group G] [Countable G] [MulAction G Y],
        IsCocompactAction G Y → IsMinimalAction G Y →
        ¬ FixesBoundaryPoint G o → (¬ ∃ g : G, IsRankOneIsometry Y g) →
        ∃ (M N : Set (GeodesicRay o)) (m m' : GeodesicRay o),
          IsBoundaryMinimalSet G o M ∧ IsBoundaryMinimalSet G o N ∧
          m ∈ M ∧ m' ∈ N ∧ titsAngle m m' = Real.pi
  prop_2_6_minimal :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (o : Y),
      IsCAT0 Y → ¬ Bornology.IsBounded (Set.univ : Set Y) →
      IsIrreducibleMetric Y → IsBoundaryMinimal Y o →
      (¬ ∃ m : ℕ, Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin m))) →
      ¬ IsNontrivialSphericalJoin (GeodesicRay o) titsAngle →
      TitsDiameterLeThreePiHalves o →
      ∀ {G : Type u} [Group G] [Countable G] [MulAction G Y],
        IsCocompactAction G Y → IsMinimalAction G Y →
        ¬ FixesBoundaryPoint G o → (¬ ∃ g : G, IsRankOneIsometry Y g) →
        IsBoundaryMinimalSet G o Set.univ →
        ∃ c : ℝ → Y, IsRankOneLine c
  prop_2_8_symmetric :
    ∀ {Y : Type u} [MetricSpace Y] [ProperSpace Y] (o : Y),
      IsCAT0 Y → ¬ Bornology.IsBounded (Set.univ : Set Y) →
      IsIrreducibleMetric Y → IsBoundaryMinimal Y o →
      ¬ IsNontrivialSphericalJoin (GeodesicRay o) titsAngle →
      ∀ {G : Type u} [Group G] [MulAction G Y],
        IsCocompactAction G Y →
        ∀ A : Set (GeodesicRay o), A.Nonempty → A ≠ Set.univ → IsClosed A →
          IsSymmetricBoundarySet A →
          IsNontrivialSphericalJoin (GeodesicRay o) titsAngle ∨
            IsThickIrreducibleSphericalBuilding (GeodesicRay o) titsAngle


end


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
      (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b) w) • o ≠ o := by
  sorry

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
    (SatisfiesNontrivialLaw H → IsVirtuallyAbelian H) := by
  sorry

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
    FixesBoundaryPoint G o ∨ ContainsFreeSubgroup2 G := by
  sorry

section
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
      IsThickIrreducibleSphericalBuilding (GeodesicRay o) titsAngle := by
  sorry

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
    IsVirtuallyAbelian Γ ∨ ContainsFreeSubgroup2 Γ := by
  sorry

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
    IsVirtuallyAbelian Γ ∨ ContainsFreeSubgroup2 Γ := by
  sorry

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
    ContainsFreeSubgroup2 G ∨ HasAmenableClosure G := by
  sorry

end

end WeakTitsCAT0
