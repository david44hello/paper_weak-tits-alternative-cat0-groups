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

end WeakTitsCAT0
