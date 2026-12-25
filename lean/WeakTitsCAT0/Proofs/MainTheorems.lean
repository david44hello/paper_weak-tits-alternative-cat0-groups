-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Basic
public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.Proofs.BuildingTitsAlt
public import WeakTitsCAT0.Proofs.BoundaryAltCore
public import WeakTitsCAT0.Proofs.SplittingReduction
public import WeakTitsCAT0.Proofs.RankOnePingPong
public import WeakTitsCAT0.Proofs.JoinSplitting

/-!
# Sections 4.4 and 5: Proofs of Proposition 4.4, Theorem 1.1, Proposition 5.1, and Theorem 1.2

Assembles:
- `proposition_4_4_factor`: irreducible unbounded cocompact minimal factor with no finite-index
  boundary fixed points contains `F₂` (combining Lemma 4.2, Lemma 4.3, Theorem 1.4, Theorem 1.5).
- `theorem_1_1_proof`: the weak Tits alternative for CAT(0) groups (bounded case -> finite ->
  virtually abelian; unbounded case -> Lemma 4.1 + Bieberbach or Proposition 4.4 + lift of `F₂`).
- `theorem_1_1_irreducible_proof`: the irreducible minimal case of Theorem 1.1 directly from the
  principal boundary-alternative implication of printed discrete `[CLS26b, Theorem 1]` (zero
  Section 2.4 non-discrete adaptations needed).
- `proposition_5_1_nofixed`: cocompact action with no finite-index boundary fixed point contains
  `F₂` or preserves a flat.
- `theorem_1_2_proof`: cocompact subgroup `G ≤ Is(X)` contains `F₂` or has amenable closure in
  `Is(X)` (via maximal refining sequence length + Proposition 5.1 + finite-index closure
  amenability).
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2

open scoped BoundedContinuousFunction

universe u

/-! ### Elementary Group-Theoretic & Topological Amenability Helpers -/

/-- `⊤` always has finite index (`index = 1`). -/
private lemma finiteIndex_top_sub (G : Type*) [Group G] : (⊤ : Subgroup G).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_top]
  exact one_ne_zero

/-- Every finite group is virtually abelian (witnessed by the trivial subgroup `⊥`). -/
lemma isVirtuallyAbelian_of_finite {G : Type*} [Group G] [Finite G] :
    IsVirtuallyAbelian G := by
  refine ⟨⊥, fun x y => ?_, ?_⟩
  · have hx : x.1 = 1 := x.2
    have hy : y.1 = 1 := y.2
    apply Subtype.ext
    simp [hx, hy]
  · rw [Subgroup.finiteIndex_iff]
    have : Finite (G ⧸ (⊥ : Subgroup G)) := Quotient.finite _
    exact Nat.card_pos.ne'

/-- Free subgroups lift along surjective group homomorphisms. -/
lemma containsFreeSubgroup2_of_surj {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (hsurj : Function.Surjective φ) (hfree : ContainsFreeSubgroup2 G₂) :
    ContainsFreeSubgroup2 G₁ := by
  rcases hfree with ⟨f, hf⟩
  choose s hs using hsurj
  let liftF : FreeGroup (Fin 2) →* G₁ := FreeGroup.lift (fun i => s (f (FreeGroup.of i)))
  refine ⟨liftF, ?_⟩
  have hcomp : φ.comp liftF = f := by
    apply FreeGroup.ext_hom
    intro i
    simp [liftF, hs]
  intro w₁ w₂ h
  apply hf
  calc
    f w₁ = φ (liftF w₁) := by rw [← hcomp]; rfl
    _ = φ (liftF w₂) := by rw [h]
    _ = f w₂ := by rw [← hcomp]; rfl

/-- A free subgroup of a subgroup is a free subgroup of the ambient group. -/
lemma containsFreeSubgroup2_of_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (hfree : ContainsFreeSubgroup2 H) : ContainsFreeSubgroup2 G := by
  rcases hfree with ⟨f, hf⟩
  exact ⟨H.subtype.comp f, Subtype.val_injective.comp hf⟩

/-- Every thick irreducible spherical building of dimension `≥ 1` is a thick spherical building. -/
lemma isThickSphericalBuilding_of_irreducible {Z : Type*} {dZ : Z → Z → ℝ}
    (h : IsThickIrreducibleSphericalBuilding Z dZ) :
    IsThickSphericalBuilding Z dZ := by
  rcases h with ⟨d, W, A, _, hkl, _⟩
  exact ⟨d, W, A, hkl⟩

/-! ### Topological Group Structure on `Is(X)` and Finite-Index Amenability -/

/-- On a proper metric space, `Is(X) = (X ≃ᵢ X)` with the compact-open topology is a
topological group. -/
lemma isometryCompactOpen_isTopologicalGroup (X : Type*) [MetricSpace X] [ProperSpace X] :
    @IsTopologicalGroup (X ≃ᵢ X) (isometryCompactOpenTopology X) _ := by
  let : TopologicalSpace (X ≃ᵢ X) := isometryCompactOpenTopology X
  have hind : Topology.IsInducing (fun φ : X ≃ᵢ X => (⟨φ, φ.continuous⟩ : C(X, X))) := ⟨rfl⟩
  have hcomp : Continuous (fun p : (X ≃ᵢ X) × (X ≃ᵢ X) => p.1 * p.2) := by
    rw [hind.continuous_iff]
    have h1 : Continuous (fun φ : X ≃ᵢ X => (⟨φ, φ.continuous⟩ : C(X, X))) := hind.continuous
    have hpair : Continuous (fun p : (X ≃ᵢ X) × (X ≃ᵢ X) =>
        ((⟨p.2, p.2.continuous⟩ : C(X, X)), (⟨p.1, p.1.continuous⟩ : C(X, X)))) :=
      (h1.comp continuous_snd).prodMk (h1.comp continuous_fst)
    exact ContinuousMap.continuous_comp'.comp hpair
  have hinv : Continuous (fun φ : X ≃ᵢ X => φ⁻¹) := by
    rw [hind.continuous_iff, continuous_iff_continuousAt]
    intro φ
    rw [ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U hU hmem
    have hK' : IsCompact (φ.symm '' K) := hK.image φ.symm.continuous
    have hsub : φ.symm '' K ⊆ U := by
      rintro y ⟨x, hx, rfl⟩
      exact hmem hx
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact Filter.Eventually.of_forall fun ψ x hx => False.elim hx
    · obtain ⟨ε, hε, hthick⟩ := hK'.exists_thickening_subset_open hU hsub
      have hfin : ∀ y : X,
          {ψ : X ≃ᵢ X | ∀ z ∈ (Metric.closedBall y (ε / 4) ∩ (φ.symm '' K)),
            ψ z ∈ Metric.ball (φ y) (ε / 3)} ∈ nhds φ := by
        intro y
        have hcomp_y : IsCompact (Metric.closedBall y (ε / 4) ∩ (φ.symm '' K)) :=
          (isCompact_closedBall y (ε / 4)).inter_right hK'.isClosed
        have hmaps : Set.MapsTo (⟨φ, φ.continuous⟩ : C(X, X))
            (Metric.closedBall y (ε / 4) ∩ (φ.symm '' K)) (Metric.ball (φ y) (ε / 3)) := by
          intro z hz
          rw [Metric.mem_ball]
          change dist (φ z) (φ y) < ε / 3
          rw [φ.dist_eq]
          have : dist z y ≤ ε / 4 := Metric.mem_closedBall.mp hz.1
          linarith
        have hopen_co : IsOpen {f : C(X, X) | Set.MapsTo f
            (Metric.closedBall y (ε / 4) ∩ (φ.symm '' K)) (Metric.ball (φ y) (ε / 3))} :=
          ContinuousMap.isOpen_setOfPred_mapsTo hcomp_y Metric.isOpen_ball
        have hpre : IsOpen ((fun ψ : X ≃ᵢ X => (⟨ψ, ψ.continuous⟩ : C(X, X))) ⁻¹'
            {f : C(X, X) | Set.MapsTo f
              (Metric.closedBall y (ε / 4) ∩ (φ.symm '' K)) (Metric.ball (φ y) (ε / 3))}) :=
          hopen_co.preimage hind.continuous
        exact hpre.mem_nhds hmaps
      obtain ⟨s', hs'⟩ := hK'.elim_nhds_subcover (fun y => Metric.ball y (ε / 4))
        (fun y _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
      have hmem_nhds : (⋂ y ∈ s', {ψ : X ≃ᵢ X | ∀ z ∈ (Metric.closedBall y (ε / 4) ∩ (φ.symm '' K)),
          ψ z ∈ Metric.ball (φ y) (ε / 3)}) ∈ nhds φ :=
        (Filter.biInter_finset_mem s').mpr (fun y _ => hfin y)
      filter_upwards [hmem_nhds] with ψ hψ
      intro x hx
      have hfx : φ.symm x ∈ φ.symm '' K := ⟨x, hx, rfl⟩
      have hcov := hs'.2 hfx
      simp only [Set.mem_iUnion, exists_prop] at hcov
      rcases hcov with ⟨y, hy_s, hxy⟩
      have hxy_cl : φ.symm x ∈ Metric.closedBall y (ε / 4) :=
        Metric.ball_subset_closedBall hxy
      have hψ_mem : ψ (φ.symm x) ∈ Metric.ball (φ y) (ε / 3) :=
        (Set.mem_iInter₂.mp hψ y hy_s) (φ.symm x) ⟨hxy_cl, hfx⟩
      have hdist : dist (ψ.symm x) (φ.symm x) < ε := by
        calc
          dist (ψ.symm x) (φ.symm x) = dist (ψ (ψ.symm x)) (ψ (φ.symm x)) := (ψ.dist_eq _ _).symm
          _ = dist x (ψ (φ.symm x)) := by simp
          _ = dist (φ (φ.symm x)) (ψ (φ.symm x)) := by simp
          _ ≤ dist (φ (φ.symm x)) (φ y) + dist (φ y) (ψ (φ.symm x)) := dist_triangle _ _ _
          _ = dist (φ.symm x) y + dist (ψ (φ.symm x)) (φ y) := by rw [φ.dist_eq, dist_comm (φ y)]
          _ < ε / 4 + ε / 3 := add_lt_add (Metric.mem_ball.mp hxy) (Metric.mem_ball.mp hψ_mem)
          _ < ε := by linarith
      exact hthick (Metric.mem_thickening_iff.mpr ⟨φ.symm x, hfx, hdist⟩)
  exact { continuous_mul := hcomp, continuous_inv := hinv }

/-- Amenability of a topological group passes from a closed finite-index subgroup to the ambient
topological group. -/
lemma isAmenableTopGroup_of_closed_finiteIndex {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (K : Subgroup H) (hK_cl : IsClosed (K : Set H))
    [K.FiniteIndex] (hK_am : IsAmenableTopGroup K) :
    IsAmenableTopGroup H := by
  classical
  have hfinHK : Finite (H ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  -- Step 1: Pass to the normal core `N = ker(H →* Perm(H ⧸ K)) ≤ K`.
  let permHom : H →* Equiv.Perm (H ⧸ K) := MulAction.toPermHom H (H ⧸ K)
  let N : Subgroup H := permHom.ker
  have hN_norm : N.Normal := permHom.normal_ker
  have hNK : N ≤ K := by
    intro x hx
    have h1 : permHom x (QuotientGroup.mk (s := K) (1 : H)) = QuotientGroup.mk (s := K) (1 : H) := by
      rw [MonoidHom.mem_ker.mp hx]; rfl
    have h2 : QuotientGroup.mk (s := K) x = QuotientGroup.mk (s := K) (1 : H) := by
      simpa [permHom] using h1
    have h3 : x⁻¹ * 1 ∈ K := QuotientGroup.eq.mp h2
    simpa using K.inv_mem h3
  have hfinHN : Finite (H ⧸ N) := by
    have : Finite (Equiv.Perm (H ⧸ K)) := inferInstance
    let e := QuotientGroup.quotientKerEquivRange permHom
    exact Finite.of_injective (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
  have hN_fi : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- `K` is open in `H` because its complement is a finite union of closed left cosets.
  have hK_open : IsOpen (K : Set H) := by
    have hcomp_cl : IsClosed ((K : Set H)ᶜ) := by
      have heq : (K : Set H)ᶜ = ⋃ q ∈ {q : H ⧸ K | q ≠ QuotientGroup.mk (s := K) (1 : H)},
          ((fun x : H => Quotient.out q * x) '' (K : Set H)) := by
        ext x
        simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq,
          Set.mem_image, exists_prop]
        constructor
        · intro hx
          refine ⟨QuotientGroup.mk x, ?_, (Quotient.out (QuotientGroup.mk (s := K) x))⁻¹ * x, ?_,
            mul_inv_cancel_left _ _⟩
          · intro h1
            have h3 : x⁻¹ * 1 ∈ K := QuotientGroup.eq.mp h1
            exact hx (by simpa using K.inv_mem h3)
          · have hrel : (QuotientGroup.mk (s := K) (Quotient.out (QuotientGroup.mk (s := K) x))) =
                QuotientGroup.mk x := Quotient.out_eq _
            rwa [QuotientGroup.eq] at hrel
        · rintro ⟨q, hq, k, hk, rfl⟩ hx
          apply hq
          have h1 : QuotientGroup.mk (s := K) (Quotient.out q * k) = QuotientGroup.mk (s := K) (1 : H) := by
            rw [QuotientGroup.eq]
            simpa using K.inv_mem hx
          have hk1 : (Quotient.out q)⁻¹ * (Quotient.out q * k) ∈ K := by
            simpa using hk
          have h2 : QuotientGroup.mk (s := K) (Quotient.out q) =
              QuotientGroup.mk (s := K) (Quotient.out q * k) :=
            QuotientGroup.eq.mpr hk1
          have hq_out : QuotientGroup.mk (s := K) (Quotient.out q) = q := Quotient.out_eq q
          exact hq_out.symm.trans (h2.trans h1)
      rw [heq]
      exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun q _ =>
        (Homeomorph.mulLeft (Quotient.out q)).isClosed_image.mpr hK_cl
    exact isClosed_compl_iff.mp hcomp_cl
  -- `N` is open in `H` as a finite intersection of open conjugates of `K`.
  have hN_open : IsOpen (N : Set H) := by
    have heq : (N : Set H) = ⋂ q : H ⧸ K,
        (fun x : H => (Quotient.out q)⁻¹ * x * Quotient.out q) ⁻¹' (K : Set H) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hx q
        have hfix : permHom x q = q := by rw [MonoidHom.mem_ker.mp hx]; rfl
        have h1 : QuotientGroup.mk (s := K) (Quotient.out q) = q := Quotient.out_eq q
        have hq : QuotientGroup.mk (s := K) (x * Quotient.out q) =
            QuotientGroup.mk (s := K) (Quotient.out q) := by
          rw [← h1] at hfix
          exact hfix
        rw [QuotientGroup.eq] at hq
        have hinv := K.inv_mem hq
        have hsimp : ((x * Quotient.out q)⁻¹ * Quotient.out q)⁻¹ =
            (Quotient.out q)⁻¹ * x * Quotient.out q := by group
        rwa [hsimp] at hinv
      · intro hx
        rw [MonoidHom.mem_ker]
        ext q
        have hmem : (Quotient.out q)⁻¹ * x * Quotient.out q ∈ K := hx q
        have hinv : (Quotient.out q)⁻¹ * (x * Quotient.out q) ∈ K := by
          simpa [mul_assoc] using hmem
        have hmk : QuotientGroup.mk (s := K) (Quotient.out q) =
            QuotientGroup.mk (s := K) (x * Quotient.out q) :=
          QuotientGroup.eq.mpr hinv
        have hout := Quotient.out_eq q
        change x • q = q
        rw [← hout]
        exact hmk.symm
    rw [heq]
    exact isOpen_iInter_of_finite fun q =>
      hK_open.preimage ((Continuous.mul continuous_id continuous_const).comp
        (Continuous.mul continuous_const continuous_id))
  -- Step 2: Restrict `mK` on `K` to a left-invariant mean `mN` on `N`.
  rcases hK_am with ⟨_, mK, hmK_one, hmK_pos, hmK_inv⟩
  let N_in_K : Subgroup K := N.subgroupOf K
  have hN_in_K_open : IsOpen (N_in_K : Set K) := hN_open.preimage continuous_subtype_val
  let projN_val : K → H := fun k => k.1 * (Quotient.out (QuotientGroup.mk (s := N_in_K) k)).1⁻¹
  have hprojN_mem : ∀ k : K, projN_val k ∈ N := by
    intro k
    have hrel : QuotientGroup.mk (s := N_in_K) (Quotient.out (QuotientGroup.mk (s := N_in_K) k)) =
        QuotientGroup.mk (s := N_in_K) k := Quotient.out_eq _
    rw [QuotientGroup.eq] at hrel
    have hmem : (Quotient.out (QuotientGroup.mk (s := N_in_K) k)).1⁻¹ * k.1 ∈ N := hrel
    have hconj := hN_norm.conj_mem _ hmem (Quotient.out (QuotientGroup.mk (s := N_in_K) k)).1
    have heq : (Quotient.out (QuotientGroup.mk (s := N_in_K) k)).1 *
        ((Quotient.out (QuotientGroup.mk (s := N_in_K) k)).1⁻¹ * k.1) *
        (Quotient.out (QuotientGroup.mk (s := N_in_K) k)).1⁻¹ = projN_val k := by
      dsimp only [projN_val]; group
    rwa [heq] at hconj
  let projN : K → N := fun k => ⟨projN_val k, hprojN_mem k⟩
  have hprojN_cont : Continuous projN := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro k₀
    have hcos_open : IsOpen ((fun k : K => k₀⁻¹ * k) ⁻¹' (N_in_K : Set K)) :=
      hN_in_K_open.preimage (Continuous.mul continuous_const continuous_id)
    have hcos_mem : k₀ ∈ (fun k : K => k₀⁻¹ * k) ⁻¹' (N_in_K : Set K) := by
      show k₀⁻¹ * k₀ ∈ N_in_K
      rw [inv_mul_cancel]
      exact N_in_K.one_mem
    have hcont_loc : Continuous (fun k : K => k.1 * (Quotient.out (QuotientGroup.mk (s := N_in_K) k₀)).1⁻¹) :=
      (Continuous.mul continuous_id continuous_const).comp continuous_subtype_val
    have hev : projN_val =ᶠ[nhds k₀]
        (fun k : K => k.1 * (Quotient.out (QuotientGroup.mk (s := N_in_K) k₀)).1⁻¹) := by
      filter_upwards [hcos_open.mem_nhds hcos_mem] with k hk
      have hq : QuotientGroup.mk (s := N_in_K) k = QuotientGroup.mk (s := N_in_K) k₀ := by
        symm; exact QuotientGroup.eq.mpr hk
      simp [projN_val, hq]
    exact hcont_loc.continuousAt.congr hev.symm
  have hprojN_equiv : ∀ (n : N) (k : K),
      projN (⟨n.1, hNK n.2⟩ * k) = n * projN k := by
    intro n k
    have hq : QuotientGroup.mk (s := N_in_K) (⟨n.1, hNK n.2⟩ * k) =
        QuotientGroup.mk (s := N_in_K) k := by
      rw [QuotientGroup.eq]
      change (⟨n.1, hNK n.2⟩ * k : K)⁻¹.1 * k.1 ∈ N
      have heq : (⟨n.1, hNK n.2⟩ * k : K)⁻¹.1 * k.1 = k.1⁻¹ * n.1⁻¹ * k.1 := by
        simp [mul_assoc]
      rw [heq]
      have := hN_norm.conj_mem _ (N.inv_mem n.2) k.1⁻¹
      simpa [mul_assoc] using this
    apply Subtype.ext
    simp [projN, projN_val, hq, mul_assoc]
  let extMap : (N →ᵇ ℂ) →ₗ[ℂ] (K →ᵇ ℂ) :=
    { toFun := fun f => f.compContinuous ⟨projN, hprojN_cont⟩
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  let mN : (N →ᵇ ℂ) →ₗ[ℂ] ℂ := mK.comp extMap
  have hmN_one : mN (BoundedContinuousFunction.const N 1) = 1 := by
    have : extMap (BoundedContinuousFunction.const N 1) = BoundedContinuousFunction.const K 1 := by
      ext _; rfl
    simp [mN, this, hmK_one]
  have hmN_pos : ∀ f : N →ᵇ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      0 ≤ (mN f).re ∧ (mN f).im = 0 := fun f hf => hmK_pos (extMap f) (fun k => hf (projN k))
  have hmN_inv : ∀ (n : N) (f : N →ᵇ ℂ) (hl : Continuous (fun x : N => n⁻¹ * x)),
      mN (leftTranslateTop n f hl) = mN f := by
    intro n f hl
    have hlK : Continuous (fun k : K => (⟨n.1, hNK n.2⟩ : K)⁻¹ * k) :=
      Continuous.mul continuous_const continuous_id
    have heq : extMap (leftTranslateTop n f hl) =
        leftTranslateTop (⟨n.1, hNK n.2⟩ : K) (extMap f) hlK := by
      ext k
      change f (n⁻¹ * projN k) = f (projN ((⟨n.1, hNK n.2⟩ : K)⁻¹ * k))
      have hinv_eq : (⟨n.1, hNK n.2⟩ : K)⁻¹ = ⟨n⁻¹.1, hNK n⁻¹.2⟩ := rfl
      rw [hinv_eq, hprojN_equiv n⁻¹ k]
    change mK (extMap (leftTranslateTop n f hl)) = mK (extMap f)
    rw [heq, hmK_inv _ _ hlK]
  -- Step 3: Average `mN` over the finite quotient `H ⧸ N`.
  let : Fintype (H ⧸ N) := Fintype.ofFinite (H ⧸ N)
  let rep : (H ⧸ N) → H := Quotient.out
  let sliceMap (q : H ⧸ N) : (H →ᵇ ℂ) →ₗ[ℂ] (N →ᵇ ℂ) :=
    { toFun := fun f => f.compContinuous
        ⟨fun n : N => rep q * n.1,
          (Continuous.mul continuous_const continuous_id).comp continuous_subtype_val⟩
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  have hcard_pos : (0 : ℝ) < (Fintype.card (H ⧸ N) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : H ⧸ N)⟩
  let invCard : ℂ := ((Fintype.card (H ⧸ N) : ℂ))⁻¹
  let mH : (H →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => invCard * ∑ q : H ⧸ N, mN (sliceMap q f)
      map_add' := fun f g => by
        simp only [map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f => by
        simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  refine ⟨inferInstance, mH, ?_, ?_, ?_⟩
  · have hsum : (∑ q : H ⧸ N, mN (sliceMap q (BoundedContinuousFunction.const H 1))) =
        (Fintype.card (H ⧸ N) : ℂ) := by
      have h1 : ∀ q : H ⧸ N,
          sliceMap q (BoundedContinuousFunction.const H 1) = BoundedContinuousFunction.const N 1 := by
        intro q; ext _; rfl
      simp [h1, hmN_one]
    dsimp only [mH, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum]
    have hne : (Fintype.card (H ⧸ N) : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
    exact inv_mul_cancel₀ hne
  · intro f hf
    have hterm : ∀ q : H ⧸ N,
        0 ≤ (mN (sliceMap q f)).re ∧ (mN (sliceMap q f)).im = 0 :=
      fun q => hmN_pos (sliceMap q f) (fun n => hf (rep q * n.1))
    have hsum_re : 0 ≤ (∑ q : H ⧸ N, mN (sliceMap q f)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun q _ => (hterm q).1
    have hsum_im : (∑ q : H ⧸ N, mN (sliceMap q f)).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun q _ => (hterm q).2
    have hinv_re : invCard.re = ((Fintype.card (H ⧸ N) : ℝ))⁻¹ := by simp [invCard]
    have hinv_im : invCard.im = 0 := by simp [invCard]
    dsimp only [mH, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Complex.mul_re, Complex.mul_im, hinv_re, hinv_im, hsum_im]
    exact ⟨by nlinarith [inv_nonneg.mpr hcard_pos.le], by ring⟩
  · intro h f hl
    dsimp only [mH, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    let σ : (H ⧸ N) ≃ (H ⧸ N) :=
      { toFun := fun q => QuotientGroup.mk (h⁻¹ * rep q)
        invFun := fun q => QuotientGroup.mk (h * rep q)
        left_inv := fun q => by
          dsimp only
          have h1 : QuotientGroup.mk (s := N) (rep (QuotientGroup.mk (h⁻¹ * rep q))) =
              QuotientGroup.mk (h⁻¹ * rep q) := Quotient.out_eq _
          have h2 : QuotientGroup.mk (s := N) (h * rep (QuotientGroup.mk (h⁻¹ * rep q))) =
              QuotientGroup.mk (h * (h⁻¹ * rep q)) := by
            rw [QuotientGroup.eq] at h1 ⊢
            have heq : (h * rep (QuotientGroup.mk (h⁻¹ * rep q)))⁻¹ * (h * (h⁻¹ * rep q)) =
                (rep (QuotientGroup.mk (h⁻¹ * rep q)))⁻¹ * (h⁻¹ * rep q) := by group
            rwa [heq]
          rw [h2, mul_inv_cancel_left]
          exact Quotient.out_eq q
        right_inv := fun q => by
          dsimp only
          have h1 : QuotientGroup.mk (s := N) (rep (QuotientGroup.mk (h * rep q))) =
              QuotientGroup.mk (h * rep q) := Quotient.out_eq _
          have h2 : QuotientGroup.mk (s := N) (h⁻¹ * rep (QuotientGroup.mk (h * rep q))) =
              QuotientGroup.mk (h⁻¹ * (h * rep q)) := by
            rw [QuotientGroup.eq] at h1 ⊢
            have heq : (h⁻¹ * rep (QuotientGroup.mk (h * rep q)))⁻¹ * (h⁻¹ * (h * rep q)) =
                (rep (QuotientGroup.mk (h * rep q)))⁻¹ * (h * rep q) := by group
            rwa [heq]
          rw [h2, inv_mul_cancel_left]
          exact Quotient.out_eq q }
    rw [← Equiv.sum_comp σ (fun q => mN (sliceMap q f))]
    apply Finset.sum_congr rfl
    intro q _
    have hmem_n : (rep (σ q))⁻¹ * (h⁻¹ * rep q) ∈ N := by
      have hrel : QuotientGroup.mk (s := N) (rep (σ q)) = QuotientGroup.mk (h⁻¹ * rep q) :=
        Quotient.out_eq (σ q)
      rwa [QuotientGroup.eq] at hrel
    let n₀ : N := ⟨(rep (σ q))⁻¹ * (h⁻¹ * rep q), hmem_n⟩
    have hlN : Continuous (fun x : N => (n₀⁻¹)⁻¹ * x) :=
      Continuous.mul continuous_const continuous_id
    have hslice_eq : sliceMap q (leftTranslateTop h f hl) =
        leftTranslateTop n₀⁻¹ (sliceMap (σ q) f) hlN := by
      ext x
      change f (h⁻¹ * (rep q * x.1)) = f (rep (σ q) * ((n₀⁻¹)⁻¹ * x).1)
      simp only [inv_inv, Subgroup.coe_mul, n₀]
      congr 1
      group
    rw [hslice_eq, hmN_inv n₀⁻¹ (sliceMap (σ q) f) hlN]

/-- If `G' ≤ G` has finite index in `G ≤ Is(X)` and `G'` has amenable closure in `Is(X)`,
then `G` has amenable closure in `Is(X)`. -/
lemma hasAmenableClosure_of_finiteIndex {X : Type*} [MetricSpace X] [ProperSpace X]
    {G G' : Subgroup (X ≃ᵢ X)} (hsub : G' ≤ G) (hfi : (G'.subgroupOf G).FiniteIndex)
    (ham : HasAmenableClosure G') : HasAmenableClosure G := by
  let : TopologicalSpace (X ≃ᵢ X) := isometryCompactOpenTopology X
  have : IsTopologicalGroup (X ≃ᵢ X) := isometryCompactOpen_isTopologicalGroup X
  rcases ham with ⟨H', hH'_eq, hH'_am⟩
  let H : Subgroup (X ≃ᵢ X) := G.topologicalClosure
  have hH_eq : (H : Set (X ≃ᵢ X)) = closure (G : Set (X ≃ᵢ X)) := rfl
  have hH'leH : H' ≤ H := by
    intro x hx
    change x ∈ closure (G : Set (X ≃ᵢ X))
    have hx' : x ∈ closure (G' : Set (X ≃ᵢ X)) := hH'_eq ▸ hx
    exact closure_mono hsub hx'
  let K : Subgroup H := H'.subgroupOf H
  have hK_cl : IsClosed (K : Set H) := by
    have hclH' : IsClosed (H' : Set (X ≃ᵢ X)) := hH'_eq ▸ isClosed_closure
    exact hclH'.preimage continuous_subtype_val
  have hK_fi : K.FiniteIndex := by
    have : Finite (G ⧸ G'.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
    have hcov : (H : Set (X ≃ᵢ X)) ⊆
        ⋃ q : G ⧸ G'.subgroupOf G,
          ((fun x : X ≃ᵢ X => (Quotient.out q).1 * x) '' (H' : Set (X ≃ᵢ X))) := by
      have hG_cov : (G : Set (X ≃ᵢ X)) ⊆
          ⋃ q : G ⧸ G'.subgroupOf G,
            ((fun x : X ≃ᵢ X => (Quotient.out q).1 * x) '' (H' : Set (X ≃ᵢ X))) := by
        intro g hg
        simp only [Set.mem_iUnion, Set.mem_image]
        refine ⟨QuotientGroup.mk (⟨g, hg⟩ : G), ?_⟩
        have hrel : QuotientGroup.mk (s := G'.subgroupOf G)
              (Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) (⟨g, hg⟩ : G))) =
            QuotientGroup.mk (s := G'.subgroupOf G) (⟨g, hg⟩ : G) := Quotient.out_eq _
        rw [QuotientGroup.eq] at hrel
        have hmemG' : (Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) (⟨g, hg⟩ : G))).1⁻¹ * g ∈ G' := hrel
        have hmemH' : (Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) (⟨g, hg⟩ : G))).1⁻¹ * g ∈
            (H' : Set (X ≃ᵢ X)) := by
          rw [hH'_eq]
          exact subset_closure hmemG'
        exact ⟨_, hmemH', mul_inv_cancel_left _ _⟩
      have hcl_union : IsClosed (⋃ q : G ⧸ G'.subgroupOf G,
          ((fun x : X ≃ᵢ X => (Quotient.out q).1 * x) '' (H' : Set (X ≃ᵢ X)))) :=
        isClosed_iUnion_of_finite fun q =>
          (Homeomorph.mulLeft (Quotient.out q).1).isClosed_image.mpr (hH'_eq ▸ isClosed_closure)
      exact closure_minimal hG_cov hcl_union
    let f : (G ⧸ G'.subgroupOf G) → (H ⧸ K) := fun q =>
      QuotientGroup.mk (s := K) (⟨(Quotient.out q).1, subset_closure (Quotient.out q).2⟩ : H)
    have hf_surj : Function.Surjective f := by
      intro qH
      induction qH using Quotient.inductionOn' with
      | h x =>
        have hx_cov := hcov x.2
        simp only [Set.mem_iUnion, Set.mem_image] at hx_cov
        rcases hx_cov with ⟨q, y, hy, hxy⟩
        refine ⟨q, ?_⟩
        dsimp only [f]
        symm
        rw [QuotientGroup.eq]
        change x.1⁻¹ * (Quotient.out q).1 ∈ H'
        have hy_inv : y⁻¹ ∈ H' := H'.inv_mem hy
        have heq : x.1⁻¹ * (Quotient.out q).1 = y⁻¹ := by
          rw [← hxy]; group
        rwa [heq]
    have : Finite (H ⧸ K) := Finite.of_surjective f hf_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hK_am : IsAmenableTopGroup K := by
    let e : K ≃ₜ H' :=
      { toFun := fun k => ⟨k.1.1, k.2⟩
        invFun := fun y => ⟨⟨y.1, hH'leH y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    rcases hH'_am with ⟨_, m', hm'_one, hm'_pos, hm'_inv⟩
    let pull : (K →ᵇ ℂ) →ₗ[ℂ] (H' →ᵇ ℂ) :=
      { toFun := fun f => f.compContinuous ⟨e.symm, e.symm.continuous⟩
        map_add' := fun _ _ => by ext _; rfl
        map_smul' := fun _ _ => by ext _; rfl }
    refine ⟨inferInstance, m'.comp pull, ?_, ?_, ?_⟩
    · have : pull (BoundedContinuousFunction.const K 1) = BoundedContinuousFunction.const H' 1 := by
        ext _; rfl
      simp [this, hm'_one]
    · intro f hf
      exact hm'_pos (pull f) (fun y => hf (e.symm y))
    · intro k f hl
      have hl' : Continuous (fun y : H' => (e k)⁻¹ * y) :=
        Continuous.mul continuous_const continuous_id
      have heq : pull (leftTranslateTop k f hl) = leftTranslateTop (e k) (pull f) hl' := by
        ext y
        change f (k⁻¹ * e.symm y) = f (e.symm ((e k)⁻¹ * y))
        congr 1
      change m' (pull (leftTranslateTop k f hl)) = m' (pull f)
      rw [heq, hm'_inv (e k) (pull f) hl']
  exact ⟨H, hH_eq, isAmenableTopGroup_of_closed_finiteIndex K hK_cl hK_am⟩

/-! ### Section 4.4: Proposition 4.4 and Theorem 1.1 -/

/-- Proposition 4.4: For an irreducible unbounded proper CAT(0) space `Y` with a cocompact minimal
isometric action of `G` such that no finite-index subgroup fixes a point of `∂Y`, the acting group
`G` contains a nonabelian free subgroup `F₂`. -/
theorem proposition_4_4_factor {G Y : Type u} [Group G] [MetricSpace Y] [ProperSpace Y]
    [MulAction G Y] (o : Y) (hcat : IsCAT0 Y)
    (hirr : IsIrreducibleMetric Y)
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hcoc : IsCocompactAction G Y) (hmin : IsMinimalAction G Y)
    (hnofix : ∀ H : Subgroup G, H.FiniteIndex → ¬ FixesBoundaryPoint H o)
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (hcls : CLS26NonDiscreteCore.{u})
    (hB : SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    ContainsFreeSubgroup2 G := by
  by_cases hrank1 : ∃ g : G, IsRankOneIsometry Y g
  · exact lemma_4_2_rankone o hcat hcoc.1 hrank1 hnofix
      (hpub4.ballmann_north_south Y o hcat hcoc.1)
  · have hnofixG : ¬ FixesBoundaryPoint G o := by
      intro hfix
      apply hnofix ⊤ (finiteIndex_top_sub G)
      rcases hfix with ⟨ξ, hξ⟩
      exact ⟨ξ, fun g => hξ g.1⟩
    have hbdry := theorem_1_4_proof o hcat hunb hcoc hnofixG hrank1 hpub2 hcls
    rcases hbdry with hjoin | hbuild
    · exfalso
      have hbm : IsBoundaryMinimal Y o :=
        hpub2.boundary_minimal_of_minimal_cocompact o hcat hcoc hmin
      exact lemma_4_3_join o hcat hunb hcoc hmin hjoin hbm
        (hpub4.cm15_antipode_exists Y o hcat hunb hcoc)
        (hpub4.cm09_minimal_core_splitting Y o hcat) hirr
    · have hlim : HasFullLimitSet G o := cocompact_hasFullLimitSet hcat hcoc o
      have h15 := Building.theorem_1_5_proof hcat hcoc.1 o
        (isThickSphericalBuilding_of_irreducible hbuild) hlim hB
      rcases h15 with hfix | hfree
      · exact False.elim (hnofixG hfix)
      · exact hfree

/-- Theorem 1.1: The weak Tits alternative for CAT(0) groups. -/
theorem theorem_1_1_proof {Γ X : Type u} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (hcls : CLS26NonDiscreteCore.{u})
    (hB : ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y] (o : Y), IsCAT0 Y →
      SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    IsVirtuallyAbelian Γ ∨ ContainsFreeSubgroup2 Γ := by
  by_cases hbdd : Bornology.IsBounded (Set.univ : Set X)
  · have : Finite Γ := finite_of_geometric_bounded hact hbdd
    exact Or.inl isVirtuallyAbelian_of_finite
  · have hcoc : IsCocompactAction Γ X := ⟨hact.2.1, hact.2.2.2⟩
    rcases lemma_4_1_splitting hact.1 hcoc hbdd hpub4 with ⟨_, hflat⟩ | hfactor
    · rcases hflat hact with ⟨m, act, hgeomE⟩
      exact Or.inl (@Section4PublishedInputs.bieberbach hpub4 Γ _ m act hgeomE)
    · rcases hfactor with ⟨Y, hMY, hPY, y₀, G₀, G₁, hG₁, hact₁, φ, _, hsurj,
        hcatY, hirrY, hunbY, hcocY, hminY, _, hnofixY⟩
      have hfree1 : ContainsFreeSubgroup2 G₁ :=
        proposition_4_4_factor y₀ hcatY hirrY hunbY hcocY hminY (hnofixY hact)
          hpub2 hpub4 hcls (hB Y y₀ hcatY)
      exact Or.inr (containsFreeSubgroup2_of_subgroup G₀
        (containsFreeSubgroup2_of_surj φ hsurj hfree1))

/-- Theorem 1.1 for irreducible spaces with minimal geometric action, proved directly from the
principal boundary-alternative implication of printed discrete `[CLS26b, Theorem 1]`
(`arXiv:2612.35211v1`, §1; zero Section 2.4 non-discrete adaptations assumed, and no extra `hnofix`
hypothesis needed — both `X ≃ᵢ ℝ` and non-Euclidean factors are handled cleanly!). -/
theorem theorem_1_1_irreducible_proof {Γ X : Type u} [Group Γ] [MetricSpace X] [ProperSpace X]
    (o : X) [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hirr : IsIrreducibleMetric X)
    (hmin : IsMinimalAction Γ X)
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (hcls1 : CLS26bTheorem1Discrete X o)
    (hB : SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    IsVirtuallyAbelian Γ ∨ ContainsFreeSubgroup2 Γ := by
  have : Nonempty X := ⟨o⟩
  by_cases hbdd : Bornology.IsBounded (Set.univ : Set X)
  · have : Finite Γ := finite_of_geometric_bounded hact hbdd
    exact Or.inl isVirtuallyAbelian_of_finite
  · by_cases hreal : Nonempty (X ≃ᵢ ℝ)
    · rcases hreal with ⟨eR⟩
      let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵢ X :=
        ({ toFun := fun v => v 0
           invFun := fun r => EuclideanSpace.single 0 r
           left_inv := fun v => by ext i; fin_cases i; simp
           right_inv := fun r => by simp
           isometry_toFun := Isometry.of_dist_eq fun u v => by
             rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs] } :
          EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ).trans eR.symm
      obtain ⟨actE, hgeomE⟩ := isGeometricAction_of_isometryEquiv e1 hact
      exact Or.inl (@Section4PublishedInputs.bieberbach hpub4 Γ _ 1 actE hgeomE)
    · have hcoc : IsCocompactAction Γ X := ⟨hact.2.1, hact.2.2.2⟩
      have hnt : Nontrivial X := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        apply hbdd
        rw [Metric.isBounded_iff]
        exact ⟨0, fun x _ y _ => by rw [Subsingleton.elim x y, dist_self]⟩
      have hbm : ∀ x₀ : X, IsBoundaryMinimal X x₀ :=
        fun x₀ => hpub2.boundary_minimal_of_minimal_cocompact x₀ hact.1 hcoc hmin
      have hnofix : ∀ H : Subgroup Γ, H.FiniteIndex → ¬ FixesBoundaryPoint H o := by
        intro H hHfi hfix
        rcases hfix with ⟨ξ, hξ⟩
        have hgeomH : IsGeometricAction H X := isGeometricAction_of_finiteIndex hact hHfi
        have hminH : IsMinimalAction H X := finiteIndex_minimal hact.1 hcoc hbm hHfi
        let Φ : (EuclideanSpace ℝ (Fin 0) × (∀ _ : Fin 1, X)) ≃ X :=
          { toFun := fun p => p.2 0
            invFun := fun x => (0, fun _ => x)
            left_inv := fun p => by
              apply Prod.ext
              · exact Subsingleton.elim _ _
              · ext i; fin_cases i; rfl
            right_inv := fun _ => rfl }
        have hΦ_dist : ∀ p q : EuclideanSpace ℝ (Fin 0) × (∀ _ : Fin 1, X),
            dist (Φ p) (Φ q) =
              Real.sqrt (dist p.1 q.1 ^ 2 + ∑ i : Fin 1, dist (p.2 i) (q.2 i) ^ 2) := by
          intro p q
          have hpq1 : dist p.1 q.1 = 0 := by rw [Subsingleton.elim p.1 q.1, dist_self]
          simp [Φ, hpq1, Real.sqrt_sq dist_nonneg]
        refine hpub4.cm13_no_factor_fixed_point X hact.1 hgeomH hminH
          0 1 (fun _ => X) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => ⟨o⟩)
          (fun _ => ⟨hact.1, hirr, hnt, hreal⟩) Φ hΦ_dist 0 o ξ (fun h => ?_) (fun h gF hgF => ?_)
        · let isoH : X ≃ᵢ X :=
            { toFun := fun x => h • x
              invFun := fun x => h⁻¹ • x
              left_inv := fun x => inv_smul_smul h x
              right_inv := fun x => smul_inv_smul h x
              isometry_toFun := hgeomH.2.1 h }
          refine ⟨IsometryEquiv.refl _, fun _ => isoH, fun p => rfl⟩
        · have hgF_eq : ∀ x : X, gF x = h • x := fun x => (hgF (0, fun _ => x)).symm
          obtain ⟨C, hC⟩ := hξ h
          exact ⟨C, fun t => by rw [hgF_eq (ξ t)]; exact hC t⟩
      by_cases hrank1 : ∃ g : Γ, IsRankOneIsometry X g
      · exact Or.inr (lemma_4_2_rankone o hact.1 hact.2.1 hrank1 hnofix
          (hpub4.ballmann_north_south X o hact.1 hact.2.1))
      · rcases hcls1 hact.1 hbdd hact hrank1 with hjoin | hbuild
        · exfalso
          exact lemma_4_3_join o hact.1 hbdd hcoc hmin hjoin (hbm o)
            (hpub4.cm15_antipode_exists X o hact.1 hbdd hcoc)
            (hpub4.cm09_minimal_core_splitting X o hact.1) hirr
        · have hlim : HasFullLimitSet Γ o := cocompact_hasFullLimitSet hact.1 hcoc o
          have h15 := Building.theorem_1_5_proof hact.1 hact.2.1 o
            (isThickSphericalBuilding_of_irreducible hbuild) hlim hB
          rcases h15 with hfix | hfree
          · exfalso
            apply hnofix ⊤ (finiteIndex_top_sub Γ)
            rcases hfix with ⟨ξ, hξ⟩
            exact ⟨ξ, fun g => hξ g.1⟩
          · exact Or.inr hfree

/-! ### Section 5: Proposition 5.1 and Theorem 1.2 -/

/-- Proposition 5.1: Let `G` act cocompactly by isometries on a proper CAT(0) space `Y`, and
suppose no finite-index subgroup of `G` fixes a point of `∂Y`. Then `G` contains `F₂` or
preserves a flat in `Y`. -/
theorem proposition_5_1_nofixed {G Y : Type u} [Group G] [MetricSpace Y] [ProperSpace Y]
    [Nonempty Y] [MulAction G Y] (hcat : IsCAT0 Y) (hcoc : IsCocompactAction G Y)
    (hnofix : ∀ (o : Y) (H : Subgroup G), H.FiniteIndex → ¬ FixesBoundaryPoint H o)
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (hcls : CLS26NonDiscreteCore.{u})
    (hB : ∀ (Z : Type u) [MetricSpace Z] [ProperSpace Z] (o : Z), IsCAT0 Z →
      SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    ContainsFreeSubgroup2 G ∨ PreservesFlat G Y := by
  by_cases hbdd : Bornology.IsBounded (Set.univ : Set Y)
  · rcases bounded_cat0_fixed_point hcat hcoc.1 hbdd with ⟨x₀, hx₀⟩
    refine Or.inr ⟨0, fun _ => x₀, ?_, ?_⟩
    · intro u v
      have huv : u = v := Subsingleton.elim u v
      simp [huv]
    · rintro g x ⟨_, rfl⟩
      exact ⟨0, (hx₀ g).symm⟩
  · rcases lemma_4_1_splitting hcat hcoc hbdd hpub4 with ⟨hflat, _⟩ | hfactor
    · exact Or.inr hflat
    · rcases hfactor with ⟨Z, hMZ, hPZ, z₀, G₀, G₁, hG₁, hact₁, φ, _, hsurj,
        hcatZ, hirrZ, hunbZ, hcocZ, hminZ, hnofixZ, _⟩
      have hfree1 : ContainsFreeSubgroup2 G₁ :=
        proposition_4_4_factor z₀ hcatZ hirrZ hunbZ hcocZ hminZ (hnofixZ hnofix)
          hpub2 hpub4 hcls (hB Z z₀ hcatZ)
      exact Or.inl (containsFreeSubgroup2_of_subgroup G₀
        (containsFreeSubgroup2_of_surj φ hsurj hfree1))

/-- Theorem 1.2: A subgroup `G ≤ Is(X)` acting cocompactly on a nonempty proper CAT(0) space `X`
contains a nonabelian free subgroup or has amenable closure in `Is(X)`. -/
theorem theorem_1_2_proof {X : Type u} [MetricSpace X] [ProperSpace X] [Nonempty X]
    (hcat : IsCAT0 X) (G : Subgroup (X ≃ᵢ X))
    (hcoc : @IsCocompactAction G X _ _ (isometrySubgroupMulAction G))
    (hpub2 : BoundaryPublishedInputs.{u})
    (hpub4 : Section4PublishedInputs.{u})
    (htrans : TransverseSpaceInputs X)
    (hcls : CLS26NonDiscreteCore.{u})
    (hB : ∀ (Z : Type u) [MetricSpace Z] [ProperSpace Z] (o : Z), IsCAT0 Z →
      SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    ContainsFreeSubgroup2 G ∨ HasAmenableClosure G := by
  let ValidDepth (k : ℕ) : Prop :=
    ∃ (G' : Subgroup (X ≃ᵢ X)) (_ : G' ≤ G) (_ : (G'.subgroupOf G).FiniteIndex)
      (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (_ : Nonempty Y)
      (actY : MulAction G' Y),
      RefiningSequence X k G' Y actY ∧
      IsCAT0 Y ∧
      @IsCocompactAction G' Y _ _ actY
  have h0 : ValidDepth 0 :=
    ⟨G, le_rfl, by rw [Subgroup.subgroupOf_self]; exact finiteIndex_top_sub G,
      X, inferInstance, inferInstance, inferInstance, isometrySubgroupMulAction G,
      RefiningSequence.base G, hcat, hcoc⟩
  rcases htrans.depth_bound with ⟨Kmax, hKmax⟩
  have hbdd : ∀ k, ValidDepth k → k ≤ Kmax := by
    rintro k ⟨G', _, _, Y, _, _, _, actY, href, _, _⟩
    exact hKmax href
  have hex_max : ∃ k, ValidDepth k ∧ ∀ m, ValidDepth m → m ≤ k := by
    classical
    let S : Finset ℕ := (Finset.range (Kmax + 1)).filter (fun k => ValidDepth k)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), h0⟩⟩
    refine ⟨S.max' hS_ne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    · intro m hm
      exact Finset.le_max' S m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd m hm)), hm⟩)
  rcases hex_max with ⟨k, ⟨G', hG'le, hG'fi, Y, hMY, hPY, hNY, actY, href, hcatY, hcocY⟩, hkmax⟩
  let := actY
  have hnofixY : ∀ (o : Y) (H : Subgroup G'), H.FiniteIndex → ¬ FixesBoundaryPoint H o := by
    intro o H hHfi hfix
    rcases hfix with ⟨ξ, hξ⟩
    let G'' : Subgroup (X ≃ᵢ X) := H.map G'.subtype
    have hG''leG' : G'' ≤ G' := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    have hG''leG : G'' ≤ G := hG''leG'.trans hG'le
    have hG''fiG' : (G''.subgroupOf G').FiniteIndex := by
      have heq : G''.subgroupOf G' = H := by
        ext y
        simp [G'', Subgroup.mem_subgroupOf, Subgroup.mem_map]
      rw [heq]; exact hHfi
    have hG''fiG : (G''.subgroupOf G).FiniteIndex := by
      have : Finite (G ⧸ G'.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite (G' ⧸ G''.subgroupOf G') := Subgroup.finite_quotient_of_finiteIndex
      let e : (G ⧸ G''.subgroupOf G) → (G ⧸ G'.subgroupOf G) × (G' ⧸ G''.subgroupOf G') :=
        fun q =>
          let g : G := Quotient.out q
          let r : G := Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) g)
          let hrel : r⁻¹ * g ∈ G'.subgroupOf G := by
            have h1 : QuotientGroup.mk (s := G'.subgroupOf G) r =
                QuotientGroup.mk (s := G'.subgroupOf G) g := Quotient.out_eq _
            rwa [QuotientGroup.eq] at h1
          (QuotientGroup.mk (s := G'.subgroupOf G) g,
            QuotientGroup.mk (s := G''.subgroupOf G') (⟨(r⁻¹ * g).1, hrel⟩ : G'))
      have he_inj : Function.Injective e := by
        intro q₁ q₂ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only [e] at h1 h2
        set g₁ : G := Quotient.out q₁
        set g₂ : G := Quotient.out q₂
        have hr_eq : Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) g₁) =
            Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) g₂) := congrArg Quotient.out h1
        set r : G := Quotient.out (QuotientGroup.mk (s := G'.subgroupOf G) g₁)
        have h2' : QuotientGroup.mk (s := G''.subgroupOf G') (⟨(r⁻¹ * g₁).1, by
              have hrel : QuotientGroup.mk (s := G'.subgroupOf G) r =
                  QuotientGroup.mk (s := G'.subgroupOf G) g₁ := Quotient.out_eq _
              rwa [QuotientGroup.eq] at hrel⟩ : G') =
            QuotientGroup.mk (s := G''.subgroupOf G') (⟨(r⁻¹ * g₂).1, by
              have hrel : QuotientGroup.mk (s := G'.subgroupOf G) r =
                  QuotientGroup.mk (s := G'.subgroupOf G) g₂ := by rw [hr_eq]; exact Quotient.out_eq _
              rwa [QuotientGroup.eq] at hrel⟩ : G') := by
          simpa [← hr_eq] using h2
        rw [QuotientGroup.eq] at h2'
        have hmem : g₁⁻¹ * g₂ ∈ G''.subgroupOf G := by
          change (g₁⁻¹ * g₂).1 ∈ G''
          have hmem' : (r⁻¹ * g₁).1⁻¹ * (r⁻¹ * g₂).1 ∈ G'' := h2'
          have hsimp : (r⁻¹ * g₁).1⁻¹ * (r⁻¹ * g₂).1 = (g₁⁻¹ * g₂).1 := by
            simp [mul_assoc]
          rwa [hsimp] at hmem'
        have hqeq : QuotientGroup.mk (s := G''.subgroupOf G) g₁ =
            QuotientGroup.mk (s := G''.subgroupOf G) g₂ :=
          QuotientGroup.eq.mpr hmem
        have hq1 : QuotientGroup.mk (s := G''.subgroupOf G) g₁ = q₁ := Quotient.out_eq q₁
        have hq2 : QuotientGroup.mk (s := G''.subgroupOf G) g₂ = q₂ := Quotient.out_eq q₂
        exact hq1.symm.trans (hqeq.trans hq2)
      have : Finite (G ⧸ G''.subgroupOf G) := Finite.of_injective e he_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    have hcoc'' : @IsCocompactAction G'' Y _ _ (MulAction.compHom Y (Subgroup.inclusion hG''leG')) := by
      let := MulAction.compHom Y (Subgroup.inclusion hG''leG')
      refine ⟨fun g => hcocY.1 ⟨g.1, hG''leG' g.2⟩, ?_⟩
      rcases hcocY.2 with ⟨K, hK, hcov⟩
      have : Finite (G' ⧸ G''.subgroupOf G') := Subgroup.finite_quotient_of_finiteIndex
      let : Fintype (G' ⧸ G''.subgroupOf G') := Fintype.ofFinite _
      let K' : Set Y := ⋃ q : G' ⧸ G''.subgroupOf G',
        (fun y : Y => (Quotient.out q)⁻¹ • y) '' K
      refine ⟨K', isCompact_iUnion fun q => hK.image (hcocY.1 _).continuous, ?_⟩
      intro y
      rcases hcov y with ⟨g, k, hk, rfl⟩
      set r : G' := Quotient.out (QuotientGroup.mk (s := G''.subgroupOf G') g⁻¹)
      have hrel : r⁻¹ * g⁻¹ ∈ G''.subgroupOf G' := by
        have h1 : QuotientGroup.mk (s := G''.subgroupOf G') r =
            QuotientGroup.mk (s := G''.subgroupOf G') g⁻¹ := Quotient.out_eq _
        rwa [QuotientGroup.eq] at h1
      have hmem : (g * r).1 ∈ G'' := by
        have hinv := (G''.subgroupOf G').inv_mem hrel
        have heq : (r⁻¹ * g⁻¹)⁻¹ = g * r := by group
        rw [heq] at hinv
        exact hinv
      refine ⟨⟨(g * r).1, hmem⟩, r⁻¹ • k, ?_, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨QuotientGroup.mk (s := G''.subgroupOf G') g⁻¹, k, hk, rfl⟩
      · change (⟨(g * r).1, hG''leG' hmem⟩ : G') • (r⁻¹ • k) = g • k
        rw [← mul_smul]
        have : (⟨(g * r).1, hG''leG' hmem⟩ : G') * r⁻¹ = g := by
          apply Subtype.ext; simp [mul_assoc]
        rw [this]
    have hfix'' : ∀ h : G'', ∃ C : ℝ, ∀ t : NNReal,
        dist (ξ t) ((⟨h.1, hG''leG' h.2⟩ : G') • ξ t) ≤ C := by
      rintro ⟨x, y, hy, rfl⟩
      exact hξ ⟨y, hy⟩
    rcases htrans.transverse_exists href hcatY hcocY G'' hG''leG' o ξ hfix'' hcoc'' with
      ⟨Y', hMY', hPY', hNY', actY', htr, hcatY', hcocY'⟩
    have hstep : RefiningSequence X (k + 1) G'' Y' actY' :=
      RefiningSequence.step href G'' hG''leG' o ξ hfix'' Y' actY' htr
    have hvalid : ValidDepth (k + 1) :=
      ⟨G'', hG''leG, hG''fiG, Y', hMY', hPY', hNY', actY', hstep, hcatY', hcocY'⟩
    exact Nat.not_succ_le_self k (hkmax (k + 1) hvalid)
  rcases proposition_5_1_nofixed hcatY hcocY hnofixY hpub2 hpub4 hcls hB with hfree | hflat
  · rcases hfree with ⟨f, hf⟩
    refine Or.inl ⟨(Subgroup.inclusion hG'le).comp f, ?_⟩
    exact (Subgroup.inclusion_injective hG'le).comp hf
  · have ham' : HasAmenableClosure G' := htrans.flat_stabilizer_amenable href hcatY hcocY hflat
    exact Or.inr (hasAmenableClosure_of_finiteIndex hG'le hG'fi ham')

end WeakTitsCAT0.Stage2
