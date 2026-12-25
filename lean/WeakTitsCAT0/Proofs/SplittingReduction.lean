-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.Proofs.VisualBoundary

/-!
# Section 4.1: Minimal Reduction and Product Splitting (Lemma 4.1)

Formalizes:
- `bounded_cat0_fixed_point`: a bounded nonempty proper CAT(0) space has a unique circumcenter
  fixed by every isometry.
- `finite_of_geometric_bounded`: a nonempty bounded proper metric space with a geometric action
  has finite acting group.
- `cocompact_hasFullLimitSet`: every cocompact isometric action on a proper CAT(0) space has full
  limit set `∂X`.
- `lemma_4_1_splitting`: the one-factor splitting reduction of Lemma 4.1 of the paper (Zorn
  minimal `X'`, canonical product splitting `X' ≃ ℝ^m × ∏ F_i`, either `k = 0` Euclidean flat
  or `k ≥ 1` extraction of one irreducible unbounded factor `Y = F 0` with cocompact minimal
  factor action `G₁` and finite-index boundary fixed-point exclusion).
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2

universe u

/-- Every cocompact isometric action on a proper CAT(0) space has full limit set `∂X`. -/
theorem cocompact_hasFullLimitSet {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (hcat : IsCAT0 X) (hcoc : IsCocompactAction G X) (o : X) :
    HasFullLimitSet G o := by
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  obtain ⟨C, hKC⟩ := hK_comp.isBounded.subset_closedBall o
  let R : ℝ := max C 0
  have hR_nonneg : 0 ≤ R := le_max_right C 0
  have hK_dist : ∀ k ∈ K, dist o k ≤ R := fun k hk => by
    rw [dist_comm]
    exact (Metric.mem_closedBall.mp (hKC hk)).trans (le_max_left C 0)
  intro ξ
  choose g k hgk using fun n : ℕ => hK_cov (ξ (n : NNReal))
  have hdist_le : ∀ n : ℕ, dist (g n • o) (ξ (n : NNReal)) ≤ R := fun n => by
    rcases hgk n with ⟨hk_mem, hgk_eq⟩
    rw [← hgk_eq, (hiso (g n)).dist_eq]
    exact hK_dist (k n) hk_mem
  refine ⟨g, (Boundary.tendstoRay_iff_rayProj hcat).mpr ⟨?_, fun r => ?_⟩⟩
  · refine Filter.tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + R)
    refine ⟨N, fun n hn => ?_⟩
    have htri := dist_triangle o (g n • o) (ξ (n : NNReal))
    rw [Boundary.ray_dist_zero, NNReal.coe_natCast] at htri
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [hdist_le n]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((r : ℝ) + R + 1) (2 * (r : ℝ) * R / ε))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hn_gt1 : (r : ℝ) + R + 1 < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have hn_gt2 : 2 * (r : ℝ) * R / ε < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [r.coe_nonneg, hR_nonneg]
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by linarith [hR_nonneg]
    let d_n : ℝ := dist o (g n • o)
    have hdn_ge : (n : ℝ) - R ≤ d_n := by
      have htri := dist_triangle o (g n • o) (ξ (n : NNReal))
      rw [Boundary.ray_dist_zero, NNReal.coe_natCast] at htri
      linarith [hdist_le n]
    have hr_le_dn : (r : ℝ) ≤ d_n := by linarith
    have hdn_pos : 0 < d_n := by linarith [r.coe_nonneg]
    have hdn_diff : |d_n - (n : ℝ)| ≤ R := by
      have h1 : d_n ≤ (n : ℝ) + R := by
        have htri := dist_triangle o (ξ (n : NNReal)) (g n • o)
        rw [Boundary.ray_dist_zero, NNReal.coe_natCast, dist_comm (ξ (n : NNReal))] at htri
        linarith [hdist_le n]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hu : (r : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg r.coe_nonneg hn_pos.le, (div_le_one hn_pos).mpr hr_le_n⟩
    have hseg1 := Boundary.geoSeg_spec hcat o (g n • o)
    have hseg2 := Boundary.seg_of_ray ξ (n : NNReal)
    have hcat_le := Boundary.cat0_dist_le_mul hcat hseg1 hseg2 hu
    have htoNN : Real.toNNReal ((r : ℝ) / (n : ℝ) * (n : ℝ)) = r := by
      rw [div_mul_cancel₀ _ hn_pos.ne', Real.toNNReal_coe]
    have hcat_le' : dist (Boundary.geoSeg hcat o (g n • o) ((r : ℝ) / (n : ℝ))) (ξ r) ≤
        ((r : ℝ) / (n : ℝ)) * R := by
      calc dist (Boundary.geoSeg hcat o (g n • o) ((r : ℝ) / (n : ℝ))) (ξ r)
          = dist (Boundary.geoSeg hcat o (g n • o) ((r : ℝ) / (n : ℝ)))
              (ξ (Real.toNNReal ((r : ℝ) / (n : ℝ) * (n : ℝ)))) := by rw [htoNN]
        _ ≤ ((r : ℝ) / (n : ℝ)) * dist (g n • o) (ξ (n : NNReal)) := hcat_le
        _ ≤ ((r : ℝ) / (n : ℝ)) * R := mul_le_mul_of_nonneg_left (hdist_le n) hu.1
    have hmin : min 1 ((r : ℝ) / d_n) = (r : ℝ) / d_n :=
      min_eq_right ((div_le_one hdn_pos).mpr hr_le_dn)
    have hparam : dist (Boundary.rayProj hcat o (g n • o) r)
        (Boundary.geoSeg hcat o (g n • o) ((r : ℝ) / (n : ℝ))) ≤ ((r : ℝ) / (n : ℝ)) * R := by
      rw [Boundary.rayProj, hmin,
        hseg1.2.2 _ ⟨div_nonneg r.coe_nonneg hdn_pos.le, (div_le_one hdn_pos).mpr hr_le_dn⟩ _ hu]
      have halg : |(r : ℝ) / d_n - (r : ℝ) / (n : ℝ)| * d_n =
          ((r : ℝ) / (n : ℝ)) * |d_n - (n : ℝ)| := by
        have heq : (r : ℝ) / d_n - (r : ℝ) / (n : ℝ) =
            -(((r : ℝ) / (n : ℝ)) * (d_n - (n : ℝ)) / d_n) := by
          field_simp [hdn_pos.ne', hn_pos.ne']; ring
        rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg hu.1, abs_of_pos hdn_pos,
          div_mul_cancel₀ _ hdn_pos.ne']
      rw [halg]
      exact mul_le_mul_of_nonneg_left hdn_diff hu.1
    have hsum : 2 * (((r : ℝ) / (n : ℝ)) * R) < ε := by
      have hmul : 2 * (r : ℝ) * R < ε * (n : ℝ) := by
        have := (div_lt_iff₀ hε).mp hn_gt2; linarith
      have : 2 * (((r : ℝ) / (n : ℝ)) * R) = (2 * (r : ℝ) * R) / (n : ℝ) := by ring
      rw [this]
      exact (div_lt_iff₀ hn_pos).mpr hmul
    calc dist (Boundary.rayProj hcat o (g n • o) r) (ξ r)
        ≤ dist (Boundary.rayProj hcat o (g n • o) r)
            (Boundary.geoSeg hcat o (g n • o) ((r : ℝ) / (n : ℝ))) +
          dist (Boundary.geoSeg hcat o (g n • o) ((r : ℝ) / (n : ℝ))) (ξ r) :=
            dist_triangle _ _ _
      _ ≤ ((r : ℝ) / (n : ℝ)) * R + ((r : ℝ) / (n : ℝ)) * R := add_le_add hparam hcat_le'
      _ = 2 * (((r : ℝ) / (n : ℝ)) * R) := by ring
      _ < ε := hsum

private lemma cat0_midpoint_sq_le {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) (a b c : X) :
    dist (Boundary.geoSeg hcat a b (1 / 2)) c ^ 2 ≤
      (1 / 2) * dist a c ^ 2 + (1 / 2) * dist b c ^ 2 - (1 / 4) * dist a b ^ 2 := by
  have h := hcat.2 a b c (Boundary.geoSeg hcat a b) (Boundary.geoSeg hcat a c)
    (Boundary.geoSeg_spec hcat a b) (Boundary.geoSeg_spec hcat a c)
    (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [(Boundary.geoSeg_spec hcat a c).2.1] at h
  linarith

/-- A bounded nonempty proper CAT(0) space has a unique circumcenter fixed by every isometry. -/
theorem bounded_cat0_fixed_point {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction G X] (hcat : IsCAT0 X)
    (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) :
    ∃ x₀ : X, ∀ g : G, g • x₀ = x₀ := by
  have hcomp : IsCompact (Set.univ : Set X) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_univ hbdd
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hbdd
  let rad : X → ℝ := fun x => ⨆ y : X, dist x y
  have hbdd_rad : ∀ x : X, BddAbove (Set.range fun y : X => dist x y) := fun x =>
    ⟨D, by rintro _ ⟨y, rfl⟩; exact hD trivial trivial⟩
  have hrad_nonneg : ∀ x : X, 0 ≤ rad x := fun x =>
    le_trans (by simp) (le_ciSup (hbdd_rad x) x)
  have hrad_lip : LipschitzWith 1 rad := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
    · refine ciSup_le fun y => ?_
      calc dist x₁ y ≤ dist x₁ x₂ + dist x₂ y := dist_triangle x₁ x₂ y
        _ ≤ dist x₁ x₂ + rad x₂ := add_le_add_right (le_ciSup (hbdd_rad x₂) y) _
    · refine ciSup_le fun y => ?_
      calc dist x₂ y ≤ dist x₂ x₁ + dist x₁ y := dist_triangle x₂ x₁ y
        _ = dist x₁ x₂ + dist x₁ y := by rw [dist_comm x₂ x₁]
        _ ≤ dist x₁ x₂ + rad x₁ := add_le_add_right (le_ciSup (hbdd_rad x₁) y) _
  obtain ⟨x₀, -, hx₀_min⟩ := hcomp.exists_isMinOn Set.univ_nonempty hrad_lip.continuous.continuousOn
  have hmin : ∀ x : X, rad x₀ ≤ rad x := fun x => hx₀_min trivial
  have huniq : ∀ x₁ : X, rad x₁ ≤ rad x₀ → x₁ = x₀ := fun x₁ hx₁ => by
    let m := Boundary.geoSeg hcat x₀ x₁ (1 / 2)
    obtain ⟨c₀, -, hc₀_max⟩ := hcomp.exists_isMaxOn Set.univ_nonempty
      (continuous_const.dist continuous_id).continuousOn (f := fun c => dist m c)
    have hrad_m : rad m ≤ dist m c₀ := ciSup_le fun c => hc₀_max trivial
    have hm_ge : rad x₀ ≤ dist m c₀ := (hmin m).trans hrad_m
    have h0c : dist x₀ c₀ ≤ rad x₀ := le_ciSup (hbdd_rad x₀) c₀
    have h1c : dist x₁ c₀ ≤ rad x₀ := (le_ciSup (hbdd_rad x₁) c₀).trans hx₁
    have hcn := cat0_midpoint_sq_le hcat x₀ x₁ c₀
    have h0_nn : 0 ≤ dist x₀ c₀ := dist_nonneg
    have h1_nn : 0 ≤ dist x₁ c₀ := dist_nonneg
    have hm_nn : 0 ≤ dist m c₀ := dist_nonneg
    have hsq0 : dist x₀ c₀ ^ 2 ≤ rad x₀ ^ 2 :=
      sq_le_sq' (by linarith [hrad_nonneg x₀]) h0c
    have hsq1 : dist x₁ c₀ ^ 2 ≤ rad x₀ ^ 2 :=
      sq_le_sq' (by linarith [hrad_nonneg x₀]) h1c
    have hsqm : rad x₀ ^ 2 ≤ dist m c₀ ^ 2 :=
      sq_le_sq' (by linarith [hrad_nonneg x₀]) hm_ge
    have hd_nn : 0 ≤ dist x₀ x₁ := dist_nonneg
    have hd0 : dist x₀ x₁ = 0 := by
      nlinarith [sq_nonneg (dist x₀ x₁)]
    exact (dist_eq_zero.mp hd0).symm
  refine ⟨x₀, fun g => huniq (g • x₀) ?_⟩
  refine ciSup_le fun y => ?_
  have hy : y = g • (g⁻¹ • y) := (smul_inv_smul g y).symm
  rw [hy, (hiso g).dist_eq]
  exact le_ciSup (hbdd_rad x₀) (g⁻¹ • y)

/-- A nonempty bounded proper metric space with a geometric action has finite acting group. -/
theorem finite_of_geometric_bounded {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X]
    [Nonempty X] [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) :
    Finite Γ := by
  have hcomp : IsCompact (Set.univ : Set X) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_univ hbdd
  have hfin := hact.2.2.1 Set.univ hcomp
  have huniv : {g : Γ | ((fun x : X => g • x) '' Set.univ ∩ Set.univ).Nonempty} = Set.univ := by
    ext g
    simp only [Set.mem_ofPred, Set.inter_univ, Set.mem_univ, iff_true]
    exact Set.univ_nonempty.image _
  rw [huniv] at hfin
  exact Set.finite_univ_iff.mp hfin

/-! ### Helper Lemmas for `lemma_4_1_splitting` -/

private lemma isCAT0_subtype {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {C : Set X} (hconv : IsGeodesicallyConvex C) : IsCAT0 {x : X // x ∈ C} := by
  refine ⟨fun x y => ?_, fun x y z γ η hγ hη t ht u hu => ?_⟩
  · have hγ₀ := Boundary.geoSeg_spec hcat x.1 y.1
    refine ⟨fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      ⟨Boundary.geoSeg hcat x.1 y.1 t, hconv x.1 x.2 y.1 y.2 _ hγ₀ t ht⟩ else x,
      ?_, ?_, fun s hs t ht => ?_⟩
    · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      ext
      simp only [h0, ↓reduceDIte]
      exact hγ₀.1
    · have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      ext
      simp only [h1, ↓reduceDIte]
      exact hγ₀.2.1
    · simp only [hs, ht, ↓reduceDIte, Subtype.dist_eq]
      exact hγ₀.2.2 s hs t ht
  · exact hcat.2 x.1 y.1 z.1 (fun s => (γ s).1) (fun s => (η s).1)
      (Boundary.seg_comp_isometry isometry_subtype_coe hγ)
      (Boundary.seg_comp_isometry isometry_subtype_coe hη) t ht u hu

private lemma isCAT0_of_isometryEquiv {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) (hcat : IsCAT0 B) : IsCAT0 A := by
  refine ⟨fun a₁ a₂ => ?_, fun a₁ a₂ a₃ γ η hγ hη t ht u hu => ?_⟩
  · have hseg := Boundary.seg_comp_isometry e.symm.isometry
      (Boundary.geoSeg_spec hcat (e a₁) (e a₂))
    rw [e.symm_apply_apply, e.symm_apply_apply] at hseg
    exact ⟨_, hseg⟩
  · have h := hcat.2 (e a₁) (e a₂) (e a₃) (fun s => e (γ s)) (fun s => e (η s))
      (Boundary.seg_comp_isometry e.isometry hγ) (Boundary.seg_comp_isometry e.isometry hη)
      t ht u hu
    simpa only [e.dist_eq] using h

lemma isGeometricAction_of_isometryEquiv {G A B : Type*} [Group G]
    [MetricSpace A] [MetricSpace B] [MulAction G B]
    (e : A ≃ᵢ B) (hgeom : IsGeometricAction G B) :
    ∃ act : MulAction G A, @IsGeometricAction G A _ _ act := by
  let act : MulAction G A := {
    smul := fun g a => e.symm (g • e a)
    one_smul := fun a => by
      change e.symm ((1 : G) • e a) = a
      rw [one_smul, e.symm_apply_apply]
    mul_smul := fun g₁ g₂ a => by
      change e.symm ((g₁ * g₂) • e a) = e.symm (g₁ • e (e.symm (g₂ • e a)))
      rw [e.apply_symm_apply, mul_smul]
  }
  refine ⟨act, isCAT0_of_isometryEquiv e hgeom.1,
    fun g => e.symm.isometry.comp ((hgeom.2.1 g).comp e.isometry),
    fun KA hKA => ?_, ?_⟩
  · refine (hgeom.2.2.1 (e '' KA) (hKA.image e.continuous)).subset fun g hg => ?_
    rcases hg with ⟨a, ⟨a', ha', hga'⟩, ha⟩
    refine ⟨e a, ⟨e a', ⟨a', ha', rfl⟩, ?_⟩, a, ha, rfl⟩
    have hga : e.symm (g • e a') = a := hga'
    rw [← hga, e.apply_symm_apply]
  · rcases hgeom.2.2.2 with ⟨KB, hKB_comp, hKB_cov⟩
    refine ⟨e.symm '' KB, hKB_comp.image e.symm.continuous, fun a => ?_⟩
    obtain ⟨g, kb, hkb, hgk⟩ := hKB_cov (e a)
    refine ⟨g, e.symm kb, ⟨kb, hkb, rfl⟩, ?_⟩
    change e.symm (g • e (e.symm kb)) = a
    rw [e.apply_symm_apply, hgk, e.symm_apply_apply]

private lemma finiteIndex_map_subtype {G : Type*} [Group G] {G₀ : Subgroup G}
    (hG₀ : G₀.FiniteIndex) {H₀ : Subgroup G₀} (hH₀ : H₀.FiniteIndex) :
    (H₀.map G₀.subtype).FiniteIndex := by
  have hsub_eq : (H₀.map G₀.subtype).subgroupOf G₀ = H₀ := by
    ext x
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  have hrel1 : (H₀.map G₀.subtype).IsFiniteRelIndex G₀ := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, hsub_eq]
    exact hH₀
  have hrel2 : G₀.IsFiniteRelIndex ⊤ :=
    Subgroup.isFiniteRelIndex_top_iff.mpr hG₀
  exact Subgroup.isFiniteRelIndex_top_iff.mp (hrel1.trans hrel2)

private lemma isCocompactAction_of_finiteIndex {G Z : Type*} [Group G] [MetricSpace Z]
    [MulAction G Z] (hcoc : IsCocompactAction G Z) {H : Subgroup G} (hH : H.FiniteIndex) :
    IsCocompactAction H Z := by
  have : H.FiniteIndex := hH
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  refine ⟨fun h => hiso h.1,
    ⋃ q : G ⧸ H, (fun z : Z => (Quotient.out q)⁻¹ • z) '' K,
    isCompact_iUnion fun q => hK_comp.image (hiso (Quotient.out q)⁻¹).continuous,
    fun z => ?_⟩
  obtain ⟨g, k, hk, hgk⟩ := hK_cov z
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (g⁻¹)
  let q : G ⧸ H := QuotientGroup.mk (g⁻¹)
  refine ⟨h, (Quotient.out q)⁻¹ • k,
    Set.mem_iUnion.mpr ⟨q, k, hk, rfl⟩, ?_⟩
  change h.1 • ((Quotient.out q)⁻¹ • k) = z
  have hmul : h.1 * (Quotient.out q)⁻¹ = g := by
    have hout : Quotient.out q = g⁻¹ * h.1 := hh
    rw [hout, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [← mul_smul, hmul, hgk]

lemma isGeometricAction_of_finiteIndex {G Z : Type*} [Group G] [MetricSpace Z]
    [MulAction G Z] (hgeom : IsGeometricAction G Z) {H : Subgroup G} (hH : H.FiniteIndex) :
    IsGeometricAction H Z := by
  refine ⟨hgeom.1, fun h => hgeom.2.1 h.1, fun L hL => ?_,
    (isCocompactAction_of_finiteIndex ⟨hgeom.2.1, hgeom.2.2.2⟩ hH).2⟩
  let S_G : Set G := {g : G | ((fun z : Z => g • z) '' L ∩ L).Nonempty}
  have hfin : S_G.Finite := hgeom.2.2.1 L hL
  exact (hfin.preimage Subtype.coe_injective.injOn).subset fun h hh => hh

lemma finiteIndex_minimal {G Z : Type*} [Group G] [MetricSpace Z] [ProperSpace Z]
    [MulAction G Z] (hcat : IsCAT0 Z) (hcoc : IsCocompactAction G Z)
    (hbm : ∀ x₀ : Z, IsBoundaryMinimal Z x₀) {H : Subgroup G} (hH : H.FiniteIndex) :
    IsMinimalAction H Z := by
  have hcocH := isCocompactAction_of_finiteIndex hcoc hH
  rcases hcocH with ⟨hisoH, KH, hKH_comp, hKH_cov⟩
  intro W hW_ne hW_cl hW_conv hW_inv
  rcases hW_ne with ⟨z₀, hz₀⟩
  obtain ⟨C, hKHC⟩ := hKH_comp.isBounded.subset_closedBall z₀
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have h_dense : ∀ x : Z, ∃ w ∈ W, dist x w ≤ M := fun x => by
    obtain ⟨h, k, hk, hhk⟩ := hKH_cov x
    refine ⟨h • z₀, hW_inv h z₀ hz₀, ?_⟩
    rw [← hhk, (hisoH h).dist_eq]
    exact (Metric.mem_closedBall.mp (hKHC hk)).trans (le_max_left C 0)
  have hray_in_W : ∀ (ξ : GeodesicRay z₀) (t : NNReal), ξ t ∈ W := fun ξ t => by
    let N₀ : ℕ := Nat.ceil (t : ℝ) + 1
    let m : ℕ → ℕ := fun n => n + N₀
    choose w hw_mem hw_dist using fun n : ℕ => h_dense (ξ (m n : NNReal))
    let u : ℕ → Z := fun n => Boundary.geoSeg hcat z₀ (w n) ((t : ℝ) / (m n : ℝ))
    have ht_le : ∀ n : ℕ, (t : ℝ) ≤ (m n : ℝ) := fun n => by
      have h1 : (t : ℝ) ≤ (Nat.ceil (t : ℝ) : ℝ) := Nat.le_ceil (t : ℝ)
      have h2 : (Nat.ceil (t : ℝ) : ℝ) ≤ (m n : ℝ) := by
        dsimp only [m, N₀]
        exact_mod_cast (by omega : Nat.ceil (t : ℝ) ≤ n + (Nat.ceil (t : ℝ) + 1))
      exact h1.trans h2
    have hm_pos : ∀ n : ℕ, (0 : ℝ) < (m n : ℝ) := fun n => by
      have : 1 ≤ m n := by dsimp only [m, N₀]; omega
      exact_mod_cast this
    have hu_mem : ∀ n : ℕ, u n ∈ W := fun n =>
      hW_conv z₀ hz₀ (w n) (hw_mem n) (Boundary.geoSeg hcat z₀ (w n))
        (Boundary.geoSeg_spec hcat z₀ (w n)) ((t : ℝ) / (m n : ℝ))
        ⟨div_nonneg t.coe_nonneg (hm_pos n).le, (div_le_one (hm_pos n)).mpr (ht_le n)⟩
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds (ξ t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) * M / ε)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hs : (t : ℝ) / (m n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.coe_nonneg (hm_pos n).le, (div_le_one (hm_pos n)).mpr (ht_le n)⟩
      have hseg_ξ := Boundary.seg_of_ray ξ (m n : NNReal)
      have hseg_w := Boundary.geoSeg_spec hcat z₀ (w n)
      have hle := Boundary.cat0_dist_le_mul hcat hseg_w hseg_ξ hs
      have htoNN : Real.toNNReal ((t : ℝ) / (m n : ℝ) * ((m n : NNReal) : ℝ)) = t := by
        rw [NNReal.coe_natCast, div_mul_cancel₀ _ (hm_pos n).ne', Real.toNNReal_coe]
      have hdist_u : dist (u n) (ξ t) ≤ ((t : ℝ) / (m n : ℝ)) * M := by
        calc dist (u n) (ξ t)
            = dist (u n) (ξ (Real.toNNReal ((t : ℝ) / (m n : ℝ) * ((m n : NNReal) : ℝ)))) := by
                rw [htoNN]
          _ ≤ ((t : ℝ) / (m n : ℝ)) * dist (w n) (ξ (m n : NNReal)) := hle
          _ = ((t : ℝ) / (m n : ℝ)) * dist (ξ (m n : NNReal)) (w n) := by
                rw [dist_comm (w n)]
          _ ≤ ((t : ℝ) / (m n : ℝ)) * M := mul_le_mul_of_nonneg_left (hw_dist n) hs.1
      have hlt_m : (t : ℝ) * M / ε < (m n : ℝ) := by
        have hNm : (N : ℝ) ≤ (m n : ℝ) := by
          dsimp only [m, N₀]
          exact_mod_cast (by omega : N ≤ n + (Nat.ceil (t : ℝ) + 1))
        exact lt_of_lt_of_le hN hNm
      have hmul_lt : (t : ℝ) * M < ε * (m n : ℝ) := by
        have := (div_lt_iff₀ hε).mp hlt_m; linarith
      calc dist (u n) (ξ t)
          ≤ ((t : ℝ) / (m n : ℝ)) * M := hdist_u
        _ = ((t : ℝ) * M) / (m n : ℝ) := by ring
        _ < ε := (div_lt_iff₀ (hm_pos n)).mpr hmul_lt
    exact hW_cl.mem_of_tendsto hu_lim (Filter.Eventually.of_forall hu_mem)
  refine hbm z₀ W ⟨z₀, hz₀⟩ hW_cl hW_conv fun ξ => ⟨z₀, ξ, hray_in_W ξ, 0, fun t => ?_⟩
  simp [dist_self]

/-- Lemma 4.1 (One-factor splitting reduction): For a cocompact isometric action of `G` on an
unbounded proper CAT(0) space `X` (`hunb` is carried for interface alignment with Lemma
4.1, though the proof handles the canonical splitting uniformly), there exists a nonempty closed
convex `G`-invariant `X' ⊆ X` on which `G` acts minimally and which splits as
`ℝ^m × ∏_{i : Fin k} F_i`, where:
- If `k = 0`, `X' ≃ᵢ ℝ^m` is a `G`-invariant flat in `X` (and if `G` acts geometrically on `X`,
  then `G` acts geometrically on `ℝ^m`);
- If `k ≥ 1`, there is an irreducible unbounded proper CAT(0) factor `Y = F 0` and a surjective
  homomorphism `φ : G₀ →* G₁` from a finite-index subgroup `G₀ ≤ G` onto an isometric action
  `G₁ ↷ Y` that is cocompact and minimal, such that:
  (a) if no finite-index subgroup of `G` fixes a point of `∂X`, then no finite-index subgroup of
      `G₁` fixes a point of `∂Y`;
  (b) if `G` acts properly discontinuously on `X`, then no finite-index subgroup of `G₁` fixes
      a point of `∂Y`. -/
theorem lemma_4_1_splitting {G X : Type u} [Group G] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction G X] (hcat : IsCAT0 X) (hcoc : IsCocompactAction G X)
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hpub : Section4PublishedInputs.{u}) :
    (PreservesFlat G X ∧
      (IsGeometricAction G X →
        ∃ (m : ℕ) (act : MulAction G (EuclideanSpace ℝ (Fin m))),
          @IsGeometricAction G (EuclideanSpace ℝ (Fin m)) _ _ act)) ∨
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (y₀ : Y)
      (G₀ : Subgroup G) (G₁ : Type u) (_ : Group G₁) (_ : MulAction G₁ Y)
      (φ : G₀ →* G₁),
      G₀.FiniteIndex ∧ Function.Surjective φ ∧
      IsCAT0 Y ∧ IsIrreducibleMetric Y ∧ ¬ Bornology.IsBounded (Set.univ : Set Y) ∧
      IsCocompactAction G₁ Y ∧ IsMinimalAction G₁ Y ∧
      ((∀ (o : X) (H : Subgroup G), H.FiniteIndex → ¬ FixesBoundaryPoint H o) →
        ∀ (H₁ : Subgroup G₁), H₁.FiniteIndex → ¬ FixesBoundaryPoint H₁ y₀) ∧
      (IsGeometricAction G X →
        ∀ (H₁ : Subgroup G₁), H₁.FiniteIndex → ¬ FixesBoundaryPoint H₁ y₀) := by
  have _hunb := hunb
  rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
  -- Step A: Zorn's lemma for a minimal nonempty closed geodesically convex `G`-invariant `C₀ ⊆ X`.
  let S : Set (Set X) :=
    {C : Set X | C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧
      ∀ g : G, ∀ x ∈ C, g • x ∈ C}
  have huniv_S : (Set.univ : Set X) ∈ S :=
    ⟨Set.univ_nonempty, isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  have hS_inter_K : ∀ C ∈ S, (C ∩ K).Nonempty := fun C hC => by
    rcases hC.1 with ⟨x, hx⟩
    obtain ⟨g, k, hk, hgk⟩ := hK_cov x
    refine ⟨k, ?_, hk⟩
    have hinv : g⁻¹ • x ∈ C := hC.2.2.2 g⁻¹ x hx
    rwa [← hgk, inv_smul_smul] at hinv
  obtain ⟨C₀, -, hC₀_min_obj⟩ := zorn_superset_nonempty S (fun c hcS hc_chain hc_ne => by
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun s hs => (hcS hs).2.1, ?_, ?_⟩,
      fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hc_ne.to_subtype
      let t : c → Set X := fun s => s.1 ∩ K
      have htd : Directed (· ⊇ ·) t := fun s₁ s₂ => by
        rcases hc_chain.total s₁.2 s₂.2 with h12 | h21
        · exact ⟨s₁, Set.Subset.rfl, Set.inter_subset_inter_left K h12⟩
        · exact ⟨s₂, Set.inter_subset_inter_left K h21, Set.Subset.rfl⟩
      have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd
        (fun s => hS_inter_K s.1 (hcS s.2))
        (fun s => hK_comp.of_isClosed_subset
          ((hcS s.2).2.1.inter hK_comp.isClosed) Set.inter_subset_right)
        (fun s => (hcS s.2).2.1.inter hK_comp.isClosed)
      rcases hne with ⟨x, hx⟩
      exact ⟨x, Set.mem_sInter.mpr fun s hs => (Set.mem_iInter.mp hx ⟨s, hs⟩).1⟩
    · intro x hx y hy γ hγ r hr
      exact Set.mem_sInter.mpr fun s hs =>
        (hcS hs).2.2.1 x (Set.mem_sInter.mp hx s hs) y (Set.mem_sInter.mp hy s hs) γ hγ r hr
    · intro g x hx
      exact Set.mem_sInter.mpr fun s hs =>
        (hcS hs).2.2.2 g x (Set.mem_sInter.mp hx s hs)) Set.univ huniv_S
  rcases hC₀_min_obj.prop with ⟨hC₀_ne, hC₀_cl, hC₀_conv, hC₀_inv⟩
  let X' : Type u := {x : X // x ∈ C₀}
  have : ProperSpace X' := ProperSpace.of_isClosed hC₀_cl
  have : Nonempty X' := hC₀_ne.to_subtype
  let actX' : MulAction G X' := {
    smul := fun g x => ⟨g • x.1, hC₀_inv g x.1 x.2⟩
    one_smul := fun x => Subtype.ext (one_smul G x.1)
    mul_smul := fun g₁ g₂ x => Subtype.ext (mul_smul g₁ g₂ x.1)
  }
  have hcat' : IsCAT0 X' := isCAT0_subtype hcat hC₀_conv
  have hcoc' : IsCocompactAction G X' := by
    refine ⟨fun g => Isometry.of_dist_eq fun x y => (hiso g).dist_eq x.1 y.1,
      Subtype.val ⁻¹' K, ?_, fun x => ?_⟩
    · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      exact hK_comp.of_isClosed_subset (hC₀_cl.inter hK_comp.isClosed) Set.inter_subset_right
    · obtain ⟨g, k, hkK, hgk⟩ := hK_cov x.1
      have hkC₀ : k ∈ C₀ := by
        have := hC₀_inv g⁻¹ x.1 x.2
        rwa [← hgk, inv_smul_smul] at this
      exact ⟨g, ⟨k, hkC₀⟩, hkK, Subtype.ext hgk⟩
  have hmin' : IsMinimalAction G X' := by
    intro D' hD'_ne hD'_cl hD'_conv hD'_inv
    let D : Set X := Subtype.val '' D'
    have hD_sub : D ⊆ C₀ := by rintro _ ⟨x', -, rfl⟩; exact x'.2
    have hD_S : D ∈ S := by
      refine ⟨hD'_ne.image Subtype.val, hC₀_cl.isClosedMap_subtype_val D' hD'_cl, ?_, ?_⟩
      · rintro _ ⟨x', hx', rfl⟩ _ ⟨y', hy', rfl⟩ γ hγ t ht
        let γ' := Boundary.geoSeg hcat' x' y'
        have hγ' := Boundary.geoSeg_spec hcat' x' y'
        have heq := Boundary.seg_unique hcat hγ
          (Boundary.seg_comp_isometry isometry_subtype_coe hγ') ht
        rw [heq]
        exact ⟨γ' t, hD'_conv x' hx' y' hy' γ' hγ' t ht, rfl⟩
      · rintro g _ ⟨x', hx', rfl⟩
        exact ⟨g • x', hD'_inv g x' hx', rfl⟩
    have hDC₀ : D = C₀ := hC₀_min_obj.eq_of_le hD_S hD_sub
    ext x'
    simp only [Set.mem_univ, iff_true]
    have hx'D : x'.1 ∈ D := hDC₀.symm ▸ x'.2
    rcases hx'D with ⟨y', hy', hyx⟩
    rwa [Subtype.ext hyx] at hy'
  have hgeom_X' : IsGeometricAction G X → IsGeometricAction G X' := fun hgeom => by
    refine ⟨hcat', hcoc'.1, fun L' hL' => ?_, hcoc'.2⟩
    refine (hgeom.2.2.1 (Subtype.val '' L') (hL'.image continuous_subtype_val)).subset
      fun g hg => ?_
    rcases hg with ⟨z', ⟨w', hw', rfl⟩, hz'⟩
    exact ⟨(g • w').1, ⟨w'.1, ⟨w', hw', rfl⟩, rfl⟩, g • w', hz', rfl⟩
  -- Step B: Apply canonical product splitting to `X'`.
  obtain ⟨hbm', m, k, F, hM, hP, hN, hF_props, Φ, hΦ_dist, G₀, hG₀_fin, hG₀_split⟩ :=
    hpub.canonical_splitting X' hcat' hcoc' hmin'
  let _ : ∀ i : Fin k, MetricSpace (F i) := hM
  have : ∀ i : Fin k, ProperSpace (F i) := hP
  have : ∀ i : Fin k, Nonempty (F i) := hN
  -- Split on `k = 0` vs `k > 0`.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · -- Step C: Case `k = 0` (`X' ≃ᵢ ℝ^m`).
    left
    let p₀ : ∀ i : Fin 0, F i := fun i => Fin.elim0 i
    have hp₀_uniq : ∀ q : ∀ i : Fin 0, F i, q = p₀ := fun q => funext fun i => Fin.elim0 i
    let e'_iso : EuclideanSpace ℝ (Fin m) ≃ᵢ X' := {
      toFun := fun v => Φ (v, p₀)
      invFun := fun x' => (Φ.symm x').1
      left_inv := fun v => by simp
      right_inv := fun x' => by
        dsimp only
        have hp : ((Φ.symm x').1, p₀) = Φ.symm x' := by
          ext1
          · rfl
          · exact (hp₀_uniq (Φ.symm x').2).symm
        rw [hp, Φ.apply_symm_apply]
      isometry_toFun := Isometry.of_dist_eq fun u v => by
        rw [hΦ_dist]
        simp [Real.sqrt_sq dist_nonneg]
    }
    refine ⟨⟨m, fun v => (e'_iso v).1, isometry_subtype_coe.comp e'_iso.isometry, ?_⟩,
      fun hgeom => ?_⟩
    · have hrange : Set.range (fun v => (e'_iso v).1) = C₀ := by
        ext x
        constructor
        · rintro ⟨v, rfl⟩; exact (e'_iso v).2
        · intro hx
          refine ⟨e'_iso.symm ⟨x, hx⟩, ?_⟩
          simp
      rw [hrange]
      exact hC₀_inv
    · obtain ⟨actE, hgeomE⟩ := isGeometricAction_of_isometryEquiv e'_iso (hgeom_X' hgeom)
      exact ⟨m, actE, hgeomE⟩
  · -- Step D: Case `k ≥ 1`.
    right
    let i₀ : Fin k := ⟨0, hk_pos⟩
    let pF₀ : ∀ i : Fin k, F i := fun i => (hN i).some
    let y₀ : F i₀ := pF₀ i₀
    have hcatY : IsCAT0 (F i₀) := (hF_props i₀).1
    have hirrY : IsIrreducibleMetric (F i₀) := (hF_props i₀).2.1
    have hntY : Nontrivial (F i₀) := (hF_props i₀).2.2.1
    -- Factor action homomorphism `ψ : G₀ →* (F i₀ ≃ᵢ F i₀)`.
    let ψ_fun : G₀ → (F i₀ ≃ᵢ F i₀) :=
      fun g => (Classical.choose_spec (hG₀_split g)).choose i₀
    have hψ_eval : ∀ (g : G₀) (y : F i₀),
        ψ_fun g y = (Φ.symm (g.1 • Φ (0, Function.update pF₀ i₀ y))).2 i₀ := fun g y => by
      let gE := Classical.choose (hG₀_split g)
      have hspec := (Classical.choose_spec (hG₀_split g)).choose_spec (0, Function.update pF₀ i₀ y)
      change g.1 • Φ (0, Function.update pF₀ i₀ y) =
        Φ (gE 0, fun i => (Classical.choose_spec (hG₀_split g)).choose i
          (Function.update pF₀ i₀ y i)) at hspec
      have hsymm := congrArg (fun z => (Φ.symm z).2 i₀) hspec
      simp only [Φ.symm_apply_apply, Function.update_self] at hsymm
      exact hsymm.symm
    let ψ : G₀ →* (F i₀ ≃ᵢ F i₀) := {
      toFun := ψ_fun
      map_one' := by
        ext y
        rw [hψ_eval]
        simp [one_smul]
      map_mul' := fun g₁ g₂ => by
        ext y
        let gE₁ := Classical.choose (hG₀_split g₁)
        let gF₁ := (Classical.choose_spec (hG₀_split g₁)).choose
        have hspec₁ := (Classical.choose_spec (hG₀_split g₁)).choose_spec
        let gE₂ := Classical.choose (hG₀_split g₂)
        let gF₂ := (Classical.choose_spec (hG₀_split g₂)).choose
        have hspec₂ := (Classical.choose_spec (hG₀_split g₂)).choose_spec
        rw [hψ_eval]
        have hmul_eq : (g₁ * g₂).1 • Φ (0, Function.update pF₀ i₀ y) =
            Φ (gE₁ (gE₂ 0), fun i => gF₁ i (gF₂ i (Function.update pF₀ i₀ y i))) := by
          change (g₁.1 * g₂.1) • Φ (0, Function.update pF₀ i₀ y) = _
          rw [mul_smul, hspec₂, hspec₁]
        have hsymm := congrArg (fun z => (Φ.symm z).2 i₀) hmul_eq
        simp only [Φ.symm_apply_apply, Function.update_self] at hsymm
        exact hsymm
    }
    let G₁ : Type u := ψ.range
    let actG₁ : MulAction G₁ (F i₀) := isometrySubgroupMulAction ψ.range
    let φ : G₀ →* G₁ := ψ.rangeRestrict
    have hφ_surj : Function.Surjective φ := ψ.rangeRestrict_surjective
    -- Projection `πY : X' → F i₀` is 1-Lipschitz.
    let πY : X' → F i₀ := fun x' => (Φ.symm x').2 i₀
    have hπY_lip : LipschitzWith 1 πY := by
      refine LipschitzWith.of_dist_le_mul fun x' z' => ?_
      rw [NNReal.coe_one, one_mul]
      let p := Φ.symm x'
      let q := Φ.symm z'
      have hx' : x' = Φ p := (Φ.apply_symm_apply x').symm
      have hz' : z' = Φ q := (Φ.apply_symm_apply z').symm
      rw [hx', hz', hΦ_dist]
      have hterm : dist (p.2 i₀) (q.2 i₀) ^ 2 ≤
          dist p.1 q.1 ^ 2 + ∑ i : Fin k, dist (p.2 i) (q.2 i) ^ 2 := by
        have hsum_le : dist (p.2 i₀) (q.2 i₀) ^ 2 ≤ ∑ i : Fin k, dist (p.2 i) (q.2 i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (dist (p.2 i) (q.2 i))) (Finset.mem_univ i₀)
        linarith [sq_nonneg (dist p.1 q.1)]
      calc dist (πY (Φ p)) (πY (Φ q))
          = dist (p.2 i₀) (q.2 i₀) := by simp [πY]
        _ = Real.sqrt (dist (p.2 i₀) (q.2 i₀) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ Real.sqrt (dist p.1 q.1 ^ 2 + ∑ i : Fin k, dist (p.2 i) (q.2 i) ^ 2) :=
              Real.sqrt_le_sqrt hterm
    have hπY_equiv : ∀ (g₀ : G₀) (x' : X'), πY (g₀ • x') = (φ g₀) • (πY x') := fun g₀ x' => by
      let p := Φ.symm x'
      have hx' : x' = Φ p := (Φ.apply_symm_apply x').symm
      let gF := (Classical.choose_spec (hG₀_split g₀)).choose
      have hspec := (Classical.choose_spec (hG₀_split g₀)).choose_spec p
      change πY (g₀.1 • x') = gF i₀ (πY x')
      rw [hx']
      simp only [πY, hspec, Φ.symm_apply_apply]
      rfl
    -- `G₁` acts cocompactly on `F i₀`.
    have hcocG₁ : IsCocompactAction G₁ (F i₀) := by
      have hcocG₀ := isCocompactAction_of_finiteIndex hcoc' hG₀_fin
      rcases hcocG₀ with ⟨_, K₀, hK₀_comp, hK₀_cov⟩
      refine ⟨fun g₁ => g₁.1.isometry, πY '' K₀, hK₀_comp.image hπY_lip.continuous, fun y => ?_⟩
      let x' : X' := Φ (0, Function.update pF₀ i₀ y)
      obtain ⟨g₀, k₀, hk₀, hgk₀⟩ := hK₀_cov x'
      refine ⟨φ g₀, πY k₀, ⟨k₀, hk₀, rfl⟩, ?_⟩
      rw [← hπY_equiv, hgk₀]
      simp [πY, x']
    -- `G₁` acts minimally on `F i₀`.
    have hminG₀ : IsMinimalAction G₀ X' := finiteIndex_minimal hcat' hcoc' hbm' hG₀_fin
    have hminG₁ : IsMinimalAction G₁ (F i₀) := by
      intro W hW_ne hW_cl hW_conv hW_inv
      let W' : Set X' := πY ⁻¹' W
      have hW'_ne : W'.Nonempty := by
        rcases hW_ne with ⟨w₀, hw₀⟩
        refine ⟨Φ (0, Function.update pF₀ i₀ w₀), ?_⟩
        simpa [W', πY] using hw₀
      have hW'_cl : IsClosed W' := hW_cl.preimage hπY_lip.continuous
      have hW'_inv : ∀ g₀ : G₀, ∀ x' ∈ W', g₀ • x' ∈ W' := fun g₀ x' hx' => by
        change πY (g₀ • x') ∈ W
        rw [hπY_equiv]
        exact hW_inv (φ g₀) (πY x') hx'
      have hW'_conv : IsGeodesicallyConvex W' := fun x' hx' z' hz' γ' hγ' t ht => by
        let p := Φ.symm x'
        let q := Φ.symm z'
        let γE : ℝ → EuclideanSpace ℝ (Fin m) := fun s => (1 - s) • p.1 + s • q.1
        have hγE_dist : ∀ s u : ℝ, dist (γE s) (γE u) = |s - u| * dist p.1 q.1 := fun s u => by
          have hdiff : ((1 - s) • p.1 + s • q.1) - ((1 - u) • p.1 + u • q.1) =
              (u - s) • (p.1 - q.1) := by
            simp only [sub_smul, one_smul, smul_sub]
            abel
          dsimp [γE]
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm, ← dist_eq_norm]
        let γF : ∀ i : Fin k, ℝ → F i :=
          fun i => Boundary.geoSeg (hF_props i).1 (p.2 i) (q.2 i)
        have hγF_spec : ∀ i : Fin k, IsGeodesicSegment (p.2 i) (q.2 i) (γF i) :=
          fun i => Boundary.geoSeg_spec (hF_props i).1 (p.2 i) (q.2 i)
        let σ : ℝ → X' := fun s => Φ (γE s, fun i => γF i s)
        have hσ_seg : IsGeodesicSegment x' z' σ := by
          refine ⟨?_, ?_, fun s hs u hu => ?_⟩
          · have hE0 : γE 0 = p.1 := by simp [γE]
            have hF0 : (fun i => γF i 0) = p.2 := funext fun i => (hγF_spec i).1
            dsimp [σ]
            rw [hE0, hF0, Prod.mk.eta, Φ.apply_symm_apply]
          · have hE1 : γE 1 = q.1 := by simp [γE]
            have hF1 : (fun i => γF i 1) = q.2 := funext fun i => (hγF_spec i).2.1
            dsimp [σ]
            rw [hE1, hF1, Prod.mk.eta, Φ.apply_symm_apply]
          · dsimp [σ]
            rw [hΦ_dist, hγE_dist s u]
            have hsum_eq : ∑ i : Fin k, dist (γF i s) (γF i u) ^ 2 =
                |s - u| ^ 2 * ∑ i : Fin k, dist (p.2 i) (q.2 i) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [(hγF_spec i).2.2 s hs u hu, mul_pow]
            rw [hsum_eq]
            have hfac : (|s - u| * dist p.1 q.1) ^ 2 +
                |s - u| ^ 2 * ∑ i : Fin k, dist (p.2 i) (q.2 i) ^ 2 =
                |s - u| ^ 2 * (dist p.1 q.1 ^ 2 + ∑ i : Fin k, dist (p.2 i) (q.2 i) ^ 2) := by
              ring
            have hx' : x' = Φ p := (Φ.apply_symm_apply x').symm
            have hz' : z' = Φ q := (Φ.apply_symm_apply z').symm
            rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
              hx', hz', hΦ_dist]
        have hγ'_eq : γ' t = σ t := Boundary.seg_unique hcat' hγ' hσ_seg ht
        rw [hγ'_eq]
        change πY (σ t) ∈ W
        have hπσ : πY (σ t) = γF i₀ t := by simp [πY, σ]
        rw [hπσ]
        exact hW_conv (p.2 i₀) hx' (q.2 i₀) hz' (γF i₀) (hγF_spec i₀) t ht
      have hW'_univ : W' = Set.univ := hminG₀ W' hW'_ne hW'_cl hW'_conv hW'_inv
      ext y
      simp only [Set.mem_univ, iff_true]
      have hmem : Φ (0, Function.update pF₀ i₀ y) ∈ W' := by rw [hW'_univ]; trivial
      simpa [W', πY] using hmem
    -- `F i₀` is unbounded (otherwise circumcenter fixed point contradicts minimality + nontriviality).
    have hunbY : ¬ Bornology.IsBounded (Set.univ : Set (F i₀)) := fun hbddY => by
      obtain ⟨y_fix, hy_fix⟩ := bounded_cat0_fixed_point hcatY
        (fun g₁ : G₁ => g₁.1.isometry) hbddY
      have hsing_conv : IsGeodesicallyConvex ({y_fix} : Set (F i₀)) := by
        intro a ha b hb γ hγ t ht
        rw [Set.mem_singleton_iff] at ha hb ⊢
        rw [ha, hb] at hγ
        have hd : dist y_fix (γ t) = 0 := by
          rw [Boundary.seg_dist_left hγ ht, dist_self, mul_zero]
        exact (dist_eq_zero.mp hd).symm
      have hsing_inv : ∀ g₁ : G₁, ∀ y ∈ ({y_fix} : Set (F i₀)), g₁ • y ∈ ({y_fix} : Set (F i₀)) := by
        intro g₁ y hy
        rw [Set.mem_singleton_iff] at hy ⊢
        rw [hy, hy_fix g₁]
      have hsing_univ := hminG₁ {y_fix} (Set.singleton_nonempty y_fix) isClosed_singleton
        hsing_conv hsing_inv
      obtain ⟨z, hz⟩ := exists_ne y_fix
      have hz_mem : z ∈ ({y_fix} : Set (F i₀)) := by rw [hsing_univ]; trivial
      exact hz (Set.mem_singleton_iff.mp hz_mem)
    -- Package everything into the existential!
    refine ⟨F i₀, hM i₀, hP i₀, y₀, G₀, G₁, inferInstance, actG₁, φ,
      hG₀_fin, hφ_surj, hcatY, hirrY, hunbY, hcocG₁, hminG₁, ?_, ?_⟩
    · -- (a) Fixed-point exclusion from ambient `hnofix`.
      intro hnofix H₁ hH₁_fin hfix₁
      have : H₁.FiniteIndex := hH₁_fin
      rcases hfix₁ with ⟨ξY, hξY⟩
      let H₀ : Subgroup G₀ := H₁.comap φ
      have hH₀_fin : H₀.FiniteIndex := inferInstance
      let H : Subgroup G := H₀.map G₀.subtype
      have hH_fin : H.FiniteIndex := finiteIndex_map_subtype hG₀_fin hH₀_fin
      let ιY : F i₀ → X := fun y => (Φ (0, Function.update pF₀ i₀ y)).1
      have hιY_iso : Isometry ιY := Isometry.of_dist_eq fun y₁ y₂ => by
        change dist (Φ (0, Function.update pF₀ i₀ y₁)) (Φ (0, Function.update pF₀ i₀ y₂)) =
          dist y₁ y₂
        rw [hΦ_dist]
        have hsum : ∑ i : Fin k,
            dist (Function.update pF₀ i₀ y₁ i) (Function.update pF₀ i₀ y₂ i) ^ 2 =
            dist y₁ y₂ ^ 2 := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi
            simp [Function.update_of_ne hi]
          · intro hi; exact (hi (Finset.mem_univ i₀)).elim
        rw [dist_self, zero_pow two_ne_zero, zero_add, hsum, Real.sqrt_sq dist_nonneg]
      let o₁ : X := ιY y₀
      let ξX : GeodesicRay o₁ := {
        toFun := fun t => ιY (ξY t)
        map_zero' := by rw [ξY.map_zero']
        dist_eq := fun s t => by rw [hιY_iso.dist_eq, ξY.dist_eq]
      }
      refine hnofix o₁ H hH_fin ⟨ξX, fun h => ?_⟩
      obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := Subgroup.mem_map.mp h.2
      let h₁ : H₁ := ⟨φ g₀, hg₀_mem⟩
      obtain ⟨C₁, hC₁⟩ := hξY h₁
      let gE := Classical.choose (hG₀_split g₀)
      let gF := (Classical.choose_spec (hG₀_split g₀)).choose
      have hspec := (Classical.choose_spec (hG₀_split g₀)).choose_spec
      let B : Fin k → ℝ := fun i =>
        if i = i₀ then max C₁ 0 else dist (pF₀ i) (gF i (pF₀ i))
      refine ⟨Real.sqrt (dist 0 (gE 0) ^ 2 + ∑ i : Fin k, B i ^ 2), fun t => ?_⟩
      have hsmul_eq : (h : G) • ξX t =
          (Φ (gE 0, fun i => gF i (Function.update pF₀ i₀ (ξY t) i))).1 := by
        have hcoe : (h : G) = g₀.1 := hg₀_eq.symm
        rw [hcoe]
        change (g₀.1 • Φ (0, Function.update pF₀ i₀ (ξY t))).1 = _
        rw [hspec]
      change dist (Φ (0, Function.update pF₀ i₀ (ξY t))).1 ((h : G) • ξX t) ≤ _
      rw [hsmul_eq]
      change dist (Φ (0, Function.update pF₀ i₀ (ξY t)))
        (Φ (gE 0, fun i => gF i (Function.update pF₀ i₀ (ξY t) i))) ≤ _
      rw [hΦ_dist]
      dsimp only
      refine Real.sqrt_le_sqrt (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, B, ↓reduceIte]
        have hle : dist (ξY t) (gF i₀ (ξY t)) ≤ max C₁ 0 :=
          (hC₁ t).trans (le_max_left C₁ 0)
        have hd_nn : 0 ≤ dist (ξY t) (gF i₀ (ξY t)) := dist_nonneg
        have hmax_nn : 0 ≤ max C₁ 0 := le_max_right C₁ 0
        exact sq_le_sq' (by linarith) hle
      · simp only [Function.update_of_ne hi, B, hi, ↓reduceIte, le_rfl]
    · -- (b) Fixed-point exclusion from proper discontinuity via `[CM13, Thm. M]`.
      intro hgeom H₁ hH₁_fin hfix₁
      have : H₁.FiniteIndex := hH₁_fin
      rcases hfix₁ with ⟨ξY, hξY⟩
      let H₀ : Subgroup G₀ := H₁.comap φ
      have hH₀_fin : H₀.FiniteIndex := inferInstance
      let H : Subgroup G := H₀.map G₀.subtype
      have hH_fin : H.FiniteIndex := finiteIndex_map_subtype hG₀_fin hH₀_fin
      have hgeomH' : IsGeometricAction H X' :=
        isGeometricAction_of_finiteIndex (hgeom_X' hgeom) hH_fin
      have hminH' : IsMinimalAction H X' :=
        finiteIndex_minimal hcat' hcoc' hbm' hH_fin
      refine hpub.cm13_no_factor_fixed_point X' hcat' hgeomH' hminH'
        m k F hM hP hN hF_props Φ hΦ_dist i₀ y₀ ξY (fun h => ?_) (fun h gF hgF => ?_)
      · obtain ⟨g₀, -, hg₀_eq⟩ := Subgroup.mem_map.mp h.2
        obtain ⟨gE, gF, hspec⟩ := hG₀_split g₀
        refine ⟨gE, gF, fun p => ?_⟩
        change (h : G) • Φ p = _
        rw [← hg₀_eq]
        exact hspec p
      · obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := Subgroup.mem_map.mp h.2
        let h₁ : H₁ := ⟨φ g₀, hg₀_mem⟩
        obtain ⟨C₁, hC₁⟩ := hξY h₁
        have hgF_eq : ∀ y : F i₀, gF y = h₁ • y := fun y => by
          have hp_y := hgF (0, Function.update pF₀ i₀ y)
          change (Φ.symm ((h : G) • Φ (0, Function.update pF₀ i₀ y))).2 i₀ =
            gF (Function.update pF₀ i₀ y i₀) at hp_y
          rw [← hg₀_eq, Function.update_self] at hp_y
          exact hp_y.symm.trans (hψ_eval g₀ y).symm
        refine ⟨C₁, fun t => ?_⟩
        rw [hgF_eq (ξY t)]
        exact hC₁ t

end WeakTitsCAT0.Stage2
