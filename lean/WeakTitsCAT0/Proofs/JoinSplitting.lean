-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.Proofs.VisualBoundary

/-!
# Section 4.3: Spherical Joins Induce Product Splittings (Lemma 4.3)

Formalizes the nontrivial product-splitting consequence of Lemma 4.3 of the paper: if `Y` is an
unbounded proper CAT(0) space with a cocompact minimal isometric action whose Tits boundary
`(∂Y, ∠_T)` is a nontrivial spherical join `A * B`, then `Y` is NOT irreducible (it splits as an
`ℓ²` metric product `Y₁ × Y₂` with nontrivial factors).
Uses CAT(0) Busemann functions, horoball intersection `Q = ⋂_{β ∈ B} {b_β ≤ 0}`, and
`[CM15, Lem. 2.16]` + `[CM09, Prop. 1.5, Prop. 3.6]`.
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2

open Filter Topology WeakTitsCAT0.Boundary

universe u

/-! ### 1. CAT(0) Busemann Functions, Asymptotic Rays, and Asymptotic Slopes -/

section Busemann

variable {Y : Type*} [MetricSpace Y]

lemma seg_const (z : Y) : IsGeodesicSegment z z (fun _ => z) :=
  ⟨rfl, rfl, fun _ _ _ _ => by simp [dist_self]⟩

lemma tendsto_nnreal_natCast : Tendsto (fun n : ℕ => (n : NNReal)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  refine ⟨Nat.ceil (b : ℝ), fun n hn => ?_⟩
  change (b : ℝ) ≤ ((n : NNReal) : ℝ)
  simpa using (Nat.le_ceil (b : ℝ)).trans (Nat.cast_le.mpr hn)

/-- The Busemann function `b_β(x) = inf_{t ≥ 0} (d(x, β(t)) - t) = lim_{t → ∞} (d(x, β(t)) - t)`
associated to a unit-speed geodesic ray `β` starting at `o`. -/
noncomputable def busemann (o : Y) (β : GeodesicRay o) (x : Y) : ℝ :=
  ⨅ t : NNReal, (dist x (β t) - (t : ℝ))

lemma busemann_term_antitone (o : Y) (β : GeodesicRay o) (x : Y) :
    Antitone (fun t : NNReal => dist x (β t) - (t : ℝ)) := by
  intro s t hst
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have htri := dist_triangle x (β s) (β t)
  have hd : dist (β s) (β t) = (t : ℝ) - (s : ℝ) := by
    rw [β.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst')]
  linarith

lemma busemann_term_bddBelow (o : Y) (β : GeodesicRay o) (x : Y) :
    BddBelow (Set.range fun t : NNReal => dist x (β t) - (t : ℝ)) := by
  refine ⟨-dist x o, ?_⟩
  rintro _ ⟨t, rfl⟩
  have htri := dist_triangle o x (β t)
  rw [ray_dist_zero, dist_comm o x] at htri
  linarith

lemma tendsto_busemann (o : Y) (β : GeodesicRay o) (x : Y) :
    Tendsto (fun t : NNReal => dist x (β t) - (t : ℝ)) atTop (nhds (busemann o β x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ T : NNReal, dist x (β T) - (T : ℝ) < busemann o β x + ε := by
    by_contra hall
    push Not at hall
    have hle : busemann o β x + ε ≤ busemann o β x := le_ciInf hall
    linarith
  rcases hex with ⟨T, hT⟩
  refine ⟨T, fun t ht => ?_⟩
  have h1 : busemann o β x ≤ dist x (β t) - (t : ℝ) :=
    ciInf_le (busemann_term_bddBelow o β x) t
  have h2 : dist x (β t) - (t : ℝ) ≤ dist x (β T) - (T : ℝ) :=
    busemann_term_antitone o β x ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma busemann_self (o : Y) (β : GeodesicRay o) : busemann o β o = 0 := by
  unfold busemann
  simp [ray_dist_zero]

lemma busemann_sub_le (o : Y) (β : GeodesicRay o) (x y : Y) :
    busemann o β x - busemann o β y ≤ dist x y := by
  have h : busemann o β x ≤ dist x y + busemann o β y :=
    le_of_tendsto_of_tendsto (tendsto_busemann o β x)
      (tendsto_const_nhds.add (tendsto_busemann o β y))
      (Eventually.of_forall fun t => by linarith [dist_triangle x y (β t)])
  linarith

lemma busemann_lip (o : Y) (β : GeodesicRay o) (x y : Y) :
    |busemann o β x - busemann o β y| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨busemann_sub_le o β x y, by rw [dist_comm]; exact busemann_sub_le o β y x⟩

lemma continuous_busemann (o : Y) (β : GeodesicRay o) : Continuous (busemann o β) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using busemann_lip o β x y).continuous

lemma busemann_convex (hcat : IsCAT0 Y) (o : Y) (β : GeodesicRay o)
    {x y : Y} {γ : ℝ → Y} (hγ : IsGeodesicSegment x y γ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    busemann o β (γ u) ≤ (1 - u) * busemann o β x + u * busemann o β y := by
  refine le_of_tendsto_of_tendsto (tendsto_busemann o β (γ u))
    (((tendsto_busemann o β x).const_mul (1 - u)).add ((tendsto_busemann o β y).const_mul u)) ?_
  refine Eventually.of_forall fun t => ?_
  have h := cat0_dist_convex hcat hγ (seg_const (β t)) hu
  dsimp
  linarith

/-- Existence of a geodesic ray starting at an arbitrary point `x` asymptotic to `β`, together
with a defining sequence `β (φ k)` converging to it in the cone topology at `x`. -/
lemma exists_asympRay_with_seq (hcat : IsCAT0 Y) [ProperSpace Y]
    {o : Y} (β : GeodesicRay o) (x : Y) :
    ∃ (η : GeodesicRay x) (φ : ℕ → ℕ),
      StrictMono φ ∧
      TendstoRay x (fun k => β (φ k : NNReal)) η ∧
      ∀ t : NNReal, dist (η t) (β t) ≤ dist x o := by
  have hinf : Tendsto (fun n : ℕ => dist x (β (n : NNReal))) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B + dist x o)
    refine ⟨N, fun n hn => ?_⟩
    have hbn : dist o (β (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero β (n : NNReal)
    have htri := dist_triangle o x (β (n : NNReal))
    rw [dist_comm o x, hbn] at htri
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, η, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hinf
  refine ⟨η, φ, hφ, hlim, fun t => ?_⟩
  have hlim_t := ((tendstoRay_iff_rayProj hcat).mp hlim).2 t
  have hdist_lim : Tendsto (fun k => dist (rayProj hcat x (β (φ k : NNReal)) t) (β t))
      atTop (nhds (dist (η t) (β t))) := hlim_t.dist tendsto_const_nhds
  have h_rhs_lim : Tendsto (fun k : ℕ => dist x o + ((t : ℝ) / (φ k : ℝ)) * dist x o)
      atTop (nhds (dist x o)) := by
    have hdiv : Tendsto (fun k : ℕ => ((t : ℝ) / (φ k : ℝ)) * dist x o) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (t : ℝ) / (φ k : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      simpa using h1.mul tendsto_const_nhds
    simpa using tendsto_const_nhds.add hdiv
  refine le_of_tendsto_of_tendsto hdist_lim h_rhs_lim ?_
  filter_upwards [(tendsto_atTop.mp hφ.tendsto_atTop) (Nat.ceil (t : ℝ) + 1),
    (tendsto_atTop.mp ((tendstoRay_iff_rayProj hcat).mp hlim).1) ((t : ℝ) + 1)] with k hk_φ hk_d
  have ht_le : (t : ℝ) ≤ (φ k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk_φ)
  have hφ_pos : (0 : ℝ) < (φ k : ℝ) := by
    have : 1 ≤ φ k := le_trans (Nat.le_add_left 1 _) hk_φ
    exact_mod_cast this
  let m : NNReal := (φ k : NNReal)
  let d_k : ℝ := dist x (β m)
  have hk_d' : (t : ℝ) + 1 ≤ d_k := hk_d
  have hdk_pos : 0 < d_k := lt_of_lt_of_le (by linarith [t.coe_nonneg]) hk_d'
  have ht_dk : (t : ℝ) ≤ d_k := by linarith
  have hseg1 := geoSeg_spec hcat x (β m)
  have hseg2 := seg_of_ray β m
  have hm_pos : (0 : ℝ) < (m : ℝ) := hφ_pos
  have hu : (t : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.coe_nonneg hm_pos.le, (div_le_one hm_pos).mpr ht_le⟩
  have hconv := cat0_dist_convex hcat hseg1 hseg2 hu
  have hζu : Real.toNNReal ((t : ℝ) / (m : ℝ) * (m : ℝ)) = t := by
    rw [div_mul_cancel₀ _ hm_pos.ne', Real.toNNReal_coe]
  rw [dist_self, mul_zero, add_zero, hζu] at hconv
  have hconv' : dist (geoSeg hcat x (β m) ((t : ℝ) / m)) (β t) ≤ dist x o :=
    hconv.trans (by nlinarith [hu.1, dist_nonneg (x := x) (y := o)])
  have hmin : min 1 ((t : ℝ) / d_k) = (t : ℝ) / d_k := min_eq_right ((div_le_one hdk_pos).mpr ht_dk)
  have hseg_diff : dist (rayProj hcat x (β m) t) (geoSeg hcat x (β m) ((t : ℝ) / m)) ≤
      ((t : ℝ) / m) * dist x o := by
    rw [rayProj, hmin, hseg1.2.2 _ ⟨div_nonneg t.coe_nonneg hdk_pos.le, (div_le_one hdk_pos).mpr ht_dk⟩
      _ hu]
    have hdm : |d_k - (m : ℝ)| ≤ dist x o := by
      have hbm : dist o (β m) = (m : ℝ) := ray_dist_zero β m
      have h1 : d_k ≤ dist x o + (m : ℝ) := by
        simpa [d_k, hbm] using dist_triangle x o (β m)
      have h2 : (m : ℝ) ≤ dist x o + d_k := by
        have := dist_triangle o x (β m)
        rw [dist_comm o x, hbm] at this
        exact this
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have halg : |(t : ℝ) / d_k - (t : ℝ) / (m : ℝ)| * d_k = ((t : ℝ) / (m : ℝ)) * |d_k - (m : ℝ)| := by
      have heq : (t : ℝ) / d_k - (t : ℝ) / (m : ℝ) = -(((t : ℝ) / (m : ℝ)) * (d_k - (m : ℝ)) / d_k) := by
        field_simp [hdk_pos.ne', hm_pos.ne']; ring
      rw [heq, abs_neg, abs_div, abs_mul, abs_of_nonneg (div_nonneg t.coe_nonneg hm_pos.le),
        abs_of_pos hdk_pos, div_mul_cancel₀ _ hdk_pos.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left hdm (div_nonneg t.coe_nonneg hm_pos.le)
  calc dist (rayProj hcat x (β (φ k : NNReal)) t) (β t)
      ≤ dist (rayProj hcat x (β m) t) (geoSeg hcat x (β m) ((t : ℝ) / m)) +
          dist (geoSeg hcat x (β m) ((t : ℝ) / m)) (β t) := dist_triangle _ _ _
    _ ≤ ((t : ℝ) / m) * dist x o + dist x o := add_le_add hseg_diff hconv'
    _ = dist x o + ((t : ℝ) / (φ k : ℝ)) * dist x o := by simp [m]; ring

/-- The unique geodesic ray starting at `x` that stays at bounded distance from `β`. -/
noncomputable def asympRay (hcat : IsCAT0 Y) [ProperSpace Y]
    {o : Y} (β : GeodesicRay o) (x : Y) : GeodesicRay x :=
  Classical.choose (exists_asympRay_with_seq hcat β x)

lemma dist_asympRay_le (hcat : IsCAT0 Y) [ProperSpace Y]
    {o : Y} (β : GeodesicRay o) (x : Y) (t : NNReal) :
    dist (asympRay hcat β x t) (β t) ≤ dist x o :=
  (Classical.choose_spec (exists_asympRay_with_seq hcat β x)).choose_spec.2.2 t

lemma asympRay_unique (hcat : IsCAT0 Y) [ProperSpace Y]
    {o : Y} (β : GeodesicRay o) (x : Y) (η : GeodesicRay x)
    (hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (η t) (β t) ≤ C) :
    η = asympRay hcat β x := by
  rcases hbdd with ⟨C, hC⟩
  refine ray_eq_of_bdd_dist hcat ⟨C + dist x o, fun t => ?_⟩
  calc dist (η t) (asympRay hcat β x t)
      ≤ dist (η t) (β t) + dist (β t) (asympRay hcat β x t) := dist_triangle _ _ _
    _ = dist (η t) (β t) + dist (asympRay hcat β x t) (β t) := by rw [dist_comm (β t)]
    _ ≤ C + dist x o := add_le_add (hC t) (dist_asympRay_le hcat β x t)

lemma asympRay_mem_of_closed_convex (hcat : IsCAT0 Y) [ProperSpace Y]
    {C : Set Y} (hC_cl : IsClosed C) (hC_conv : IsGeodesicallyConvex C)
    {q : Y} (β : GeodesicRay q) (hβ : ∀ t : NNReal, β t ∈ C)
    {x : Y} (hx : x ∈ C) (t : NNReal) :
    asympRay hcat β x t ∈ C := by
  have hspec := (Classical.choose_spec (exists_asympRay_with_seq hcat β x)).choose_spec
  let φ := Classical.choose (Classical.choose_spec (exists_asympRay_with_seq hcat β x))
  have hlim_t : Tendsto (fun k => rayProj hcat x (β (φ k : NNReal)) t)
      atTop (nhds (asympRay hcat β x t)) :=
    ((tendstoRay_iff_rayProj hcat).mp hspec.2.1).2 t
  refine hC_cl.mem_of_tendsto hlim_t (Eventually.of_forall fun k => ?_)
  have h01 : min 1 ((t : ℝ) / dist x (β (φ k : NNReal))) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg t.coe_nonneg dist_nonneg), min_le_left _ _⟩
  exact hC_conv x hx (β (φ k : NNReal)) (hβ _) _ (geoSeg_spec hcat x (β (φ k : NNReal))) _ h01

lemma busemann_shift (hcat : IsCAT0 Y) [ProperSpace Y]
    {o : Y} (β : GeodesicRay o) {x : Y} (η : GeodesicRay x)
    (hbdd : ∃ C : ℝ, ∀ t : NNReal, dist (η t) (β t) ≤ C) (s : NNReal) :
    busemann o β (η s) = busemann o β x - (s : ℝ) := by
  rw [asympRay_unique hcat β x η hbdd]
  let η₀ := asympRay hcat β x
  apply le_antisymm
  · let φ := Classical.choose (Classical.choose_spec (exists_asympRay_with_seq hcat β x))
    have hspec := (Classical.choose_spec (exists_asympRay_with_seq hcat β x)).choose_spec
    have hφ : StrictMono φ := hspec.1
    have hlim : TendstoRay x (fun k => β (φ k : NNReal)) η₀ := hspec.2.1
    have hφ_nn : Tendsto (fun k : ℕ => (φ k : NNReal)) atTop atTop :=
      tendsto_nnreal_natCast.comp hφ.tendsto_atTop
    have hb_η : Tendsto (fun k : ℕ => dist (η₀ s) (β (φ k : NNReal)) - (φ k : ℝ))
        atTop (nhds (busemann o β (η₀ s))) := by
      simpa [Function.comp_def, NNReal.coe_natCast] using (tendsto_busemann o β (η₀ s)).comp hφ_nn
    have hb_x : Tendsto (fun k : ℕ => dist x (β (φ k : NNReal)) - (φ k : ℝ))
        atTop (nhds (busemann o β x)) := by
      simpa [Function.comp_def, NNReal.coe_natCast] using (tendsto_busemann o β x).comp hφ_nn
    have hproj : Tendsto (fun k : ℕ => dist (η₀ s) (rayProj hcat x (β (φ k : NNReal)) s))
        atTop (nhds 0) := by
      simpa [dist_self] using
        (tendsto_const_nhds (x := η₀ s)).dist (((tendstoRay_iff_rayProj hcat).mp hlim).2 s)
    have hrhs : Tendsto (fun k : ℕ =>
        dist (η₀ s) (rayProj hcat x (β (φ k : NNReal)) s) +
          (dist x (β (φ k : NNReal)) - (φ k : ℝ)) - (s : ℝ))
        atTop (nhds (busemann o β x - (s : ℝ))) := by
      simpa using (hproj.add hb_x).sub tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hb_η hrhs ?_
    filter_upwards [(tendsto_atTop.mp ((tendstoRay_iff_rayProj hcat).mp hlim).1) ((s : ℝ) + 1)]
      with k hk
    let d_k := dist x (β (φ k : NNReal))
    have hk' : (s : ℝ) + 1 ≤ d_k := hk
    have hdk_pos : 0 < d_k := lt_of_lt_of_le (by linarith [s.coe_nonneg]) hk'
    have hs_dk : (s : ℝ) ≤ d_k := by linarith
    have hmin : min 1 ((s : ℝ) / d_k) = (s : ℝ) / d_k :=
      min_eq_right ((div_le_one hdk_pos).mpr hs_dk)
    have hseg_r : dist (rayProj hcat x (β (φ k : NNReal)) s) (β (φ k : NNReal)) = d_k - (s : ℝ) := by
      rw [rayProj, hmin, seg_dist_right (geoSeg_spec hcat x (β (φ k : NNReal)))
        ⟨div_nonneg s.coe_nonneg hdk_pos.le, (div_le_one hdk_pos).mpr hs_dk⟩]
      change (1 - (s : ℝ) / d_k) * d_k = d_k - (s : ℝ)
      field_simp [hdk_pos.ne']
    have htri := dist_triangle (η₀ s) (rayProj hcat x (β (φ k : NNReal)) s) (β (φ k : NNReal))
    rw [hseg_r] at htri
    dsimp [d_k] at htri ⊢
    linarith
  · have h := busemann_sub_le o β x (η₀ s)
    rw [ray_dist_zero η₀ s] at h
    linarith

lemma dist_ray_sq_le_of_busemann (hcat : IsCAT0 Y) {o : Y}
    (ξ β : GeodesicRay o) (R : NNReal) :
    dist (ξ R) (β R) ^ 2 ≤ 2 * (R : ℝ) ^ 2 + 2 * (R : ℝ) * busemann o β (ξ R) := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ R from R.coe_nonneg) with hR0 | hRpos
  · have hR' : R = 0 := by ext; exact hR0.symm
    subst hR'
    simp [ξ.map_zero', β.map_zero', dist_self]
  · let b : ℕ → ℝ := fun n => dist (ξ R) (β (n : NNReal)) - (n : ℝ)
    have hb_lim : Tendsto b atTop (nhds (busemann o β (ξ R))) := by
      simpa [b, Function.comp_def, NNReal.coe_natCast] using
        (tendsto_busemann o β (ξ R)).comp tendsto_nnreal_natCast
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrhs_lim : Tendsto (fun n : ℕ =>
        2 * (R : ℝ) ^ 2 - (R : ℝ) ^ 3 * ((1 : ℝ) / (n : ℝ)) +
          2 * (R : ℝ) * b n + (R : ℝ) * (b n) ^ 2 * ((1 : ℝ) / (n : ℝ)))
        atTop (nhds (2 * (R : ℝ) ^ 2 + 2 * (R : ℝ) * busemann o β (ξ R))) := by
      have h1 : Tendsto (fun n : ℕ => (R : ℝ) ^ 3 * ((1 : ℝ) / (n : ℝ))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hinv
      have h2 : Tendsto (fun n : ℕ => 2 * (R : ℝ) * b n)
          atTop (nhds (2 * (R : ℝ) * busemann o β (ξ R))) :=
        tendsto_const_nhds.mul hb_lim
      have h3 : Tendsto (fun n : ℕ => (R : ℝ) * (b n) ^ 2 * ((1 : ℝ) / (n : ℝ)))
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul (hb_lim.pow 2)).mul hinv
      simpa using ((tendsto_const_nhds.sub h1).add h2).add h3
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (R : ℝ) + 1)] with n hn
    have hRn : (R : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
    have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hRpos hRn
    have hcat1 := hcat.2 o (ξ R) (β (n : NNReal)) (fun t => ξ (Real.toNNReal (t * (R : ℝ))))
      (fun t => β (Real.toNNReal (t * ((n : NNReal) : ℝ))))
      (seg_of_ray ξ R) (seg_of_ray β (n : NNReal))
      1 ⟨zero_le_one, le_rfl⟩
      ((R : ℝ) / (n : ℝ)) ⟨div_nonneg hRpos.le hnpos.le, (div_le_one hnpos).mpr hRn⟩
    have hsub1 : Real.toNNReal (1 * (R : ℝ)) = R := by simp
    have hsub2 : Real.toNNReal ((R : ℝ) / (n : ℝ) * ((n : NNReal) : ℝ)) = R := by
      rw [NNReal.coe_natCast, div_mul_cancel₀ _ hnpos.ne', Real.toNNReal_coe]
    have hd1 : dist o (ξ R) = (R : ℝ) := ray_dist_zero ξ R
    have hd2 : dist o (β (n : NNReal)) = (n : ℝ) := by simpa using ray_dist_zero β (n : NNReal)
    rw [hsub1, hsub2, hd1, hd2] at hcat1
    have hbn : dist (ξ R) (β (n : NNReal)) = (n : ℝ) + b n := by dsimp [b]; ring
    rw [hbn] at hcat1
    have halg : (1 ^ 2 - 1 * ((R : ℝ) / (n : ℝ))) * (R : ℝ) ^ 2 +
        (((R : ℝ) / (n : ℝ)) ^ 2 - 1 * ((R : ℝ) / (n : ℝ))) * (n : ℝ) ^ 2 +
        1 * ((R : ℝ) / (n : ℝ)) * ((n : ℝ) + b n) ^ 2 =
        2 * (R : ℝ) ^ 2 - (R : ℝ) ^ 3 * ((1 : ℝ) / (n : ℝ)) +
          2 * (R : ℝ) * b n + (R : ℝ) * (b n) ^ 2 * ((1 : ℝ) / (n : ℝ)) := by
      field_simp [hnpos.ne']; ring
    exact hcat1.trans_eq halg

lemma titsAngle_le_of_busemann_le (hcat : IsCAT0 Y) {o : Y}
    (ξ β : GeodesicRay o) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hb : ∀ s : NNReal, busemann o β (ξ s) ≤ -(s : ℝ) * Real.cos θ) :
    titsAngle ξ β ≤ θ := by
  have htrig : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h1, Real.cos_two_mul, Real.sin_sq]
    ring
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsup : (⨆ t : Set.Ioi (0 : ℝ),
      dist (ξ ⟨t.1, t.2.le⟩) (β ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤ Real.sin (θ / 2) := by
    refine ciSup_le fun t => ?_
    let s : NNReal := ⟨t.1, t.2.le⟩
    have hs_pos : (0 : ℝ) < t.1 := t.2
    have hsq := dist_ray_sq_le_of_busemann hcat ξ β s
    have hbs : 2 * (s : ℝ) * busemann o β (ξ s) ≤ 2 * (s : ℝ) * (-(s : ℝ) * Real.cos θ) :=
      mul_le_mul_of_nonneg_left (hb s) (by positivity)
    have hsq2 : dist (ξ s) (β s) ^ 2 ≤ (2 * t.1 * Real.sin (θ / 2)) ^ 2 := by
      have h1 : dist (ξ s) (β s) ^ 2 ≤ 2 * (s : ℝ) ^ 2 * (1 - Real.cos θ) := by
        linarith
      rw [htrig] at h1
      convert h1 using 1
      change (2 * t.1 * Real.sin (θ / 2)) ^ 2 = 2 * t.1 ^ 2 * (2 * Real.sin (θ / 2) ^ 2)
      ring
    have hnn_rhs : 0 ≤ 2 * t.1 * Real.sin (θ / 2) := by positivity
    have hd_le : dist (ξ s) (β s) ≤ 2 * t.1 * Real.sin (θ / 2) := by
      nlinarith [dist_nonneg (x := ξ s) (y := β s)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold titsAngle
  have harc := Real.arcsin_le_arcsin hsup
  rw [Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])] at harc
  linarith

lemma dist_ray_xy_sq_le_of_angle_le_pi_div_two (hcat : IsCAT0 Y) {o : Y}
    {ξ β : GeodesicRay o} (hang : titsAngle ξ β ≤ Real.pi / 2) (x y : NNReal) :
    dist (ξ x) (β y) ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
  let R : NNReal := max (max x y) 1
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_right (max x y) 1
  have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR1
  have hxR : (x : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (le_max_left x y).trans (le_max_left (max x y) 1)
  have hyR : (y : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (le_max_right x y).trans (le_max_left (max x y) 1)
  have hR_sq : dist (ξ R) (β R) ^ 2 ≤ 2 * (R : ℝ) ^ 2 := by
    have hrat : dist (ξ R) (β R) / (2 * (R : ℝ)) ≤ Real.sin (titsAngle ξ β / 2) := by
      rw [sin_half_titsAngle]
      exact le_ciSup (titsAngle_ratio_bddAbove ξ β) ⟨(R : ℝ), hRpos⟩
    have hsin : Real.sin (titsAngle ξ β / 2) ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [titsAngle_nonneg ξ β, Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
      linarith
    have hd : dist (ξ R) (β R) ≤ Real.sqrt 2 * (R : ℝ) := by
      have h1 := (div_le_iff₀ (show (0 : ℝ) < 2 * (R : ℝ) by linarith)).mp (hrat.trans hsin)
      linarith
    have hsq : dist (ξ R) (β R) ^ 2 ≤ (Real.sqrt 2 * (R : ℝ)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd 2
    calc dist (ξ R) (β R) ^ 2 ≤ (Real.sqrt 2 * (R : ℝ)) ^ 2 := hsq
      _ = Real.sqrt 2 ^ 2 * (R : ℝ) ^ 2 := by ring
      _ = 2 * (R : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hcat1 := hcat.2 o (ξ R) (β R)
    (fun t => ξ (Real.toNNReal (t * (R : ℝ))))
    (fun t => β (Real.toNNReal (t * (R : ℝ))))
    (seg_of_ray ξ R) (seg_of_ray β R)
    ((x : ℝ) / (R : ℝ)) ⟨div_nonneg x.coe_nonneg hRpos.le, (div_le_one hRpos).mpr hxR⟩
    ((y : ℝ) / (R : ℝ)) ⟨div_nonneg y.coe_nonneg hRpos.le, (div_le_one hRpos).mpr hyR⟩
  have hsubx : Real.toNNReal ((x : ℝ) / (R : ℝ) * (R : ℝ)) = x := by
    rw [div_mul_cancel₀ _ hRpos.ne', Real.toNNReal_coe]
  have hsuby : Real.toNNReal ((y : ℝ) / (R : ℝ) * (R : ℝ)) = y := by
    rw [div_mul_cancel₀ _ hRpos.ne', Real.toNNReal_coe]
  rw [hsubx, hsuby, ray_dist_zero ξ R, ray_dist_zero β R] at hcat1
  have hmul : ((x : ℝ) / (R : ℝ)) * ((y : ℝ) / (R : ℝ)) * dist (ξ R) (β R) ^ 2 ≤
      ((x : ℝ) / (R : ℝ)) * ((y : ℝ) / (R : ℝ)) * (2 * (R : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hR_sq (by positivity)
  have halg : (((x : ℝ) / (R : ℝ)) ^ 2 - ((x : ℝ) / (R : ℝ)) * ((y : ℝ) / (R : ℝ))) * (R : ℝ) ^ 2 +
      (((y : ℝ) / (R : ℝ)) ^ 2 - ((x : ℝ) / (R : ℝ)) * ((y : ℝ) / (R : ℝ))) * (R : ℝ) ^ 2 +
      ((x : ℝ) / (R : ℝ)) * ((y : ℝ) / (R : ℝ)) * (2 * (R : ℝ) ^ 2) =
      (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    field_simp [hRpos.ne']; ring
  linarith

/-- Characterization of `titsAngle ξ β ≤ π / 2` by nonpositivity of `busemann o β` along `ξ`. -/
lemma busemann_ray_le_iff (hcat : IsCAT0 Y) {o : Y} (ξ β : GeodesicRay o) :
    (∀ s : NNReal, busemann o β (ξ s) ≤ 0) ↔ titsAngle ξ β ≤ Real.pi / 2 := by
  constructor
  · intro hb
    refine titsAngle_le_of_busemann_le hcat ξ β
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ fun s => ?_
    rw [Real.cos_pi_div_two, mul_zero]
    exact hb s
  · intro hang s
    have hseq : Tendsto (fun n : ℕ => dist (ξ s) (β ((n + 1 : ℕ) : NNReal)) - ((n + 1 : ℕ) : ℝ))
        atTop (nhds (busemann o β (ξ s))) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : NNReal)) atTop atTop :=
        tendsto_nnreal_natCast.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, NNReal.coe_natCast] using (tendsto_busemann o β (ξ s)).comp h1
    have hrhs : Tendsto (fun n : ℕ => (s : ℝ) ^ 2 / (2 * ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop h1
    refine le_of_tendsto_of_tendsto hseq hrhs (Eventually.of_forall fun n => ?_)
    let m : NNReal := ((n + 1 : ℕ) : NNReal)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    have hsq := dist_ray_xy_sq_le_of_angle_le_pi_div_two hcat hang s m
    have hsq2 : (s : ℝ) ^ 2 + (m : ℝ) ^ 2 ≤ ((m : ℝ) + (s : ℝ) ^ 2 / (2 * (m : ℝ))) ^ 2 := by
      have h0 : 0 ≤ ((s : ℝ) ^ 2 / (2 * (m : ℝ))) ^ 2 := sq_nonneg _
      have hid : ((m : ℝ) + (s : ℝ) ^ 2 / (2 * (m : ℝ))) ^ 2 - ((s : ℝ) ^ 2 + (m : ℝ) ^ 2) =
          ((s : ℝ) ^ 2 / (2 * (m : ℝ))) ^ 2 := by
        field_simp [hm_pos.ne']; ring
      linarith
    have htot : dist (ξ s) (β m) ^ 2 ≤ ((m : ℝ) + (s : ℝ) ^ 2 / (2 * (m : ℝ))) ^ 2 :=
      hsq.trans hsq2
    have hnn : 0 ≤ (m : ℝ) + (s : ℝ) ^ 2 / (2 * (m : ℝ)) := by positivity
    have hd : dist (ξ s) (β m) ≤ (m : ℝ) + (s : ℝ) ^ 2 / (2 * (m : ℝ)) := by
      nlinarith [dist_nonneg (x := ξ s) (y := β m)]
    change dist (ξ s) (β m) - (m : ℝ) ≤ (s : ℝ) ^ 2 / (2 * (m : ℝ))
    linarith

private lemma titsAngle_eq_of_bdd_dist (hcat : IsCAT0 Y) {o₁ o₂ : Y}
    {ξ₁ ξ₂ : GeodesicRay o₁} {η₁ η₂ : GeodesicRay o₂}
    (h₁ : ∃ C₁ : ℝ, ∀ t : NNReal, dist (ξ₁ t) (η₁ t) ≤ C₁)
    (h₂ : ∃ C₂ : ℝ, ∀ t : NNReal, dist (ξ₂ t) (η₂ t) ≤ C₂) :
    titsAngle η₁ η₂ = titsAngle ξ₁ ξ₂ := by
  have hhalf : ∀ {p₁ p₂ : Y} {α₁ α₂ : GeodesicRay p₁} {β₁ β₂ : GeodesicRay p₂},
      (∃ C₁ : ℝ, ∀ t : NNReal, dist (α₁ t) (β₁ t) ≤ C₁) →
      (∃ C₂ : ℝ, ∀ t : NNReal, dist (α₂ t) (β₂ t) ≤ C₂) →
      (⨆ t : Set.Ioi (0 : ℝ), dist (β₁ ⟨t.1, t.2.le⟩) (β₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) ≤
      (⨆ t : Set.Ioi (0 : ℝ), dist (α₁ ⟨t.1, t.2.le⟩) (α₂ ⟨t.1, t.2.le⟩) / (2 * t.1)) := by
    intro p₁ p₂ α₁ α₂ β₁ β₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    let S := ⨆ t : Set.Ioi (0 : ℝ), dist (α₁ ⟨t.1, t.2.le⟩) (α₂ ⟨t.1, t.2.le⟩) / (2 * t.1)
    let K := max C₁ 0 + max C₂ 0
    refine ciSup_le fun t => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max t.1 (K / ε))
    have htpos : 0 < t.1 := t.2
    have hMpos : (0 : ℝ) < (M : ℝ) :=
      lt_of_lt_of_le htpos (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM))
    have htM : t.1 ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
    have hmono := titsAngle_ratio_mono hcat β₁ β₂ (s := t) (t := ⟨(M : ℝ), hMpos⟩) htM
    let M' : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have htri : dist (β₁ M') (β₂ M') ≤ dist (α₁ M') (α₂ M') + K := by
      have h4 := dist_triangle4 (β₁ M') (α₁ M') (α₂ M') (β₂ M')
      rw [dist_comm (β₁ M') (α₁ M')] at h4
      have hc1 : dist (α₁ M') (β₁ M') ≤ max C₁ 0 := (hC₁ M').trans (le_max_left _ _)
      have hc2 : dist (α₂ M') (β₂ M') ≤ max C₂ 0 := (hC₂ M').trans (le_max_left _ _)
      linarith
    have hleS : dist (α₁ M') (α₂ M') / (2 * (M : ℝ)) ≤ S :=
      le_ciSup (titsAngle_ratio_bddAbove α₁ α₂) ⟨(M : ℝ), hMpos⟩
    have hKε : K / (2 * (M : ℝ)) ≤ ε := by
      have h1 : K / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
      have h2 : K < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      have hnn : 0 ≤ K := by positivity
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hsplit : (dist (α₁ M') (α₂ M') + K) / (2 * (M : ℝ)) =
        dist (α₁ M') (α₂ M') / (2 * (M : ℝ)) + K / (2 * (M : ℝ)) := by
      field_simp [hMpos.ne']
    exact hmono.trans ((div_le_div_of_nonneg_right htri (by linarith)).trans (by linarith))
  have h1' : ∃ C₁ : ℝ, ∀ t : NNReal, dist (η₁ t) (ξ₁ t) ≤ C₁ := by
    rcases h₁ with ⟨C₁, hC₁⟩; exact ⟨C₁, fun t => by rw [dist_comm]; exact hC₁ t⟩
  have h2' : ∃ C₂ : ℝ, ∀ t : NNReal, dist (η₂ t) (ξ₂ t) ≤ C₂ := by
    rcases h₂ with ⟨C₂, hC₂⟩; exact ⟨C₂, fun t => by rw [dist_comm]; exact hC₂ t⟩
  unfold titsAngle
  rw [le_antisymm (hhalf h₁ h₂) (hhalf h1' h2')]

lemma ray_eq_of_titsAngle_eq_zero {o : Y} {ξ η : GeodesicRay o}
    (h : titsAngle ξ η = 0) : ξ = η := by
  have hsin := sin_half_titsAngle ξ η
  rw [h, zero_div, Real.sin_zero] at hsin
  ext s
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from s.coe_nonneg) with hs0 | hspos
  · have hs' : s = 0 := by ext; exact hs0.symm
    subst hs'
    rw [ξ.map_zero', η.map_zero']
  · have hle : dist (ξ s) (η s) / (2 * (s : ℝ)) ≤ 0 := by
      rw [hsin]
      exact le_ciSup (titsAngle_ratio_bddAbove ξ η) ⟨(s : ℝ), hspos⟩
    have hnn : 0 ≤ dist (ξ s) (η s) / (2 * (s : ℝ)) :=
      titsAngle_ratio_nonneg ξ η ⟨(s : ℝ), hspos⟩
    have heq : dist (ξ s) (η s) / (2 * (s : ℝ)) = 0 := le_antisymm hle hnn
    have hd0 : dist (ξ s) (η s) = 0 := by
      rcases div_eq_zero_iff.mp heq with h0 | h0
      · exact h0
      · linarith
    exact dist_eq_zero.mp hd0

end Busemann

/-! ### 2. Spherical Join Geometry on `(∂Y, ∠_T)` -/

section SphericalJoin

variable {Y : Type*} [MetricSpace Y] {o : Y}

lemma join_angle_eq_pi_div_two {A B : Set (GeodesicRay o)}
    (hj : IsSphericalJoinOf titsAngle A B) {a b : GeodesicRay o} (ha : a ∈ A) (hb : b ∈ B) :
    titsAngle a b = Real.pi / 2 := by
  rcases hj with ⟨_, _, hbounds, joinPt, h0, hpi2, _, hcos⟩
  let t₀ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
  let t₁ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩
  have hc := hcos ⟨a, ha⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨b, hb⟩ t₀ t₁
  rw [h0 ⟨a, ha⟩ ⟨b, hb⟩, hpi2 ⟨a, ha⟩ ⟨b, hb⟩] at hc
  have hc0 : Real.cos (titsAngle a b) = Real.cos (Real.pi / 2) := by
    simp [t₀, t₁, Real.cos_pi_div_two, Real.sin_zero] at hc ⊢
    exact hc
  exact Real.injOn_cos (hbounds a b) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hc0

lemma join_antipode_mem_left {A B : Set (GeodesicRay o)}
    (hj : IsSphericalJoinOf titsAngle A B) {a z : GeodesicRay o}
    (ha : a ∈ A) (hang : titsAngle a z = Real.pi) : z ∈ A := by
  rcases hj with ⟨_, _, _, joinPt, h0, _, hsurj, hcos⟩
  obtain ⟨a₂, b₂, t, rfl⟩ := hsurj z
  let t₀ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
  have hc := hcos a₂ ⟨a, ha⟩ b₂ b₂ t t₀
  rw [h0 ⟨a, ha⟩ b₂, titsAngle_symm, hang] at hc
  simp only [t₀, Real.cos_pi, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, zero_mul, add_zero] at hc
  have hct_nn : 0 ≤ Real.cos t.1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [t.2.1, Real.pi_pos], t.2.2⟩
  have hca_ge : -1 ≤ Real.cos (titsAngle a₂.1 a) := Real.neg_one_le_cos _
  have h1 : Real.cos t.1 * (-1) ≤ Real.cos t.1 * Real.cos (titsAngle a₂.1 a) :=
    mul_le_mul_of_nonneg_left hca_ge hct_nn
  have hct_eq : Real.cos t.1 = Real.cos 0 := by
    rw [Real.cos_zero]
    linarith [Real.cos_le_one t.1]
  have ht0 : t.1 = 0 := Real.injOn_cos ⟨t.2.1, by linarith [t.2.2, Real.pi_pos]⟩
    ⟨le_rfl, Real.pi_pos.le⟩ hct_eq
  have ht_eq : t = t₀ := Subtype.ext ht0
  rw [ht_eq, h0 a₂ b₂]
  exact a₂.2

lemma join_antipode_mem_right {A B : Set (GeodesicRay o)}
    (hj : IsSphericalJoinOf titsAngle A B) {b z : GeodesicRay o}
    (hb : b ∈ B) (hang : titsAngle b z = Real.pi) : z ∈ B := by
  rcases hj with ⟨_, _, _, joinPt, _, hpi2, hsurj, hcos⟩
  obtain ⟨a₂, b₂, t, rfl⟩ := hsurj z
  let t₁ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩
  have hc := hcos a₂ a₂ b₂ ⟨b, hb⟩ t t₁
  rw [hpi2 a₂ ⟨b, hb⟩, titsAngle_symm, hang] at hc
  simp only [t₁, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, zero_mul, zero_add, mul_one] at hc
  have hst_nn : 0 ≤ Real.sin t.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 (by linarith [t.2.2, Real.pi_pos])
  have hcb_ge : -1 ≤ Real.cos (titsAngle b₂.1 b) := Real.neg_one_le_cos _
  have h1 : Real.sin t.1 * (-1) ≤ Real.sin t.1 * Real.cos (titsAngle b₂.1 b) :=
    mul_le_mul_of_nonneg_left hcb_ge hst_nn
  have hst_eq : Real.sin t.1 = Real.sin (Real.pi / 2) := by
    rw [Real.sin_pi_div_two]
    linarith [Real.sin_le_one t.1]
  have ht1 : t.1 = Real.pi / 2 := Real.injOn_sin
    ⟨by linarith [t.2.1, Real.pi_pos], t.2.2⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hst_eq
  have ht_eq : t = t₁ := Subtype.ext ht1
  rw [ht_eq, hpi2 a₂ b₂]
  exact b₂.2

lemma join_mem_left_iff {A B : Set (GeodesicRay o)}
    (hj : IsSphericalJoinOf titsAngle A B)
    (hant : ∀ ξ : GeodesicRay o, ∃ η : GeodesicRay o, titsAngle ξ η = Real.pi)
    (ξ : GeodesicRay o) :
    ξ ∈ A ↔ ∀ β ∈ B, titsAngle ξ β ≤ Real.pi / 2 := by
  constructor
  · intro hξ β hβ
    exact (join_angle_eq_pi_div_two hj hξ hβ).le
  · intro hle
    have hj' := hj
    rcases hj with ⟨_, _, _, joinPt, h0, hpi2, hsurj, hcos⟩
    obtain ⟨a, b, t, rfl⟩ := hsurj ξ
    obtain ⟨b_star, hb_star_ang⟩ := hant b.1
    have hb_star : b_star ∈ B := join_antipode_mem_right hj' b.2 hb_star_ang
    let t₀ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
    let t₁ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩
    have hc := hcos a a b ⟨b_star, hb_star⟩ t t₁
    rw [hpi2 a ⟨b_star, hb_star⟩, hb_star_ang] at hc
    simp only [t₁, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi,
      mul_zero, zero_mul, zero_add, mul_one, mul_neg_one] at hc
    have hang_le : titsAngle (joinPt a b t) b_star ≤ Real.pi / 2 := hle b_star hb_star
    have hcos_nn : 0 ≤ Real.cos (titsAngle (joinPt a b t) b_star) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [titsAngle_nonneg (joinPt a b t) b_star, Real.pi_pos], hang_le⟩
    have hst_nn : 0 ≤ Real.sin t.1 :=
      Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 (by linarith [t.2.2, Real.pi_pos])
    have hst_eq : Real.sin t.1 = Real.sin 0 := by
      rw [Real.sin_zero]
      linarith
    have ht0 : t.1 = 0 := Real.injOn_sin
      ⟨by linarith [t.2.1, Real.pi_pos], t.2.2⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hst_eq
    have ht_eq : t = t₀ := Subtype.ext ht0
    rw [ht_eq, h0 a b]
    exact a.2

end SphericalJoin

/-! ### 3. Horoball Intersection `Q` -/

section HoroballSet

variable {Y : Type*} [MetricSpace Y] {o : Y}

lemma horoballInter_bdry (hcat : IsCAT0 Y) {A B : Set (GeodesicRay o)}
    (hj : IsSphericalJoinOf titsAngle A B)
    (hant : ∀ ξ : GeodesicRay o, ∃ η : GeodesicRay o, titsAngle ξ η = Real.pi) :
    let Q : Set Y := {y : Y | ∀ β ∈ B, busemann o β y ≤ 0}
    ∀ ξ : GeodesicRay o, ξ ∈ A ↔
      ∃ (q : Y) (η : GeodesicRay q), (∀ t, η t ∈ Q) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀ := by
  intro Q ξ
  rw [join_mem_left_iff hj hant ξ]
  constructor
  · intro hξ
    refine ⟨o, ξ, fun t β hβ => (busemann_ray_le_iff hcat ξ β).mpr (hξ β hβ) t,
      0, fun t => by simp [dist_self]⟩
  · rintro ⟨q, η, hηQ, C₀, hC₀⟩ β hβ
    rw [← busemann_ray_le_iff hcat ξ β]
    intro s
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let K := max C₀ 0
    obtain ⟨M, hM⟩ := exists_nat_gt (max ((s : ℝ) + 1) ((s : ℝ) * K / ε))
    have hsM : (s : ℝ) < (M : ℝ) := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hM.le)
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt s.coe_nonneg hsM
    let R : NNReal := ⟨(M : ℝ), hMpos.le⟩
    have hRpos : (0 : ℝ) < (R : ℝ) := hMpos
    have hu : (s : ℝ) / (R : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg s.coe_nonneg hRpos.le, (div_le_one hRpos).mpr hsM.le⟩
    have hconv := busemann_convex hcat o β (seg_of_ray ξ R) hu
    have hsub : Real.toNNReal ((s : ℝ) / (R : ℝ) * (R : ℝ)) = s := by
      rw [div_mul_cancel₀ _ hRpos.ne', Real.toNNReal_coe]
    rw [hsub, busemann_self, mul_zero, zero_add] at hconv
    have hbR : busemann o β (ξ R) ≤ K := by
      have h1 := busemann_sub_le o β (ξ R) (η R)
      have h2 : busemann o β (η R) ≤ 0 := hηQ R β hβ
      have h3 : dist (ξ R) (η R) ≤ K := (hC₀ R).trans (le_max_left _ _)
      linarith
    have hle1 : ((s : ℝ) / (R : ℝ)) * busemann o β (ξ R) ≤ ((s : ℝ) / (R : ℝ)) * K :=
      mul_le_mul_of_nonneg_left hbR hu.1
    have hle2 : ((s : ℝ) / (R : ℝ)) * K ≤ ε := by
      have h1 : (s : ℝ) * K / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
      have h2 : (s : ℝ) * K < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      change ((s : ℝ) / (M : ℝ)) * K ≤ ε
      have h3 : ((s : ℝ) / (M : ℝ)) * K = ((s : ℝ) * K) / (M : ℝ) := by ring
      rw [h3, div_le_iff₀ hMpos]
      linarith
    exact hconv.trans (hle1.trans hle2)

end HoroballSet

/-! ### 4. CAT(0) Nearest-Point Inequality and Shifting `C` Along `β ∈ B` -/

section CoreShifting

variable {Y : Type*} [MetricSpace Y]

lemma cat0_nearest_point_obtuse (hcat : IsCAT0 Y)
    {C : Set Y} (hC_conv : IsGeodesicallyConvex C) {p q : Y} (hpC : p ∈ C) (hqC : q ∈ C)
    (x : Y) (hp : ∀ c ∈ C, dist x p ≤ dist x c) :
    dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 := by
  by_cases hpq : dist p q = 0
  · have heq : p = q := dist_eq_zero.mp hpq
    subst heq
    simp [dist_self]
  · have hpq_pos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm hpq)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let u : ℝ := min (1 / 2) (ε / dist p q ^ 2)
    have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_pos.le, (min_le_left _ _).trans (by norm_num)⟩
    let γ := geoSeg hcat p q
    have hγu_C : γ u ∈ C := hC_conv p hpC q hqC γ (geoSeg_spec hcat p q) u hu01
    have hmin_dist : dist x p ^ 2 ≤ dist x (γ u) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hp (γ u) hγu_C) 2
    have hcat1 := hcat.2 p x q (geoSeg hcat p x) γ (geoSeg_spec hcat p x) (geoSeg_spec hcat p q)
      1 ⟨zero_le_one, le_rfl⟩ u hu01
    rw [(geoSeg_spec hcat p x).2.1, dist_comm p x] at hcat1
    have hmul : u * (dist x p ^ 2 + (1 - u) * dist p q ^ 2) ≤ u * dist x q ^ 2 := by
      nlinarith [hmin_dist, hcat1]
    have hdiv : dist x p ^ 2 + (1 - u) * dist p q ^ 2 ≤ dist x q ^ 2 :=
      le_of_mul_le_mul_left hmul hu_pos
    have hu_eps : u * dist p q ^ 2 ≤ ε := by
      calc u * dist p q ^ 2 ≤ (ε / dist p q ^ 2) * dist p q ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = ε := div_mul_cancel₀ _ (sq_pos_of_pos hpq_pos).ne'
    linarith

lemma cat0_nearest_point_lip (hcat : IsCAT0 Y)
    {C : Set Y} (hC_conv : IsGeodesicallyConvex C) {p q : Y} (hpC : p ∈ C) (hqC : q ∈ C)
    {x y : Y} (hp : ∀ c ∈ C, dist x p ≤ dist x c) (hq : ∀ c ∈ C, dist y q ≤ dist y c) :
    dist p q ≤ dist x y := by
  have hob1 : dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2 :=
    cat0_nearest_point_obtuse hcat hC_conv hpC hqC x hp
  have hob2 : dist y q ^ 2 + dist p q ^ 2 ≤ dist y p ^ 2 := by
    rw [dist_comm p q]
    exact cat0_nearest_point_obtuse hcat hC_conv hqC hpC y hq
  let m := geoSeg hcat x q (1 / 2)
  have hcat1 := hcat.2 x p q (geoSeg hcat x p) (geoSeg hcat x q)
    (geoSeg_spec hcat x p) (geoSeg_spec hcat x q)
    1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [(geoSeg_spec hcat x p).2.1] at hcat1
  have hcat2 := hcat.2 x y q (geoSeg hcat x y) (geoSeg hcat x q)
    (geoSeg_spec hcat x y) (geoSeg_spec hcat x q)
    1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [(geoSeg_spec hcat x y).2.1] at hcat2
  have htri : dist y p ≤ dist p m + dist y m := by
    linarith [dist_triangle y m p, dist_comm p m]
  have htri_sq : dist y p ^ 2 ≤ 2 * dist p m ^ 2 + 2 * dist y m ^ 2 := by
    have h1 : dist y p ^ 2 ≤ (dist p m + dist y m) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith [sq_nonneg (dist p m - dist y m)]
  change dist p m ^ 2 ≤ _ at hcat1
  change dist y m ^ 2 ≤ _ at hcat2
  have hsq : dist p q ^ 2 ≤ dist x y ^ 2 := by linarith
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := x) (y := y)]

lemma busemann_const_on_minimal_core [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    {A B : Set (GeodesicRay o)} (hj : IsSphericalJoinOf titsAngle A B)
    {C : Set Y} (hC_cl : IsClosed C) (hC_conv : IsGeodesicallyConvex C)
    (hC_bdry : ∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
      (∀ t, η t ∈ C) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀)
    (hC_min : ∀ D : Set Y, D ⊆ C → D.Nonempty → IsClosed D → IsGeodesicallyConvex D →
      (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
        (∀ t, η t ∈ D) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀) → D = C)
    {β : GeodesicRay o} (hβ : β ∈ B) {x₀ y₀ : Y} (hx₀ : x₀ ∈ C) (hy₀ : y₀ ∈ C) :
    busemann o β x₀ = busemann o β y₀ := by
  have hle : ∀ {u v : Y}, u ∈ C → v ∈ C → busemann o β v ≤ busemann o β u := by
    intro u v hu hv
    let D : Set Y := C ∩ {y : Y | busemann o β y ≤ busemann o β u}
    have hD_sub : D ⊆ C := Set.inter_subset_left
    have hD_ne : D.Nonempty := ⟨u, hu, le_refl (busemann o β u)⟩
    have hD_cl : IsClosed D :=
      hC_cl.inter (isClosed_le (continuous_busemann o β) continuous_const)
    have hD_conv : IsGeodesicallyConvex D := by
      intro x hx y hy γ hγ s hs
      refine ⟨hC_conv x hx.1 y hy.1 γ hγ s hs, ?_⟩
      have hx_le : busemann o β x ≤ busemann o β u := hx.2
      have hy_le : busemann o β y ≤ busemann o β u := hy.2
      change busemann o β (γ s) ≤ busemann o β u
      exact (busemann_convex hcat o β hγ hs).trans (by nlinarith [hs.1, hs.2, hx_le, hy_le])
    have hD_bdry : ∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
        (∀ t, η t ∈ D) ∧ ∃ C₀, ∀ t, dist (ξ t) (η t) ≤ C₀ := by
      intro ξ
      constructor
      · intro hξ
        rcases (hC_bdry ξ).mp hξ with ⟨q₁, η₁, hη₁C, C₀, hC₀⟩
        let η := asympRay hcat η₁ u
        have hηC : ∀ t : NNReal, η t ∈ C :=
          asympRay_mem_of_closed_convex hcat hC_cl hC_conv η₁ hη₁C hu
        have hη_dist : ∀ t : NNReal, dist (ξ t) (η t) ≤ C₀ + dist u q₁ := fun t => by
          calc dist (ξ t) (η t)
              ≤ dist (ξ t) (η₁ t) + dist (η₁ t) (η t) := dist_triangle _ _ _
            _ = dist (ξ t) (η₁ t) + dist (η t) (η₁ t) := by rw [dist_comm (η₁ t)]
            _ ≤ C₀ + dist u q₁ := add_le_add (hC₀ t) (dist_asympRay_le hcat η₁ u t)
        have hξ_bus : ∀ R : NNReal, busemann o β (ξ R) ≤ 0 :=
          (busemann_ray_le_iff hcat ξ β).mpr (join_angle_eq_pi_div_two hj hξ hβ).le
        let K := max (C₀ + dist u q₁) 0
        have hη_bus_bdd : ∀ R : NNReal, busemann o β (η R) ≤ K := fun R => by
          have h1 := busemann_sub_le o β (η R) (ξ R)
          have h2 : dist (η R) (ξ R) ≤ K := by
            rw [dist_comm]; exact (hη_dist R).trans (le_max_left _ _)
          linarith [hξ_bus R]
        refine ⟨u, η, fun t => ⟨hηC t, ?_⟩, C₀ + dist u q₁, hη_dist⟩
        change busemann o β (η t) ≤ busemann o β u
        refine le_of_forall_pos_le_add fun ε hε => ?_
        let K' := max (K - busemann o β u) 0
        obtain ⟨M, hM⟩ := exists_nat_gt (max ((t : ℝ) + 1) ((t : ℝ) * K' / ε))
        have htM : (t : ℝ) < (M : ℝ) :=
          lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hM.le)
        have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt t.coe_nonneg htM
        let R : NNReal := ⟨(M : ℝ), hMpos.le⟩
        have hRpos : (0 : ℝ) < (R : ℝ) := hMpos
        have hs01 : (t : ℝ) / (R : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg t.coe_nonneg hRpos.le, (div_le_one hRpos).mpr htM.le⟩
        have hconv := busemann_convex hcat o β (seg_of_ray η R) hs01
        have hsub : Real.toNNReal ((t : ℝ) / (R : ℝ) * (R : ℝ)) = t := by
          rw [div_mul_cancel₀ _ hRpos.ne', Real.toNNReal_coe]
        rw [hsub] at hconv
        have hstep1 : (1 - (t : ℝ) / (R : ℝ)) * busemann o β u +
            ((t : ℝ) / (R : ℝ)) * busemann o β (η R) ≤
            busemann o β u + ((t : ℝ) / (R : ℝ)) * K' := by
          have h1 : busemann o β (η R) - busemann o β u ≤ K' := by
            have := hη_bus_bdd R
            have : K - busemann o β u ≤ K' := le_max_left _ _
            linarith
          nlinarith [hs01.1]
        have hstep2 : ((t : ℝ) / (R : ℝ)) * K' ≤ ε := by
          have h1 : (t : ℝ) * K' / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
          have h2 : (t : ℝ) * K' < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
          change ((t : ℝ) / (M : ℝ)) * K' ≤ ε
          have h3 : ((t : ℝ) / (M : ℝ)) * K' = ((t : ℝ) * K') / (M : ℝ) := by ring
          rw [h3, div_le_iff₀ hMpos]
          linarith
        linarith
      · rintro ⟨q, η, hηD, C₀, hC₀⟩
        exact (hC_bdry ξ).mpr ⟨q, η, fun t => (hηD t).1, C₀, hC₀⟩
    have hDC : D = C := hC_min D hD_sub hD_ne hD_cl hD_conv hD_bdry
    have hvD : v ∈ D := hDC.symm ▸ hv
    exact hvD.2
  exact le_antisymm (hle hy₀ hx₀) (hle hx₀ hy₀)

lemma rayShift_lip [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (β : GeodesicRay o) (t : NNReal) (y₁ y₂ : Y) :
    dist (asympRay hcat β y₁ t) (asympRay hcat β y₂ t) ≤ dist y₁ y₂ := by
  let η₁ := asympRay hcat β y₁
  let η₂ := asympRay hcat β y₂
  let K := dist y₁ o + dist y₂ o
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (max ((t : ℝ) + 1) ((t : ℝ) * K / ε))
  have htM : (t : ℝ) < (M : ℝ) :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hM.le)
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt t.coe_nonneg htM
  let R : NNReal := ⟨(M : ℝ), hMpos.le⟩
  have hRpos : (0 : ℝ) < (R : ℝ) := hMpos
  have hu : (t : ℝ) / (R : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.coe_nonneg hRpos.le, (div_le_one hRpos).mpr htM.le⟩
  have hconv := cat0_dist_convex hcat (seg_of_ray η₁ R) (seg_of_ray η₂ R) hu
  have hsub : Real.toNNReal ((t : ℝ) / (R : ℝ) * (R : ℝ)) = t := by
    rw [div_mul_cancel₀ _ hRpos.ne', Real.toNNReal_coe]
  rw [hsub] at hconv
  have hR_dist : dist (η₁ R) (η₂ R) ≤ K := by
    calc dist (η₁ R) (η₂ R)
        ≤ dist (η₁ R) (β R) + dist (β R) (η₂ R) := dist_triangle _ _ _
      _ = dist (η₁ R) (β R) + dist (η₂ R) (β R) := by rw [dist_comm (β R)]
      _ ≤ dist y₁ o + dist y₂ o :=
          add_le_add (dist_asympRay_le hcat β y₁ R) (dist_asympRay_le hcat β y₂ R)
  have hle1 : (1 - (t : ℝ) / (R : ℝ)) * dist y₁ y₂ + ((t : ℝ) / (R : ℝ)) * dist (η₁ R) (η₂ R) ≤
      dist y₁ y₂ + ((t : ℝ) / (R : ℝ)) * K := by
    nlinarith [hu.1, dist_nonneg (x := y₁) (y := y₂), hR_dist]
  have hle2 : ((t : ℝ) / (R : ℝ)) * K ≤ ε := by
    have h1 : (t : ℝ) * K / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have h2 : (t : ℝ) * K < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    change ((t : ℝ) / (M : ℝ)) * K ≤ ε
    have h3 : ((t : ℝ) / (M : ℝ)) * K = ((t : ℝ) * K) / (M : ℝ) := by ring
    rw [h3, div_le_iff₀ hMpos]
    linarith
  exact hconv.trans (hle1.trans (by linarith))

lemma continuous_rayShift [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (β : GeodesicRay o) (t : NNReal) :
    Continuous (fun y : Y => asympRay hcat β y t) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ => by
    simpa using rayShift_lip hcat β t y₁ y₂).continuous

lemma rayShift_nearest_on_core [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (β : GeodesicRay o) {C : Set Y}
    (hconst : ∀ x ∈ C, ∀ y ∈ C, busemann o β x = busemann o β y)
    (t : NNReal) {y₁ y : Y} (hy₁ : y₁ ∈ C) (hy : y ∈ C) :
    (t : ℝ) ≤ dist (asympRay hcat β y₁ t) y := by
  have hsh := busemann_shift hcat β (asympRay hcat β y₁)
    ⟨dist y₁ o, dist_asympRay_le hcat β y₁⟩ t
  have hEq : busemann o β y = busemann o β y₁ := hconst y hy y₁ hy₁
  have hsub := busemann_sub_le o β y (asympRay hcat β y₁ t)
  rw [dist_comm] at hsub
  linarith

lemma rayShift_dist_eq_on_core [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    (β : GeodesicRay o) {C : Set Y} (hC_conv : IsGeodesicallyConvex C)
    (hconst : ∀ x ∈ C, ∀ y ∈ C, busemann o β x = busemann o β y)
    (t : NNReal) {y₁ y₂ : Y} (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C) :
    dist (asympRay hcat β y₁ t) (asympRay hcat β y₂ t) = dist y₁ y₂ := by
  apply le_antisymm (rayShift_lip hcat β t y₁ y₂)
  refine cat0_nearest_point_lip hcat hC_conv hy₁ hy₂ (fun c hc => ?_) (fun c hc => ?_)
  · rw [ray_dist_zero_comm (asympRay hcat β y₁) t]
    exact rayShift_nearest_on_core hcat β hconst t hy₁ hc
  · rw [ray_dist_zero_comm (asympRay hcat β y₂) t]
    exact rayShift_nearest_on_core hcat β hconst t hy₂ hc

lemma rayShift_image_subset_U [ProperSpace Y] (hcat : IsCAT0 Y) {o : Y}
    {A B : Set (GeodesicRay o)} (hj : IsSphericalJoinOf titsAngle A B)
    {C U : Set Y} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : IsGeodesicallyConvex C)
    (hC_bdry : ∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
      (∀ s, η s ∈ C) ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀)
    (hC_min : ∀ D : Set Y, D ⊆ C → D.Nonempty → IsClosed D → IsGeodesicallyConvex D →
      (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
        (∀ s, η s ∈ D) ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀) → D = C)
    (hU_max : ∀ D : Set Y, D.Nonempty → IsClosed D → IsGeodesicallyConvex D →
      (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
        (∀ s, η s ∈ D) ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀) →
      (∀ D' : Set Y, D' ⊆ D → D'.Nonempty → IsClosed D' → IsGeodesicallyConvex D' →
        (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
          (∀ s, η s ∈ D') ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀) → D' = D) →
      D ⊆ U)
    {β : GeodesicRay o} (hβ : β ∈ B) (t : NNReal) :
    (fun y => asympRay hcat β y t) '' C ⊆ U := by
  let φ : Y → Y := fun y => asympRay hcat β y t
  let C_t : Set Y := φ '' C
  have hconst : ∀ x ∈ C, ∀ y ∈ C, busemann o β x = busemann o β y :=
    fun x hx y hy => busemann_const_on_minimal_core hcat hj hC_cl hC_conv hC_bdry hC_min hβ hx hy
  have hiso_C : ∀ y₁ ∈ C, ∀ y₂ ∈ C, dist (φ y₁) (φ y₂) = dist y₁ y₂ :=
    fun y₁ hy₁ y₂ hy₂ => rayShift_dist_eq_on_core hcat β hC_conv hconst t hy₁ hy₂
  have hdist_self : ∀ y ∈ C, dist y (φ y) = (t : ℝ) :=
    fun y _ => ray_dist_zero (asympRay hcat β y) t
  have hseg_map : ∀ {y₁ y₂ : Y}, y₁ ∈ C → y₂ ∈ C →
      IsGeodesicSegment (φ y₁) (φ y₂) (fun u => φ (geoSeg hcat y₁ y₂ u)) := by
    intro y₁ y₂ hy₁ hy₂
    have hγ := geoSeg_spec hcat y₁ y₂
    refine ⟨by dsimp; rw [hγ.1], by dsimp; rw [hγ.2.1], fun u hu v hv => ?_⟩
    dsimp
    have huC : geoSeg hcat y₁ y₂ u ∈ C := hC_conv y₁ hy₁ y₂ hy₂ _ hγ u hu
    have hvC : geoSeg hcat y₁ y₂ v ∈ C := hC_conv y₁ hy₁ y₂ hy₂ _ hγ v hv
    rw [hiso_C _ huC _ hvC, hγ.2.2 u hu v hv, hiso_C y₁ hy₁ y₂ hy₂]
  have hCt_ne : C_t.Nonempty := hC_ne.image φ
  have hCt_cl : IsClosed C_t := by
    refine IsSeqClosed.isClosed fun x_seq z hx_mem hx_lim => ?_
    choose y_seq hy_mem hy_eq using hx_mem
    have hcauchy_y : CauchySeq y_seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_lim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [← hiso_C _ (hy_mem m) _ (hy_mem n), hy_eq m, hy_eq n]
      exact hN m hm n hn
    obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_y
    have hyC : y ∈ C := hC_cl.mem_of_tendsto hy_lim (Eventually.of_forall hy_mem)
    have hφ_lim : Tendsto x_seq atTop (nhds (φ y)) := by
      have h1 : Tendsto (fun n => φ (y_seq n)) atTop (nhds (φ y)) :=
        ((continuous_rayShift hcat β t).continuousAt.tendsto).comp hy_lim
      exact h1.congr hy_eq
    rw [tendsto_nhds_unique hx_lim hφ_lim]
    exact ⟨y, hyC, rfl⟩
  have hCt_conv : IsGeodesicallyConvex C_t := by
    rintro z₁ ⟨y₁, hy₁, rfl⟩ z₂ ⟨y₂, hy₂, rfl⟩ γ hγ u hu
    have hEq := seg_unique hcat hγ (hseg_map hy₁ hy₂) hu
    rw [hEq]
    exact ⟨geoSeg hcat y₁ y₂ u, hC_conv y₁ hy₁ y₂ hy₂ _ (geoSeg_spec hcat y₁ y₂) u hu, rfl⟩
  have hCt_bdry : ∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
      (∀ s, η s ∈ C_t) ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀ := by
    intro ξ
    constructor
    · intro hξ
      rcases (hC_bdry ξ).mp hξ with ⟨q, η, hηC, C₀, hC₀⟩
      let η' : GeodesicRay (φ q) :=
        { toFun := fun s => φ (η s)
          map_zero' := by rw [η.map_zero']
          dist_eq := fun s₁ s₂ => by
            rw [hiso_C _ (hηC s₁) _ (hηC s₂), η.dist_eq] }
      refine ⟨φ q, η', fun s => ⟨η s, hηC s, rfl⟩, C₀ + (t : ℝ), fun s => ?_⟩
      calc dist (ξ s) (η' s)
          ≤ dist (ξ s) (η s) + dist (η s) (φ (η s)) := dist_triangle _ _ _
        _ ≤ C₀ + (t : ℝ) := add_le_add (hC₀ s) (hdist_self (η s) (hηC s)).le
    · rintro ⟨q', η', hη'Ct, C₀, hC₀⟩
      choose g hgC hg_eq using hη'Ct
      let η : GeodesicRay (g 0) :=
        { toFun := g
          map_zero' := rfl
          dist_eq := fun s₁ s₂ => by
            rw [← hiso_C _ (hgC s₁) _ (hgC s₂), hg_eq s₁, hg_eq s₂, η'.dist_eq] }
      refine (hC_bdry ξ).mpr ⟨g 0, η, hgC, C₀ + (t : ℝ), fun s => ?_⟩
      calc dist (ξ s) (g s)
          ≤ dist (ξ s) (η' s) + dist (η' s) (g s) := dist_triangle _ _ _
        _ = dist (ξ s) (η' s) + dist (g s) (φ (g s)) := by rw [← hg_eq s, dist_comm (φ (g s))]
        _ ≤ C₀ + (t : ℝ) := add_le_add (hC₀ s) (hdist_self (g s) (hgC s)).le
  have hCt_min : ∀ D' : Set Y, D' ⊆ C_t → D'.Nonempty → IsClosed D' → IsGeodesicallyConvex D' →
      (∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
        (∀ s, η s ∈ D') ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀) → D' = C_t := by
    intro D' hD'sub hD'ne hD'cl hD'conv hD'bdry
    let D : Set Y := C ∩ φ ⁻¹' D'
    have hD_sub : D ⊆ C := Set.inter_subset_left
    have hD_ne : D.Nonempty := by
      rcases hD'ne with ⟨z, hz⟩
      rcases hD'sub hz with ⟨y, hyC, rfl⟩
      exact ⟨y, hyC, hz⟩
    have hD_cl : IsClosed D :=
      hC_cl.inter (hD'cl.preimage (continuous_rayShift hcat β t))
    have hD_conv : IsGeodesicallyConvex D := by
      intro y₁ hy₁ y₂ hy₂ γ hγ u hu
      have hEq := seg_unique hcat hγ (geoSeg_spec hcat y₁ y₂) hu
      rw [hEq]
      refine ⟨hC_conv y₁ hy₁.1 y₂ hy₂.1 _ (geoSeg_spec hcat y₁ y₂) u hu, ?_⟩
      exact hD'conv (φ y₁) hy₁.2 (φ y₂) hy₂.2 _ (hseg_map hy₁.1 hy₂.1) u hu
    have hD_bdry : ∀ ξ : GeodesicRay o, ξ ∈ A ↔ ∃ (q : Y) (η : GeodesicRay q),
        (∀ s, η s ∈ D) ∧ ∃ C₀, ∀ s, dist (ξ s) (η s) ≤ C₀ := by
      intro ξ
      constructor
      · intro hξ
        rcases (hD'bdry ξ).mp hξ with ⟨q', η', hη'D', C₀, hC₀⟩
        choose g hgC hg_eq using fun s => hD'sub (hη'D' s)
        let η : GeodesicRay (g 0) :=
          { toFun := g
            map_zero' := rfl
            dist_eq := fun s₁ s₂ => by
              rw [← hiso_C _ (hgC s₁) _ (hgC s₂), hg_eq s₁, hg_eq s₂, η'.dist_eq] }
        refine ⟨g 0, η, fun s => ⟨hgC s, by change φ (g s) ∈ D'; rw [hg_eq s]; exact hη'D' s⟩,
          C₀ + (t : ℝ), fun s => ?_⟩
        calc dist (ξ s) (g s)
            ≤ dist (ξ s) (η' s) + dist (η' s) (g s) := dist_triangle _ _ _
          _ = dist (ξ s) (η' s) + dist (g s) (φ (g s)) := by rw [← hg_eq s, dist_comm (φ (g s))]
          _ ≤ C₀ + (t : ℝ) := add_le_add (hC₀ s) (hdist_self (g s) (hgC s)).le
      · rintro ⟨q, η, hηD, C₀, hC₀⟩
        exact (hC_bdry ξ).mpr ⟨q, η, fun s => (hηD s).1, C₀, hC₀⟩
    have hDC : D = C := hC_min D hD_sub hD_ne hD_cl hD_conv hD_bdry
    refine Set.Subset.antisymm hD'sub ?_
    rintro _ ⟨y, hyC, rfl⟩
    have hyD : y ∈ D := hDC.symm ▸ hyC
    exact hyD.2
  exact hU_max C_t hCt_ne hCt_cl hCt_conv hCt_bdry hCt_min

end CoreShifting

/-! ### 5. Full Boundary of `U` and Product Splitting Contradiction -/

section FullBoundaryAndSplitting

lemma fullBoundary_of_contains_join_factors {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {o : Y} (hcat : IsCAT0 Y) {A B : Set (GeodesicRay o)}
    (hj : IsSphericalJoinOf titsAngle A B)
    {U : Set Y} (hU_ne : U.Nonempty) (hU_cl : IsClosed U) (hU_conv : IsGeodesicallyConvex U)
    (hAU : ∀ a ∈ A, ∃ (q : Y) (η : GeodesicRay q),
      (∀ t : NNReal, η t ∈ U) ∧ ∃ C₀ : ℝ, ∀ t : NNReal, dist (a t) (η t) ≤ C₀)
    (hBU : ∀ b ∈ B, ∃ (q : Y) (η : GeodesicRay q),
      (∀ t : NNReal, η t ∈ U) ∧ ∃ C₀ : ℝ, ∀ t : NNReal, dist (b t) (η t) ≤ C₀) :
    HasFullBoundarySubset o U := by
  rcases hU_ne with ⟨u₀, hu₀⟩
  have hray_in_U : ∀ ξ : GeodesicRay o,
      (∃ (q : Y) (η : GeodesicRay q),
        (∀ t : NNReal, η t ∈ U) ∧ ∃ C₀ : ℝ, ∀ t : NNReal, dist (ξ t) (η t) ≤ C₀) →
      ∀ t : NNReal, asympRay hcat ξ u₀ t ∈ U := by
    rintro ξ ⟨q, η, hηU, C₀, hC₀⟩ t
    have hEq : asympRay hcat η u₀ = asympRay hcat ξ u₀ := by
      refine asympRay_unique hcat ξ u₀ (asympRay hcat η u₀) ⟨C₀ + dist u₀ q, fun s => ?_⟩
      calc dist (asympRay hcat η u₀ s) (ξ s)
          ≤ dist (asympRay hcat η u₀ s) (η s) + dist (η s) (ξ s) := dist_triangle _ _ _
        _ = dist (asympRay hcat η u₀ s) (η s) + dist (ξ s) (η s) := by rw [dist_comm (η s)]
        _ ≤ dist u₀ q + C₀ := add_le_add (dist_asympRay_le hcat η u₀ s) (hC₀ s)
        _ = C₀ + dist u₀ q := add_comm _ _
    rw [← hEq]
    exact asympRay_mem_of_closed_convex hcat hU_cl hU_conv η hηU hu₀ t
  have hj' := hj
  rcases hj with ⟨_, _, hbounds, joinPt, h0, hpi2, hsurj, hcos⟩
  intro z
  obtain ⟨a, b, t, rfl⟩ := hsurj z
  let t₀ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
  let t₁ : Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl⟩
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have ht_eq : t = t₀ := Subtype.ext ht0.symm
    rw [ht_eq, h0 a b]
    exact hAU a.1 a.2
  rcases eq_or_lt_of_le t.2.2 with ht_pi2 | ht_lt
  · have ht_eq : t = t₁ := Subtype.ext ht_pi2
    rw [ht_eq, hpi2 a b]
    exact hBU b.1 b.2
  let ξ_a : GeodesicRay u₀ := asympRay hcat a.1 u₀
  let ξ_b : GeodesicRay u₀ := asympRay hcat b.1 u₀
  have hξa_U : ∀ r : NNReal, ξ_a r ∈ U := hray_in_U a.1 (hAU a.1 a.2)
  have hξb_U : ∀ r : NNReal, ξ_b r ∈ U := hray_in_U b.1 (hBU b.1 b.2)
  have hang_ab : titsAngle ξ_a ξ_b = Real.pi / 2 := by
    have h1 : titsAngle ξ_a ξ_b = titsAngle a.1 b.1 :=
      titsAngle_eq_of_bdd_dist hcat
        ⟨dist u₀ o, fun r => by rw [dist_comm]; exact dist_asympRay_le hcat a.1 u₀ r⟩
        ⟨dist u₀ o, fun r => by rw [dist_comm]; exact dist_asympRay_le hcat b.1 u₀ r⟩
    rw [h1, join_angle_eq_pi_div_two hj' a.2 b.2]
  let c : ℝ := Real.cos t.1
  let s : ℝ := Real.sin t.1
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq t.1
  let m : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hm_pos : ∀ n : ℕ, 0 < m n := fun n => by dsimp [m]; positivity
  let a_len : ℕ → NNReal := fun n => ⟨2 * m n * c, by positivity⟩
  let b_len : ℕ → NNReal := fun n => ⟨2 * m n * s, by positivity⟩
  let P : ℕ → Y := fun n => ξ_a (a_len n)
  let Q_pt : ℕ → Y := fun n => ξ_b (b_len n)
  let w : ℕ → Y := fun n => geoSeg hcat (P n) (Q_pt n) (1 / 2)
  have hw_U : ∀ n : ℕ, w n ∈ U := fun n =>
    hU_conv (P n) (hξa_U _) (Q_pt n) (hξb_U _) _ (geoSeg_spec hcat (P n) (Q_pt n))
      (1 / 2) ⟨by norm_num, by norm_num⟩
  have hba_w : ∀ n : ℕ, busemann u₀ ξ_a (w n) ≤ -m n * c := fun n => by
    have hP : busemann u₀ ξ_a (P n) = -(2 * m n * c) := by
      have hsh := busemann_shift hcat ξ_a ξ_a ⟨0, fun _ => by simp [dist_self]⟩ (a_len n)
      rw [busemann_self, zero_sub] at hsh
      exact hsh
    have hQ : busemann u₀ ξ_a (Q_pt n) ≤ 0 :=
      (busemann_ray_le_iff hcat ξ_b ξ_a).mpr (by rw [titsAngle_symm, hang_ab]) (b_len n)
    have hconv := busemann_convex hcat u₀ ξ_a (geoSeg_spec hcat (P n) (Q_pt n))
      (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    change busemann u₀ ξ_a (w n) ≤ _ at hconv
    linarith
  have hbb_w : ∀ n : ℕ, busemann u₀ ξ_b (w n) ≤ -m n * s := fun n => by
    have hP : busemann u₀ ξ_b (P n) ≤ 0 :=
      (busemann_ray_le_iff hcat ξ_a ξ_b).mpr hang_ab.le (a_len n)
    have hQ : busemann u₀ ξ_b (Q_pt n) = -(2 * m n * s) := by
      have hsh := busemann_shift hcat ξ_b ξ_b ⟨0, fun _ => by simp [dist_self]⟩ (b_len n)
      rw [busemann_self, zero_sub] at hsh
      exact hsh
    have hconv := busemann_convex hcat u₀ ξ_b (geoSeg_spec hcat (P n) (Q_pt n))
      (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    change busemann u₀ ξ_b (w n) ≤ _ at hconv
    linarith
  have hw_inf : Tendsto (fun n => dist u₀ (w n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (B / c)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := busemann_sub_le u₀ ξ_a u₀ (w n)
    rw [busemann_self] at h1
    have h2 := hba_w n
    have hmn : (N : ℝ) ≤ m n := by
      dsimp [m]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hBc : B < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
    nlinarith
  have hw_upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, dist u₀ (w n) ≤ (1 + ε) * m n := by
    intro ε hε
    let c₀ : ℝ := min c s
    have hc₀_pos : 0 < c₀ := lt_min hc_pos hs_pos
    let r_len : ℕ → NNReal := fun n => ⟨2 * m n * c₀, by positivity⟩
    have hr_pos_all : ∀ n : ℕ, 0 < (r_len n : ℝ) := fun n =>
      mul_pos (mul_pos zero_lt_two (hm_pos n)) hc₀_pos
    have hrat_lim : Tendsto (fun n : ℕ =>
        dist (ξ_a (r_len n)) (ξ_b (r_len n)) / (2 * (r_len n : ℝ)))
        atTop (nhds (Real.sqrt 2 / 2)) := by
      have hsup_eq : (⨆ r : Set.Ioi (0 : ℝ),
          dist (ξ_a ⟨r.1, r.2.le⟩) (ξ_b ⟨r.1, r.2.le⟩) / (2 * r.1)) = Real.sqrt 2 / 2 := by
        rw [← sin_half_titsAngle, hang_ab, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
          Real.sin_pi_div_four]
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hex : ∃ r : Set.Ioi (0 : ℝ),
          Real.sqrt 2 / 2 - δ < dist (ξ_a ⟨r.1, r.2.le⟩) (ξ_b ⟨r.1, r.2.le⟩) / (2 * r.1) := by
        by_contra hall
        push Not at hall
        have hle := ciSup_le hall
        linarith
      rcases hex with ⟨r, hr⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (r.1 / (2 * c₀))
      refine ⟨N, fun n hn => ?_⟩
      have hr_pos : 0 < (r_len n : ℝ) := hr_pos_all n
      have hr_le : r.1 ≤ (r_len n : ℝ) := by
        have h1 : r.1 < (N : ℝ) * (2 * c₀) :=
          (div_lt_iff₀ (mul_pos zero_lt_two hc₀_pos)).mp hN
        have h2 : (N : ℝ) ≤ m n := by
          dsimp [m]
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        change r.1 ≤ 2 * m n * c₀
        nlinarith
      have hmono := titsAngle_ratio_mono hcat ξ_a ξ_b (s := r) (t := ⟨(r_len n : ℝ), hr_pos⟩) hr_le
      change dist (ξ_a ⟨r.1, r.2.le⟩) (ξ_b ⟨r.1, r.2.le⟩) / (2 * r.1) ≤
        dist (ξ_a (r_len n)) (ξ_b (r_len n)) / (2 * (r_len n : ℝ)) at hmono
      have hhi : dist (ξ_a (r_len n)) (ξ_b (r_len n)) / (2 * (r_len n : ℝ)) ≤ Real.sqrt 2 / 2 := by
        rw [← hsup_eq]
        exact le_ciSup (titsAngle_ratio_bddAbove ξ_a ξ_b) ⟨(r_len n : ℝ), hr_pos⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsq_lim : Tendsto (fun n : ℕ =>
        dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2)
        atTop (nhds 2) := by
      have h2 := (hrat_lim.const_mul 2).pow 2
      have hval : (2 * (Real.sqrt 2 / 2)) ^ 2 = (2 : ℝ) := by
        have : 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
        rw [this, Real.sq_sqrt (by norm_num)]
      rw [hval] at h2
      refine h2.congr' (Eventually.of_forall fun n => ?_)
      have hr_pos : (0 : ℝ) < (r_len n : ℝ) := hr_pos_all n
      dsimp
      field_simp [hr_pos.ne']
    have hfac_lim : Tendsto (fun n : ℕ =>
        1 + c * s * (2 - dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2))
        atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ =>
          2 - dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2)
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hsq_lim
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.mul h0)
    have hlt_eps : (1 : ℝ) < (1 + ε) ^ 2 := by nlinarith
    filter_upwards [hfac_lim.eventually (gt_mem_nhds hlt_eps)] with n hn
    have hmn_pos : 0 < m n := hm_pos n
    have hr_pos : 0 < (r_len n : ℝ) := hr_pos_all n
    have hu : c₀ / c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hc₀_pos.le hc_pos.le, (div_le_one hc_pos).mpr (min_le_left _ _)⟩
    have hv : c₀ / s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hc₀_pos.le hs_pos.le, (div_le_one hs_pos).mpr (min_le_right _ _)⟩
    have hcat_uv := hcat.2 u₀ (P n) (Q_pt n)
      (fun τ => ξ_a (Real.toNNReal (τ * (a_len n : ℝ))))
      (fun τ => ξ_b (Real.toNNReal (τ * (b_len n : ℝ))))
      (seg_of_ray ξ_a (a_len n)) (seg_of_ray ξ_b (b_len n))
      (c₀ / c) hu (c₀ / s) hv
    have hsuba : Real.toNNReal ((c₀ / c) * (a_len n : ℝ)) = r_len n := by
      ext
      change max ((c₀ / c) * (2 * m n * c)) 0 = 2 * m n * c₀
      have heq : (c₀ / c) * (2 * m n * c) = 2 * m n * c₀ := by field_simp [hc_pos.ne']
      rw [heq, max_eq_left (by positivity)]
    have hsubb : Real.toNNReal ((c₀ / s) * (b_len n : ℝ)) = r_len n := by
      ext
      change max ((c₀ / s) * (2 * m n * s)) 0 = 2 * m n * c₀
      have heq : (c₀ / s) * (2 * m n * s) = 2 * m n * c₀ := by field_simp [hs_pos.ne']
      rw [heq, max_eq_left (by positivity)]
    rw [hsuba, hsubb, ray_dist_zero ξ_a (a_len n), ray_dist_zero ξ_b (b_len n)] at hcat_uv
    have huv_alg : ((c₀ / c) ^ 2 - (c₀ / c) * (c₀ / s)) * (a_len n : ℝ) ^ 2 +
        ((c₀ / s) ^ 2 - (c₀ / c) * (c₀ / s)) * (b_len n : ℝ) ^ 2 +
        (c₀ / c) * (c₀ / s) * dist (P n) (Q_pt n) ^ 2 =
        (r_len n : ℝ) ^ 2 * (2 + (dist (P n) (Q_pt n) ^ 2 - 4 * m n ^ 2 * (c ^ 2 + s ^ 2)) /
          (4 * m n ^ 2 * c * s)) := by
      change ((c₀ / c) ^ 2 - (c₀ / c) * (c₀ / s)) * (2 * m n * c) ^ 2 +
        ((c₀ / s) ^ 2 - (c₀ / c) * (c₀ / s)) * (2 * m n * s) ^ 2 +
        (c₀ / c) * (c₀ / s) * dist (P n) (Q_pt n) ^ 2 =
        (2 * m n * c₀) ^ 2 * (2 + (dist (P n) (Q_pt n) ^ 2 - 4 * m n ^ 2 * (c ^ 2 + s ^ 2)) /
          (4 * m n ^ 2 * c * s))
      field_simp [hc_pos.ne', hs_pos.ne', hmn_pos.ne']
      ring
    rw [hcs_sq, mul_one] at huv_alg
    have hdiv_r : dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2 ≤
        2 + (dist (P n) (Q_pt n) ^ 2 - 4 * m n ^ 2) / (4 * m n ^ 2 * c * s) := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos), mul_comm]
      exact hcat_uv.trans_eq huv_alg
    have hgap_PQ : 4 * m n ^ 2 - dist (P n) (Q_pt n) ^ 2 ≤
        4 * m n ^ 2 * c * s *
          (2 - dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2) := by
      have hden_pos : 0 < 4 * m n ^ 2 * c * s := by positivity
      have h1 : -(dist (P n) (Q_pt n) ^ 2 - 4 * m n ^ 2) / (4 * m n ^ 2 * c * s) ≤
          2 - dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2 := by
        have : -(dist (P n) (Q_pt n) ^ 2 - 4 * m n ^ 2) / (4 * m n ^ 2 * c * s) =
            -((dist (P n) (Q_pt n) ^ 2 - 4 * m n ^ 2) / (4 * m n ^ 2 * c * s)) := neg_div _ _
        rw [this]
        linarith
      have h2 := (div_le_iff₀ hden_pos).mp h1
      linarith
    have hcat_mid := hcat.2 (P n) u₀ (Q_pt n)
      (geoSeg hcat (P n) u₀) (geoSeg hcat (P n) (Q_pt n))
      (geoSeg_spec hcat (P n) u₀) (geoSeg_spec hcat (P n) (Q_pt n))
      1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [(geoSeg_spec hcat (P n) u₀).2.1, dist_comm (P n) u₀] at hcat_mid
    have hdP : dist u₀ (P n) = 2 * m n * c := ray_dist_zero ξ_a (a_len n)
    have hdQ : dist u₀ (Q_pt n) = 2 * m n * s := ray_dist_zero ξ_b (b_len n)
    rw [hdP, hdQ] at hcat_mid
    change dist u₀ (w n) ^ 2 ≤ _ at hcat_mid
    have hmid_alg : (1 ^ 2 - 1 * (1 / 2 : ℝ)) * (2 * m n * c) ^ 2 +
        ((1 / 2 : ℝ) ^ 2 - 1 * (1 / 2 : ℝ)) * dist (P n) (Q_pt n) ^ 2 +
        1 * (1 / 2 : ℝ) * (2 * m n * s) ^ 2 =
        2 * m n ^ 2 * (c ^ 2 + s ^ 2) - (1 / 4 : ℝ) * dist (P n) (Q_pt n) ^ 2 := by ring
    rw [hmid_alg, hcs_sq, mul_one] at hcat_mid
    have hw_sq : dist u₀ (w n) ^ 2 ≤ ((1 + ε) * m n) ^ 2 := by
      have h1 : dist u₀ (w n) ^ 2 ≤ m n ^ 2 *
          (1 + c * s * (2 - dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2)) := by
        linarith
      have h2 : m n ^ 2 *
          (1 + c * s * (2 - dist (ξ_a (r_len n)) (ξ_b (r_len n)) ^ 2 / (r_len n : ℝ) ^ 2)) ≤
          m n ^ 2 * (1 + ε) ^ 2 :=
        mul_le_mul_of_nonneg_left hn.le (sq_nonneg _)
      calc dist u₀ (w n) ^ 2 ≤ m n ^ 2 * (1 + ε) ^ 2 := h1.trans h2
        _ = ((1 + ε) * m n) ^ 2 := by ring
    have hnn : 0 ≤ (1 + ε) * m n := by positivity
    nlinarith [dist_nonneg (x := u₀) (y := w n)]
  obtain ⟨φ, ζ, hφ, hlim⟩ := exists_tendstoRay_subseq hcat hw_inf
  have hζU : ∀ r : NNReal, ζ r ∈ U := by
    intro r
    have hlim_r := ((tendstoRay_iff_rayProj hcat).mp hlim).2 r
    refine hU_cl.mem_of_tendsto hlim_r (Eventually.of_forall fun k => ?_)
    have h01 : min 1 ((r : ℝ) / dist u₀ (w (φ k))) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (div_nonneg r.coe_nonneg dist_nonneg), min_le_left _ _⟩
    exact hU_conv u₀ hu₀ (w (φ k)) (hw_U (φ k)) _ (geoSeg_spec hcat u₀ (w (φ k))) _ h01
  have hbus_ζ : ∀ (ξ₀ : GeodesicRay u₀) (α : ℝ), 0 < α →
      (∀ n : ℕ, busemann u₀ ξ₀ (w n) ≤ -m n * α) →
      ∀ r : NNReal, busemann u₀ ξ₀ (ζ r) ≤ -(r : ℝ) * α := by
    intro ξ₀ α hα hbw r
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let ε : ℝ := δ / ((r : ℝ) * α + 1)
    have hε_pos : 0 < ε := by positivity
    have hlim_r := ((continuous_busemann u₀ ξ₀).continuousAt.tendsto).comp
      (((tendstoRay_iff_rayProj hcat).mp hlim).2 r)
    refine le_of_tendsto hlim_r ?_
    have hev1 := ((tendstoRay_iff_rayProj hcat).mp hlim).1.eventually
      (eventually_ge_atTop ((r : ℝ) + 1))
    have hev2 := hφ.tendsto_atTop.eventually (hw_upper ε hε_pos)
    filter_upwards [hev1, hev2] with k hk_lo hk_hi
    let d_k := dist u₀ (w (φ k))
    have hk_lo' : (r : ℝ) + 1 ≤ d_k := hk_lo
    have hk_hi' : d_k ≤ (1 + ε) * m (φ k) := hk_hi
    have hdk_pos : 0 < d_k := lt_of_lt_of_le (by linarith [r.coe_nonneg]) hk_lo'
    have hr_dk : (r : ℝ) ≤ d_k := by linarith
    have hmin : min 1 ((r : ℝ) / d_k) = (r : ℝ) / d_k :=
      min_eq_right ((div_le_one hdk_pos).mpr hr_dk)
    have hconv := busemann_convex hcat u₀ ξ₀ (geoSeg_spec hcat u₀ (w (φ k)))
      ⟨div_nonneg r.coe_nonneg hdk_pos.le, (div_le_one hdk_pos).mpr hr_dk⟩
    rw [busemann_self, mul_zero, zero_add] at hconv
    change busemann u₀ ξ₀ (rayProj hcat u₀ (w (φ k)) r) ≤ -(r : ℝ) * α + δ
    rw [rayProj, hmin]
    have h1 : ((r : ℝ) / d_k) * busemann u₀ ξ₀ (w (φ k)) ≤
        ((r : ℝ) / d_k) * (-m (φ k) * α) :=
      mul_le_mul_of_nonneg_left (hbw (φ k)) (div_nonneg r.coe_nonneg hdk_pos.le)
    have h2 : ((r : ℝ) * α) / (1 + ε) ≤ ((r : ℝ) * m (φ k) * α) / d_k := by
      have hm_fk_pos : 0 < m (φ k) := hm_pos (φ k)
      have heq : ((r : ℝ) * α) / (1 + ε) = ((r : ℝ) * m (φ k) * α) / ((1 + ε) * m (φ k)) := by
        field_simp [hm_fk_pos.ne', (show (0 : ℝ) < 1 + ε by linarith).ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) hdk_pos hk_hi'
    have h3 : -(((r : ℝ) * α) / (1 + ε)) ≤ -(r : ℝ) * α + δ := by
      have hpos1 : 0 < 1 + ε := by linarith
      have hgap : (r : ℝ) * α - ((r : ℝ) * α) / (1 + ε) = ((r : ℝ) * α * ε) / (1 + ε) := by
        field_simp [hpos1.ne']; ring
      have hle_num : ((r : ℝ) * α * ε) / (1 + ε) ≤ (r : ℝ) * α * ε :=
        div_le_self (by positivity) (by linarith)
      have hlt_δ : (r : ℝ) * α * ε < δ := by
        dsimp [ε]
        have hden : 0 < (r : ℝ) * α + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [hδ]
      linarith
    have h4 : ((r : ℝ) / d_k) * (-m (φ k) * α) = -(((r : ℝ) * m (φ k) * α) / d_k) := by ring
    linarith
  have hang_ζa : titsAngle ζ ξ_a ≤ t.1 :=
    titsAngle_le_of_busemann_le hcat ζ ξ_a ⟨t.2.1, by linarith [t.2.2, Real.pi_pos]⟩
      (hbus_ζ ξ_a c hc_pos hba_w)
  have hang_ζb : titsAngle ζ ξ_b ≤ Real.pi / 2 - t.1 := by
    refine titsAngle_le_of_busemann_le hcat ζ ξ_b
      ⟨by linarith [t.2.2], by linarith [t.2.1, Real.pi_pos]⟩ fun r => ?_
    rw [Real.cos_pi_div_two_sub]
    exact hbus_ζ ξ_b s hs_pos hbb_w r
  let ζ₀ : GeodesicRay o := asympRay hcat ζ o
  have hang_ζ₀a : titsAngle ζ₀ a.1 ≤ t.1 := by
    have hEq : titsAngle ζ₀ a.1 = titsAngle ζ ξ_a :=
      titsAngle_eq_of_bdd_dist hcat
        ⟨dist o u₀, fun r => by rw [dist_comm]; exact dist_asympRay_le hcat ζ o r⟩
        ⟨dist u₀ o, dist_asympRay_le hcat a.1 u₀⟩
    linarith
  have hang_ζ₀b : titsAngle ζ₀ b.1 ≤ Real.pi / 2 - t.1 := by
    have hEq : titsAngle ζ₀ b.1 = titsAngle ζ ξ_b :=
      titsAngle_eq_of_bdd_dist hcat
        ⟨dist o u₀, fun r => by rw [dist_comm]; exact dist_asympRay_le hcat ζ o r⟩
        ⟨dist u₀ o, dist_asympRay_le hcat b.1 u₀⟩
    linarith
  obtain ⟨a', b', τ, hζ₀_eq⟩ := hsurj ζ₀
  have hcos_a : Real.cos (titsAngle ζ₀ a.1) = Real.cos τ.1 * Real.cos (titsAngle a'.1 a.1) := by
    have hc := hcos a' a b' b τ t₀
    rw [hζ₀_eq, h0 a b] at hc
    simp only [t₀, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_mul, add_zero] at hc
    exact hc
  have hcos_b : Real.cos (titsAngle ζ₀ b.1) = Real.sin τ.1 * Real.cos (titsAngle b'.1 b.1) := by
    have hc := hcos a' a b' b τ t₁
    rw [hζ₀_eq, hpi2 a b] at hc
    simp only [t₁, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_mul, zero_add, mul_one] at hc
    exact hc
  have hcos_z : Real.cos (titsAngle ζ₀ (joinPt a b t)) =
      c * Real.cos (titsAngle ζ₀ a.1) + s * Real.cos (titsAngle ζ₀ b.1) := by
    have hc := hcos a' a b' b τ t
    rw [hζ₀_eq] at hc
    dsimp [c, s]
    rw [hc, hcos_a, hcos_b]
    ring
  have hca_ge : c ≤ Real.cos (titsAngle ζ₀ a.1) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (titsAngle_nonneg ζ₀ a.1)
      (by linarith [t.2.2, Real.pi_pos]) hang_ζ₀a
  have hcb_ge : s ≤ Real.cos (titsAngle ζ₀ b.1) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (titsAngle_nonneg ζ₀ b.1)
      (by linarith [t.2.1, Real.pi_pos]) hang_ζ₀b
    rwa [Real.cos_pi_div_two_sub] at h1
  have hcos_one : Real.cos (titsAngle ζ₀ (joinPt a b t)) = Real.cos 0 := by
    rw [Real.cos_zero]
    have hlo : 1 ≤ Real.cos (titsAngle ζ₀ (joinPt a b t)) := by
      nlinarith [hc_pos, hs_pos, hcs_sq, hcos_z, hca_ge, hcb_ge]
    linarith [Real.cos_le_one (titsAngle ζ₀ (joinPt a b t))]
  have hang_zero : titsAngle ζ₀ (joinPt a b t) = 0 :=
    Real.injOn_cos (hbounds ζ₀ (joinPt a b t)) ⟨le_rfl, Real.pi_pos.le⟩ hcos_one
  have hζ₀_z : ζ₀ = joinPt a b t := ray_eq_of_titsAngle_eq_zero hang_zero
  refine ⟨u₀, ζ, hζU, dist o u₀, fun r => ?_⟩
  rw [← hζ₀_z]
  exact dist_asympRay_le hcat ζ o r

end FullBoundaryAndSplitting

/-- Lemma 4.3 (Nontrivial product-splitting consequence): An unbounded proper CAT(0) space with a
cocompact minimal isometric action whose Tits boundary is a nontrivial spherical join splits as a
nontrivial `ℓ²` metric product (contradicting `IsIrreducibleMetric Y`). (`hunb` and `hmin` are
carried for interface alignment with Lemma 4.3 alongside `hbm` and `hant`.) -/
theorem lemma_4_3_join {G Y : Type u} [Group G] [MetricSpace Y] [ProperSpace Y]
    [MulAction G Y] (o : Y) (hcat : IsCAT0 Y)
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hcoc : IsCocompactAction G Y) (hmin : IsMinimalAction G Y)
    (hjoin : IsNontrivialSphericalJoin (GeodesicRay o) titsAngle)
    (hbm : IsBoundaryMinimal Y o)
    (hant : ∀ ξ : GeodesicRay o, ∃ η : GeodesicRay o, titsAngle ξ η = Real.pi)
    (hcore : ∀ (Q : Set Y) (A : Set (GeodesicRay o)),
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
        IsMetricProduct Φ) :
    ¬ IsIrreducibleMetric Y := by
  have _ : _ ∧ _ := ⟨hunb, hmin⟩
  rcases hjoin with ⟨A, B, hj⟩
  have hA_ne : A.Nonempty := hj.1
  have hB_ne : B.Nonempty := hj.2.1
  let Q : Set Y := {y : Y | ∀ β ∈ B, busemann o β y ≤ 0}
  have hQ_ne : Q.Nonempty := ⟨o, fun β _ => (busemann_self o β).le⟩
  have hQ_cl : IsClosed Q := by
    have hEq : Q = ⋂ β ∈ B, {y : Y | busemann o β y ≤ 0} := by
      ext y; simp [Q]
    rw [hEq]
    exact isClosed_biInter fun β _ => isClosed_le (continuous_busemann o β) continuous_const
  have hQ_conv : IsGeodesicallyConvex Q := by
    intro x hx y hy γ hγ u hu β hβ
    exact (busemann_convex hcat o β hγ hu).trans (by nlinarith [hu.1, hu.2, hx β hβ, hy β hβ])
  have hQ_bdry := horoballInter_bdry hcat hj hant
  have hA_ant : ∀ a ∈ A, ∃ a' ∈ A, titsAngle a a' = Real.pi := by
    intro a ha
    obtain ⟨a', ha'⟩ := hant a
    exact ⟨a', join_antipode_mem_left hj ha ha', ha'⟩
  obtain ⟨C, U, C', hMC', _, Φ, hC_ne, hC_cl, hC_conv, hC_bdry, hC_min,
      hU_ne, hU_cl, hU_conv, hU_max, hΦ⟩ :=
    hcore Q A hQ_ne hQ_cl hQ_conv hQ_bdry hA_ant
  have hC_sub_U : C ⊆ U := hU_max C hC_ne hC_cl hC_conv hC_bdry hC_min
  have hAU : ∀ a ∈ A, ∃ (q : Y) (η : GeodesicRay q),
      (∀ t : NNReal, η t ∈ U) ∧ ∃ C₀ : ℝ, ∀ t : NNReal, dist (a t) (η t) ≤ C₀ := by
    intro a ha
    rcases (hC_bdry a).mp ha with ⟨q, η, hηC, C₀, hC₀⟩
    exact ⟨q, η, fun t => hC_sub_U (hηC t), C₀, hC₀⟩
  rcases hC_ne with ⟨c₀, hc₀⟩
  have hBU : ∀ b ∈ B, ∃ (q : Y) (η : GeodesicRay q),
      (∀ t : NNReal, η t ∈ U) ∧ ∃ C₀ : ℝ, ∀ t : NNReal, dist (b t) (η t) ≤ C₀ := by
    intro b hb
    refine ⟨c₀, asympRay hcat b c₀, fun t => ?_, dist c₀ o, fun t => ?_⟩
    · exact rayShift_image_subset_U hcat hj ⟨c₀, hc₀⟩ hC_cl hC_conv hC_bdry hC_min hU_max hb t
        ⟨c₀, hc₀, rfl⟩
    · rw [dist_comm]
      exact dist_asympRay_le hcat b c₀ t
  have hU_full : HasFullBoundarySubset o U :=
    fullBoundary_of_contains_join_factors hcat hj hU_ne hU_cl hU_conv hAU hBU
  have hU_univ : U = Set.univ := hbm U hU_ne hU_cl hU_conv hU_full
  let Ψ : {y : Y // y ∈ C} × C' ≃ Y :=
    { toFun := fun p => (Φ p).1
      invFun := fun y => Φ.symm ⟨y, hU_univ.symm ▸ Set.mem_univ y⟩
      left_inv := fun p => by simp
      right_inv := fun y => by simp }
  have hΨ : @IsMetricProduct Y {y : Y // y ∈ C} C' _ _ hMC' Ψ := fun p q => hΦ p q
  have hnt_C : Nontrivial {y : Y // y ∈ C} := by
    rcases hA_ne with ⟨a, ha⟩
    rcases (hC_bdry a).mp ha with ⟨q, η, hηC, _, _⟩
    refine ⟨⟨⟨η 0, hηC 0⟩, ⟨η 1, hηC 1⟩, fun h => ?_⟩⟩
    have hd : dist (η 0) (η 1) = 1 := by
      rw [η.dist_eq]
      norm_num
    have h0 : dist (η 0) (η 1) = 0 := by
      have : η 0 = η 1 := congrArg Subtype.val h
      simp [this, dist_self]
    linarith
  have hnt_C' : Nontrivial C' := by
    by_contra hnot_nt
    have hsub_C' : ∀ q₁ q₂ : C', q₁ = q₂ := by
      intro q₁ q₂
      by_contra hne
      exact hnot_nt ⟨⟨q₁, q₂, hne⟩⟩
    let f : Y → Y := fun y => (Ψ.symm y).1.1
    have hf_mem : ∀ y : Y, f y ∈ C := fun y => (Ψ.symm y).1.2
    have hf_iso : Isometry f := by
      apply Isometry.of_dist_eq
      intro y₁ y₂
      let p₁ := Ψ.symm y₁
      let p₂ := Ψ.symm y₂
      have h1 : dist y₁ y₂ = dist (Ψ p₁) (Ψ p₂) := by simp [p₁, p₂]
      have h2 : p₁.2 = p₂.2 := hsub_C' p₁.2 p₂.2
      rw [h1, hΨ p₁ p₂, h2, @dist_self C' hMC'.toPseudoMetricSpace]
      have hsq : dist p₁.1 p₂.1 ^ 2 + (0 : ℝ) ^ 2 = dist p₁.1 p₂.1 ^ 2 := by ring
      rw [hsq, Real.sqrt_sq dist_nonneg]
      rfl
    have hf_iter_dist : ∀ (k : ℕ) (x y : Y), dist ((f^[k]) x) ((f^[k]) y) = dist x y := by
      intro k
      induction k with
      | zero => intro x y; rfl
      | succ k ih => intro x y; simp only [Function.iterate_succ_apply', hf_iso.dist_eq, ih]
    rcases hB_ne with ⟨β, hβ⟩
    have hconst : ∀ x ∈ C, ∀ y ∈ C, busemann o β x = busemann o β y :=
      fun x hx y hy =>
        busemann_const_on_minimal_core hcat hj hC_cl hC_conv hC_bdry hC_min hβ hx hy
    let φ₁ : Y → Y := fun y => asympRay hcat β y 1
    have hφ₁_self : ∀ y : Y, dist y (φ₁ y) = 1 := fun y => by
      simpa [φ₁] using ray_dist_zero (asympRay hcat β y) 1
    have hφ₁_far : ∀ u ∈ C, ∀ y ∈ C, (1 : ℝ) ≤ dist (φ₁ u) y := fun u hu y hy => by
      simpa [φ₁] using rayShift_nearest_on_core hcat β hconst 1 hu hy
    rcases hcoc with ⟨hiso, K, hK_comp, hK_cov⟩
    have hK_cov_balls : K ⊆ ⋃ n : ℕ, Metric.ball o ((n : ℝ) + 1) := by
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x o)
      exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (by linarith)⟩
    obtain ⟨S₀, hS₀⟩ := hK_comp.elim_finite_subcover
      (fun n : ℕ => Metric.ball o ((n : ℝ) + 1)) (fun _ => Metric.isOpen_ball) hK_cov_balls
    let R : ℝ := ((S₀.sup id : ℕ) : ℝ) + 1
    have hK_ball : ∀ k ∈ K, dist o k ≤ R := by
      intro k hk
      rcases Set.mem_iUnion₂.mp (hS₀ hk) with ⟨n, hnS, hkn⟩
      rw [Metric.mem_ball, dist_comm] at hkn
      have hn_le : (n : ℝ) ≤ ((S₀.sup id : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.le_sup (f := id) hnS)
      linarith
    have hL_comp : IsCompact (Metric.closedBall o (R + 1)) := isCompact_closedBall o (R + 1)
    obtain ⟨S, hScov⟩ := hL_comp.elim_finite_subcover
      (fun x : Y => Metric.ball x (1 / 2)) (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
    let N : ℕ := S.card + 1
    let z_star : Y := (f^[N]) c₀
    let u_pt : ℕ → Y := fun i => (f^[N - i]) c₀
    let w_pt : ℕ → Y := fun i => (f^[i]) (φ₁ (u_pt i))
    have hu_mem : ∀ i < N, u_pt i ∈ C := by
      intro i hi
      have hpos : 1 ≤ N - i := Nat.le_sub_of_add_le (by omega)
      have hEq : N - i = (N - i - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      dsimp [u_pt]
      rw [hEq, Function.iterate_succ_apply']
      exact hf_mem _
    have hz_eq : ∀ i < N, (f^[i]) (u_pt i) = z_star := by
      intro i hi
      dsimp [u_pt, z_star]
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi.le]
    have hw_rad : ∀ i < N, dist z_star (w_pt i) = 1 := by
      intro i hi
      rw [← hz_eq i hi]
      dsimp [w_pt]
      rw [hf_iter_dist i, hφ₁_self]
    have hw_sep : ∀ {i j : ℕ}, i < j → j < N → (1 : ℝ) ≤ dist (w_pt i) (w_pt j) := by
      intro i j hij hjN
      have hji_pos : 1 ≤ j - i := Nat.le_sub_of_add_le (by omega)
      have hwj_eq : w_pt j = (f^[i]) ((f^[j - i]) (φ₁ (u_pt j))) := by
        dsimp [w_pt]
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij.le]
      rw [hwj_eq]
      dsimp [w_pt]
      rw [hf_iter_dist i]
      have hsub_eq : j - i = (j - i - 1) + 1 := (Nat.sub_add_cancel hji_pos).symm
      have hmemC : (f^[j - i]) (φ₁ (u_pt j)) ∈ C := by
        rw [hsub_eq, Function.iterate_succ_apply']
        exact hf_mem _
      exact hφ₁_far (u_pt i) (hu_mem i (hij.trans hjN)) _ hmemC
    obtain ⟨g, k, hkK, hgk⟩ := hK_cov z_star
    let v_pt : ℕ → Y := fun i => g⁻¹ • w_pt i
    have hv_mem : ∀ i ∈ Finset.range N, v_pt i ∈ Metric.closedBall o (R + 1) := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      rw [Metric.mem_closedBall, dist_comm]
      have hgk' : g⁻¹ • z_star = k := by rw [← hgk, inv_smul_smul]
      have h1 : dist k (v_pt i) = 1 := by
        rw [← hgk']
        dsimp [v_pt]
        rw [(hiso g⁻¹).dist_eq, hw_rad i hiN]
      linarith [dist_triangle o k (v_pt i), hK_ball k hkK]
    have hv_in_union : ∀ i : ℕ, ∃ x : Y, i ∈ Finset.range N → x ∈ S ∧ v_pt i ∈ Metric.ball x (1 / 2) := by
      intro i
      by_cases hi : i ∈ Finset.range N
      · rcases Set.mem_iUnion₂.mp (hScov (hv_mem i hi)) with ⟨x, hxS, hvx⟩
        exact ⟨x, fun _ => ⟨hxS, hvx⟩⟩
      · exact ⟨o, fun h => False.elim (hi h)⟩
    choose idx hidx using hv_in_union
    have hmaps : Set.MapsTo idx (Finset.range N) S := fun i hi => (hidx i hi).1
    have hcard_lt : S.card < (Finset.range N).card := by
      rw [Finset.card_range]
      exact Nat.lt_succ_self S.card
    obtain ⟨i, hiR, j, hjR, hij_ne, hidx_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    have hvi : dist (v_pt i) (idx i) < 1 / 2 := Metric.mem_ball.mp (hidx i hiR).2
    have hvj : dist (v_pt j) (idx i) < 1 / 2 := by
      rw [hidx_eq]
      exact Metric.mem_ball.mp (hidx j hjR).2
    have hv_lt : dist (v_pt i) (v_pt j) < 1 := by
      have htri := dist_triangle (v_pt i) (idx i) (v_pt j)
      rw [dist_comm (idx i) (v_pt j)] at htri
      linarith
    have hv_ge : (1 : ℝ) ≤ dist (v_pt i) (v_pt j) := by
      dsimp [v_pt]
      rw [(hiso g⁻¹).dist_eq]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hw_sep hij (Finset.mem_range.mp hjR)
      · exact False.elim (hij_ne rfl)
      · rw [dist_comm]
        exact hw_sep hji (Finset.mem_range.mp hiR)
    linarith
  intro hirr
  exact hirr ⟨{y : Y // y ∈ C}, C', inferInstance, hMC', hnt_C, hnt_C', Ψ, hΨ⟩

end WeakTitsCAT0.Stage2
