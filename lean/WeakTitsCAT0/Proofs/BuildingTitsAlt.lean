-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Proofs.BuildingTopology

/-!
# Minimal Set (Lemma 3.4), Fixed Point Dichotomy (Proposition 3.5), Generic Opposite (Lemma 3.6), and Theorem 1.5

This module completes the proof of Theorem 1.5:
- **Lemma 3.4** (`lemma_3_4_minimal_set`): unique minimal nonempty closed `G₀`-invariant subset
  `M ⊆ Ch`, `G`-invariance of `M`, and leading sequences from every `D ∈ M` to every `C ∈ Ch`
- **Proposition 3.5** (`proposition_3_5_fixed_point`): all 5 steps showing that if `M` contains
  no pair of opposite chambers, then `G` fixes a point of `∂X`
- **Lemma 3.6** (`lemma_3_6_generic_opposite`): if `M` contains an opposite pair, then every
  finite collection of chambers has a common opposite in `M`
- **Theorem 1.5** (`theorem_1_5_proof`): ping-pong on compact neighborhoods of four chambers
  yielding `FixesBoundaryPoint G o ∨ ContainsFreeSubgroup2 G`
-/

@[expose] public section

namespace WeakTitsCAT0.Building

open Filter Topology WeakTitsCAT0.Boundary WeakTitsCAT0.WeylBuilding

namespace BuildingData

variable {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X]
variable {hcat : IsCAT0 X} {hiso : ∀ g : G, Isometry (fun x : X => g • x)} {o : X}
variable (B : BuildingData hcat hiso o)

/-- Helper: `w₀⁻¹ = w₀` for the unique longest element `w₀` of `W`. -/
lemma longest_inv_eq {w₀ : B.W} (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀) :
    w₀⁻¹ = w₀ := by
  have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
  have : Finite B.W := B.finite_W
  have : Nonempty (ChType B) := B.nonempty_Ch
  obtain ⟨w₀', _, huniq⟩ := existsUnique_longest B.cs B.δ B.isThickWeylBuilding
  exact (huniq w₀⁻¹ fun w => by rw [B.cs.length_inv]; exact hw₀ w).trans (huniq w₀ hw₀).symm

omit [ProperSpace X] in
/-- Helper: in a CAT(0) space, for `r ≤ K ≤ d(o, x)` and a ray `ξ`,
`d(rayProj o x r, ξ r) ≤ (r / K) * d(rayProj o x K, ξ K)`. -/
lemma rayProj_dist_ray_le (x : X) (ξ : GeodesicRay o) {r K : NNReal}
    (hrK : (r : ℝ) ≤ K) (hKx : (K : ℝ) ≤ dist o x) (hKpos : 0 < (K : ℝ)) :
    dist (rayProj hcat o x r) (ξ r) ≤ ((r : ℝ) / K) * dist (rayProj hcat o x K) (ξ K) := by
  have hx_pos : 0 < dist o x := lt_of_lt_of_le hKpos hKx
  have hsegx := seg_subsegment (geoSeg_spec hcat o x) (div_nonneg hKpos.le hx_pos.le)
    ((div_le_one hx_pos).mpr hKx)
  have hsegξ := seg_of_ray ξ K
  have ht : (r : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg r.coe_nonneg hKpos.le, (div_le_one hKpos).mpr hrK⟩
  have hle := cat0_dist_le_mul hcat hsegx hsegξ ht
  have hminK : min 1 ((K : ℝ) / dist o x) = (K : ℝ) / dist o x :=
    min_eq_right ((div_le_one hx_pos).mpr hKx)
  have hminr : min 1 ((r : ℝ) / dist o x) = (r : ℝ) / dist o x :=
    min_eq_right ((div_le_one hx_pos).mpr (hrK.trans hKx))
  have hmul : ((r : ℝ) / K) * ((K : ℝ) / dist o x) = (r : ℝ) / dist o x := by
    field_simp [hKpos.ne']
  have hsub : ((r : ℝ) / K * K).toNNReal = r := by
    rw [div_mul_cancel₀ _ hKpos.ne', Real.toNNReal_coe]
  simpa [rayProj, hminK, hminr, hmul, hsub] using hle

/-- Every nonempty closed `G₀`-invariant subset of `Ch` contains a minimal nonempty closed
`G₀`-invariant subset (by Zorn's lemma and compactness of `Ch`). -/
lemma exists_minimal_closed_G0_inv (S₀ : Set (ChType B)) (hS₀_ne : S₀.Nonempty)
    (hS₀_closed : @IsClosed (ChType B) B.chTop S₀)
    (hS₀_inv : ∀ g : B.G0, ∀ C ∈ S₀, B.actCh g.1 C ∈ S₀) :
    ∃ M : Set (ChType B), M ⊆ S₀ ∧ M.Nonempty ∧ @IsClosed (ChType B) B.chTop M ∧
      (∀ g : B.G0, ∀ C ∈ M, B.actCh g.1 C ∈ M) ∧
      ∀ K : Set (ChType B), K ⊆ M → K.Nonempty → @IsClosed (ChType B) B.chTop K →
        (∀ g : B.G0, ∀ C ∈ K, B.actCh g.1 C ∈ K) → K = M := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : CompactSpace (ChType B) := B.ch_compactSpace
  let 𝒮 : Set (Set (ChType B)) :=
    {S | S ⊆ S₀ ∧ S.Nonempty ∧ IsClosed S ∧ ∀ g : B.G0, ∀ C ∈ S, B.actCh g.1 C ∈ S}
  have hS₀_mem : S₀ ∈ 𝒮 := ⟨Set.Subset.rfl, hS₀_ne, hS₀_closed, hS₀_inv⟩
  have hzorn := zorn_superset_nonempty 𝒮 (fun c hc𝒮 hchain hcne => ?_) S₀ hS₀_mem
  · rcases hzorn with ⟨M, hMS₀, hM_mem, hM_min⟩
    refine ⟨M, hM_mem.1, hM_mem.2.1, hM_mem.2.2.1, hM_mem.2.2.2, fun K hKM hKne hKcl hKinv => ?_⟩
    exact Set.Subset.antisymm hKM (hM_min ⟨hKM.trans hM_mem.1, hKne, hKcl, hKinv⟩ hKM)
  · refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun S hS => Set.sInter_subset_of_mem hS⟩
    · obtain ⟨S, hS⟩ := hcne
      exact (Set.sInter_subset_of_mem hS).trans (hc𝒮 hS).1
    · have : Nonempty c := hcne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) c := fun S₁ hS₁ S₂ hS₂ => by
        rcases hchain.total hS₁ hS₂ with h | h
        · exact ⟨S₁, hS₁, Set.Subset.rfl, h⟩
        · exact ⟨S₂, hS₂, h, Set.Subset.rfl⟩
      have hne_c : ∀ S ∈ c, S.Nonempty := fun S hS => (hc𝒮 hS).2.1
      have hcl_c : ∀ S ∈ c, IsClosed S := fun S hS => (hc𝒮 hS).2.2.1
      have hcp_c : ∀ S ∈ c, IsCompact S := fun S hS => (hcl_c S hS).isCompact
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir hne_c hcp_c hcl_c
    · exact isClosed_sInter fun S hS => (hc𝒮 hS).2.2.1
    · intro g C hC S hS
      exact (hc𝒮 hS).2.2.2 g C (hC S hS)

/-- **Lemma 3.4:** There exists a unique minimal nonempty closed `G₀`-invariant subset `M ⊆ Ch`.
It is `G`-invariant, and for every `D ∈ M` and `C ∈ Ch`, there is a sequence in `G₀` leading
from `D` to `C`. -/
theorem lemma_3_4_minimal_set (hlim : HasFullLimitSet G o) {w₀ : B.W}
    (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀) :
    ∃ M : Set (ChType B),
      M.Nonempty ∧ @IsClosed (ChType B) B.chTop M ∧
      (∀ g : B.G0, ∀ C ∈ M, B.actCh g.1 C ∈ M) ∧
      (∀ K : Set (ChType B), K ⊆ M → K.Nonempty → @IsClosed (ChType B) B.chTop K →
        (∀ g : B.G0, ∀ C ∈ K, B.actCh g.1 C ∈ K) → K = M) ∧
      (∀ g : G, ∀ C ∈ M, B.actCh g C ∈ M) ∧
      (∀ D ∈ M, ∀ C : ChType B, ∃ g : ℕ → B.G0, B.Leads g D C) := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
  have : Finite B.W := B.finite_W
  have : Nonempty (ChType B) := B.nonempty_Ch
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  have : CompactSpace (ChType B) := B.ch_compactSpace
  -- Step 1: Existence of a minimal set `M`.
  obtain ⟨M, -, hM_ne, hM_cl, hM_inv, hM_min⟩ :=
    B.exists_minimal_closed_G0_inv Set.univ Set.univ_nonempty isClosed_univ (fun _ _ _ => trivial)
  -- Step 2: Uniqueness of minimal sets!
  have huniq : ∀ M' : Set (ChType B), M'.Nonempty → IsClosed M' →
      (∀ g : B.G0, ∀ C ∈ M', B.actCh g.1 C ∈ M') →
      (∀ K : Set (ChType B), K ⊆ M' → K.Nonempty → IsClosed K →
        (∀ g : B.G0, ∀ C ∈ K, B.actCh g.1 C ∈ K) → K = M') → M' = M := by
    intro M' hM'_ne hM'_cl hM'_inv hM'_min
    obtain ⟨D₁, hD₁⟩ := hM'_ne
    obtain ⟨D₂, hD₂⟩ := hM_ne
    obtain ⟨D, hD₁D, hD₂D⟩ := exists_common_opposite B.cs B.δ B.isThickWeylBuilding hw₀ D₁ D₂
    obtain ⟨C, g, hlead⟩ := B.lemma_3_3_2a hlim hw₀ D
    have h1 := B.lemma_3_3_1a hw₀ hlead (tendsto_const_nhds (x := D₁)) hD₁D
    have h2 := B.lemma_3_3_1a hw₀ hlead (tendsto_const_nhds (x := D₂)) hD₂D
    have hCM' : C ∈ M' := hM'_cl.mem_of_tendsto h1 (Eventually.of_forall fun n => hM'_inv (g n) D₁ hD₁)
    have hCM : C ∈ M := hM_cl.mem_of_tendsto h2 (Eventually.of_forall fun n => hM_inv (g n) D₂ hD₂)
    have hinter_ne : (M' ∩ M).Nonempty := ⟨C, hCM', hCM⟩
    have hinter_cl : IsClosed (M' ∩ M) := hM'_cl.inter hM_cl
    have hinter_inv : ∀ h : B.G0, ∀ E ∈ M' ∩ M, B.actCh h.1 E ∈ M' ∩ M :=
      fun h E ⟨h1, h2⟩ => ⟨hM'_inv h E h1, hM_inv h E h2⟩
    have hEq1 : M' ∩ M = M' := hM'_min (M' ∩ M) Set.inter_subset_left hinter_ne hinter_cl hinter_inv
    have hEq2 : M' ∩ M = M := hM_min (M' ∩ M) Set.inter_subset_right hinter_ne hinter_cl hinter_inv
    exact hEq1.symm.trans hEq2
  -- Step 3: `G`-invariance of `M`.
  have hG_inv : ∀ g : G, ∀ C ∈ M, B.actCh g C ∈ M := by
    intro g
    let M' : Set (ChType B) := B.actCh g '' M
    have hnorm : B.G0.Normal := B.G0_normal
    have hM'_ne : M'.Nonempty := hM_ne.image _
    have hM'_cl : IsClosed M' := by
      have hpre : M' = (B.actCh g⁻¹) ⁻¹' M := by
        ext E
        simp only [M', Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨C, hC, rfl⟩; rwa [← B.actCh_mul, inv_mul_cancel, B.actCh_one]
        · intro hE; exact ⟨B.actCh g⁻¹ E, hE, by rw [← B.actCh_mul, mul_inv_cancel, B.actCh_one]⟩
      rw [hpre]
      exact hM_cl.preimage (B.continuous_actCh g⁻¹)
    have hM'_inv : ∀ h : B.G0, ∀ E ∈ M', B.actCh h.1 E ∈ M' := by
      rintro h _ ⟨C, hC, rfl⟩
      have hconj : g⁻¹ * h.1 * g ∈ B.G0 := by
        have := hnorm.conj_mem h.1 h.2 g⁻¹
        simpa [inv_inv] using this
      refine ⟨B.actCh (⟨g⁻¹ * h.1 * g, hconj⟩ : B.G0).1 C, hM_inv ⟨_, hconj⟩ C hC, ?_⟩
      simp [← B.actCh_mul, mul_assoc]
    have hM'_min : ∀ K : Set (ChType B), K ⊆ M' → K.Nonempty → IsClosed K →
        (∀ h : B.G0, ∀ E ∈ K, B.actCh h.1 E ∈ K) → K = M' := by
      intro K hKM' hKne hKcl hKinv
      let K' : Set (ChType B) := B.actCh g⁻¹ '' K
      have hK'M : K' ⊆ M := by
        rintro _ ⟨E, hE, rfl⟩
        rcases hKM' hE with ⟨C, hC, rfl⟩
        rwa [← B.actCh_mul, inv_mul_cancel, B.actCh_one]
      have hK'cl : IsClosed K' := by
        have hpre : K' = (B.actCh g) ⁻¹' K := by
          ext C
          simp only [K', Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨E, hE, rfl⟩; rwa [← B.actCh_mul, mul_inv_cancel, B.actCh_one]
          · intro hC; exact ⟨B.actCh g C, hC, by rw [← B.actCh_mul, inv_mul_cancel, B.actCh_one]⟩
        rw [hpre]; exact hKcl.preimage (B.continuous_actCh g)
      have hK'inv : ∀ h : B.G0, ∀ C ∈ K', B.actCh h.1 C ∈ K' := by
        rintro h _ ⟨E, hE, rfl⟩
        have hconj : g * h.1 * g⁻¹ ∈ B.G0 := hnorm.conj_mem h.1 h.2 g
        refine ⟨B.actCh (⟨g * h.1 * g⁻¹, hconj⟩ : B.G0).1 E, hKinv ⟨_, hconj⟩ E hE, ?_⟩
        simp [← B.actCh_mul, mul_assoc]
      have hK'eq : K' = M := hM_min K' hK'M (hKne.image _) hK'cl hK'inv
      ext E
      constructor
      · exact fun h => hKM' h
      · rintro ⟨C, hC, rfl⟩
        rw [← hK'eq] at hC
        rcases hC with ⟨E', hE', hEq⟩
        have : B.actCh g (B.actCh g⁻¹ E') = B.actCh g C := congrArg (B.actCh g) hEq
        rw [← B.actCh_mul, mul_inv_cancel, B.actCh_one] at this
        rwa [← this]
    have hEq : M' = M := huniq M' hM'_ne hM'_cl hM'_inv hM'_min
    intro C hC
    rw [← hEq]
    exact ⟨C, hC, rfl⟩
  -- Step 4: Leading from every `D ∈ M` to every `C ∈ Ch`.
  have hlead_all : ∀ D ∈ M, ∀ C : ChType B, ∃ g : ℕ → B.G0, B.Leads g D C := by
    intro D hD C
    let S : Set (ChType B) := {E : ChType B | ∃ g : ℕ → B.G0, B.Leads g E C}
    have hS_ne : S.Nonempty := by
      obtain ⟨E, g, hlg⟩ := B.lemma_3_3_2b hlim hw₀ C
      exact ⟨E, g, hlg⟩
    have hS_inv : ∀ k : B.G0, ∀ E ∈ S, B.actCh k.1 E ∈ S := by
      rintro k E ⟨g, hlg⟩
      have h1 := B.lemma_3_3_1c hlg 1 k⁻¹
      simp only [one_mul, Subgroup.coe_inv, inv_inv, Subgroup.coe_one, B.actCh_one] at h1
      exact ⟨fun n => g n * k⁻¹, h1⟩
    have hS_cl : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro E_seq E hE_mem hE_lim
      choose g hg using hE_mem
      have hopt_lim : Tendsto (fun m => B.chamberPt (E_seq m) (B.op B.t)) atTop
          (nhds (B.chamberPt E (B.op B.t))) :=
        (B.lemma_3_1_2 (B.op B.t)).continuousAt.tendsto.comp hE_lim
      -- Diagonal choice: for each `k : ℕ`, pick `m_k` and `n_k` so that `h k = g m_k n_k` has
      -- `dist o (h k • o) ≥ k + 1`, `dist o ((h k)⁻¹ • o) ≥ k + 1`,
      -- `dist (rayProj o (h k • o) (k + 1)) (C(t) (k + 1)) < 1 / (k + 1)`, and
      -- `dist (rayProj o ((h k)⁻¹ • o) (k + 1)) (E(op t) (k + 1)) < 1 / (k + 1)`.
      have hdiag : ∀ k : ℕ, ∃ h : B.G0,
          ((k : ℝ) + 1 ≤ dist o (h.1 • o)) ∧
          ((k : ℝ) + 1 ≤ dist o (h.1⁻¹ • o)) ∧
          (dist (rayProj hcat o (h.1 • o) (k + 1 : ℕ)) (B.chamberPt C B.t (k + 1 : ℕ)) <
            1 / ((k : ℝ) + 1)) ∧
          (dist (rayProj hcat o (h.1⁻¹ • o) (k + 1 : ℕ)) (B.chamberPt E (B.op B.t) (k + 1 : ℕ)) <
            1 / ((k : ℝ) + 1)) := by
        intro k
        have hε : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
        have hm_lim := Metric.tendsto_nhds.mp
          ((ray_tendsto_iff_pointwise.mp hopt_lim) (k + 1 : ℕ)) _ hε
        obtain ⟨m, hm⟩ := (eventually_atTop.mp hm_lim)
        have hm_dist : dist (B.chamberPt (E_seq m) (B.op B.t) (k + 1 : ℕ))
            (B.chamberPt E (B.op B.t) (k + 1 : ℕ)) < 1 / (2 * ((k : ℝ) + 1)) := hm m le_rfl
        have hlead_m := hg m
        have hfwd := (tendstoRay_iff_rayProj hcat).mp hlead_m.1
        have hinv := (tendstoRay_iff_rayProj hcat).mp hlead_m.2
        have hev1 := hfwd.1.eventually (eventually_ge_atTop ((k : ℝ) + 1))
        have hev2 := hinv.1.eventually (eventually_ge_atTop ((k : ℝ) + 1))
        have hev3 := Metric.tendsto_nhds.mp (hfwd.2 (k + 1 : ℕ)) (1 / ((k : ℝ) + 1)) (by positivity)
        have hev4 := Metric.tendsto_nhds.mp (hinv.2 (k + 1 : ℕ)) (1 / (2 * ((k : ℝ) + 1))) hε
        obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
        refine ⟨g m n, hn1, hn2, hn3, ?_⟩
        calc dist (rayProj hcat o ((g m n).1⁻¹ • o) (k + 1 : ℕ)) (B.chamberPt E (B.op B.t) (k + 1 : ℕ))
            ≤ dist (rayProj hcat o ((g m n).1⁻¹ • o) (k + 1 : ℕ))
                (B.chamberPt (E_seq m) (B.op B.t) (k + 1 : ℕ)) +
              dist (B.chamberPt (E_seq m) (B.op B.t) (k + 1 : ℕ))
                (B.chamberPt E (B.op B.t) (k + 1 : ℕ)) := dist_triangle _ _ _
          _ < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_lt_add hn4 hm_dist
          _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
      choose h hh1 hh2 hh3 hh4 using hdiag
      refine ⟨h, (tendstoRay_iff_rayProj hcat).mpr ⟨?_, ?_⟩, (tendstoRay_iff_rayProj hcat).mpr ⟨?_, ?_⟩⟩
      · refine tendsto_atTop_atTop.mpr fun R => ⟨Nat.ceil R, fun k hk => ?_⟩
        exact (Nat.le_ceil R).trans (by linarith [hh1 k, show (Nat.ceil R : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk])
      · intro r
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (max (r : ℝ) (1 / ε))
        filter_upwards [eventually_ge_atTop N] with k hk
        have hkr : (r : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have : (r : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
          have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          push_cast; linarith
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hle := rayProj_dist_ray_le (hcat := hcat) ((h k).1 • o) (B.chamberPt C B.t)
          (r := r) (K := (k + 1 : ℕ)) hkr (by push_cast; exact hh1 k) hkpos
        have hfrac : (r : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hkpos).mpr hkr
        have hlt_ε : 1 / ((k : ℝ) + 1) < ε := by
          have h1 : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
          have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have h3 := (div_lt_iff₀ hε).mp h1
          nlinarith
        calc dist (rayProj hcat o ((h k).1 • o) r) (B.chamberPt C B.t r)
            ≤ ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                dist (rayProj hcat o ((h k).1 • o) (k + 1 : ℕ)) (B.chamberPt C B.t (k + 1 : ℕ)) := hle
          _ ≤ 1 * dist (rayProj hcat o ((h k).1 • o) (k + 1 : ℕ)) (B.chamberPt C B.t (k + 1 : ℕ)) :=
              mul_le_mul_of_nonneg_right hfrac dist_nonneg
          _ = dist (rayProj hcat o ((h k).1 • o) (k + 1 : ℕ)) (B.chamberPt C B.t (k + 1 : ℕ)) := one_mul _
          _ < 1 / ((k : ℝ) + 1) := hh3 k
          _ < ε := hlt_ε
      · refine tendsto_atTop_atTop.mpr fun R => ⟨Nat.ceil R, fun k hk => ?_⟩
        exact (Nat.le_ceil R).trans (by linarith [hh2 k, show (Nat.ceil R : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk])
      · intro r
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (max (r : ℝ) (1 / ε))
        filter_upwards [eventually_ge_atTop N] with k hk
        have hkr : (r : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have : (r : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
          have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          push_cast; linarith
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hle := rayProj_dist_ray_le (hcat := hcat) ((h k).1⁻¹ • o) (B.chamberPt E (B.op B.t))
          (r := r) (K := (k + 1 : ℕ)) hkr (by push_cast; exact hh2 k) hkpos
        have hfrac : (r : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hkpos).mpr hkr
        have hlt_ε : 1 / ((k : ℝ) + 1) < ε := by
          have h1 : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
          have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have h3 := (div_lt_iff₀ hε).mp h1
          nlinarith
        calc dist (rayProj hcat o ((h k).1⁻¹ • o) r) (B.chamberPt E (B.op B.t) r)
            ≤ ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                dist (rayProj hcat o ((h k).1⁻¹ • o) (k + 1 : ℕ)) (B.chamberPt E (B.op B.t) (k + 1 : ℕ)) := hle
          _ ≤ 1 * dist (rayProj hcat o ((h k).1⁻¹ • o) (k + 1 : ℕ)) (B.chamberPt E (B.op B.t) (k + 1 : ℕ)) :=
              mul_le_mul_of_nonneg_right hfrac dist_nonneg
          _ = dist (rayProj hcat o ((h k).1⁻¹ • o) (k + 1 : ℕ)) (B.chamberPt E (B.op B.t) (k + 1 : ℕ)) := one_mul _
          _ < 1 / ((k : ℝ) + 1) := hh4 k
          _ < ε := hlt_ε
    obtain ⟨M', hM'S, hM'_ne, hM'_cl, hM'_inv, hM'_min⟩ :=
      B.exists_minimal_closed_G0_inv S hS_ne hS_cl hS_inv
    have hEq : M' = M := huniq M' hM'_ne hM'_cl hM'_inv hM'_min
    exact hM'S (hEq.symm ▸ hD)
  exact ⟨M, hM_ne, hM_cl, hM_inv, hM_min, hG_inv, hlead_all⟩

/-- Step 5 of Proposition 3.5 (unified for `L = 0` and `L ≥ 1`): if a nonempty `G`-invariant
subset `M ⊆ Ch` lies in a proper parabolic residue `{E | δ D E ∈ W_J}` (`J ≠ Set.univ`, `D ∈ M`),
then `G` fixes a point of `∂X`. -/
lemma fixed_point_of_subset_proper_residue
    {M : Set (ChType B)} (hG_inv : ∀ g : G, ∀ C ∈ M, B.actCh g C ∈ M)
    {D : ChType B} (hDM : D ∈ M) {J : Set (Fin B.d)} (hJ_ne : J ≠ Set.univ)
    (hM_sub : ∀ E ∈ M, B.δ D E ∈ parabolic B.cs J) :
    FixesBoundaryPoint G o := by
  classical
  obtain ⟨p, hp⟩ := B.hface J hJ_ne
  let x₀ : GeodesicRay o := B.chamberPt D p
  have hx₀_in_M : ∀ E ∈ M, x₀ ∈ E.1 := fun E hE =>
    hp D E (hM_sub E hE) x₀ (B.chamberPt_mem D p) (B.theta_chamberPt D p)
  -- `G₀` fixes `x₀`!
  have hG0_fix : ∀ g₀ : B.G0, boundaryAct hcat hiso o g₀.1 x₀ = x₀ := by
    intro g₀
    have hg₀D : B.actCh g₀.1 D ∈ M := hG_inv g₀.1 D hDM
    have h1 : x₀ ∈ (B.actCh g₀.1 D).1 := hx₀_in_M _ hg₀D
    have h2 : boundaryAct hcat hiso o g₀.1 x₀ ∈ (B.actCh g₀.1 D).1 :=
      ⟨x₀, B.chamberPt_mem D p, rfl⟩
    have hθ1 : B.θ x₀ = p := B.theta_chamberPt D p
    have hθ2 : B.θ (boundaryAct hcat hiso o g₀.1 x₀) = p := by
      rw [B.G0_actCh_preserves_theta g₀, hθ1]
    rw [B.eq_chamberPt_of_mem h2 hθ2, B.eq_chamberPt_of_mem h1 hθ1]
  -- Every `g • x₀` lies in `D.1`!
  have horb_in_D : ∀ g : G, boundaryAct hcat hiso o g x₀ ∈ D.1 := by
    intro g
    have hginvD : B.actCh g⁻¹ D ∈ M := hG_inv g⁻¹ D hDM
    have hx₀_in : x₀ ∈ (B.actCh g⁻¹ D).1 := hx₀_in_M _ hginvD
    rcases hx₀_in with ⟨y, hyD, hy_eq⟩
    have h1 : boundaryAct hcat hiso o g x₀ = y := by
      have := congrArg (boundaryAct hcat hiso o g) hy_eq.symm
      simpa [boundaryEquiv, ← boundaryAct_mul, mul_inv_cancel, boundaryAct_one] using this
    rwa [h1]
  -- Orbit `V = {g • x₀ | g : G}` is finite (since `G₀` has finite index in `G` and fixes `x₀`!).
  have hG0_fi : B.G0.FiniteIndex := B.G0_finiteIndex
  have hquot_fin : Finite (G ⧸ B.G0) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ B.G0) := Fintype.ofFinite (G ⧸ B.G0)
  have hG0_norm : B.G0.Normal := B.G0_normal
  let orbMap : (G ⧸ B.G0) → GeodesicRay o :=
    Quotient.lift (fun g : G => boundaryAct hcat hiso o g x₀) fun g₁ g₂ hrel => by
      have h1 := hG0_fix ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩
      have h2 := congrArg (boundaryAct hcat hiso o g₁) h1
      simpa [← boundaryAct_mul, mul_assoc, mul_inv_cancel_left] using h2.symm
  -- Pull `V` back to `ΔSet B` via `ι₁ = B.chamberChart D`!
  let ι₁ := B.chamberChart D
  have hι₁ : ι₁ ∈ B.A := B.chamberChart_mem D
  have hι₁_inj : Function.Injective ι₁ := B.chart_injective hι₁
  have hι₁_pull : ∀ q : G ⧸ B.G0, ∃ u : ΔSet B, ι₁ u.1 = orbMap q := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      have hmem : boundaryAct hcat hiso o g x₀ ∈ D.1 := horb_in_D g
      rw [B.chamberChart_image D] at hmem
      rcases hmem with ⟨u, hu, heq⟩
      exact ⟨⟨u, hu⟩, heq⟩
  choose u_of hu_of using hι₁_pull
  let V₀ : Finset (SphereVec B.d) := Finset.univ.image (fun q : G ⧸ B.G0 => (u_of q).1)
  have hV₀_ne : V₀.Nonempty := ⟨(u_of (QuotientGroup.mk 1)).1,
    Finset.mem_image.mpr ⟨QuotientGroup.mk 1, Finset.mem_univ _, rfl⟩⟩
  have hV₀_Δ : ∀ v ∈ V₀, v ∈ ΔSet B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
    exact (u_of q).2
  have hV₀_nn : ∀ u ∈ V₀, ∀ v ∈ V₀, 0 ≤ inner ℝ u.1 v.1 := fun u hu v hv =>
    B.hΔ_acute ⟨u, hV₀_Δ u hu⟩ ⟨v, hV₀_Δ v hv⟩
  obtain ⟨hS_pos, c₀, hc₀_eq, hc₀_conv, hc₀_le, hc₀_uniq⟩ :=
    spherical_barycenter_spec V₀ hV₀_ne hV₀_nn
  -- `ΔSet B` is spherically convex, so `c₀ ∈ ΔSet B`!
  have hΔ_conv : IsSphericallyConvex (ΔSet B) := by
    intro u hu v hv _ t ht w ⟨c, hcpos, hw⟩ α hα hαv₀
    rw [hw, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left]
    have h1 : 0 ≤ inner ℝ u.1 α := hu α hα hαv₀
    have h2 : 0 ≤ inner ℝ v.1 α := hv α hα hαv₀
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    simp only [conj_trivial]
    exact mul_nonneg hcpos.le (add_nonneg (mul_nonneg ht1 h1) (mul_nonneg ht.1 h2))
  have hc₀_Δ : c₀ ∈ ΔSet B := hc₀_conv (ΔSet B) hΔ_conv hV₀_Δ
  -- Let `c = ι₁ c₀ ∈ D.1`! Prove `∀ g : G, boundaryAct g c = c`!
  rw [fixesBoundaryPoint_iff hcat hiso o]
  refine ⟨ι₁ c₀, fun g => ?_⟩
  let ι₂ := B.chamberChart (B.actCh g D)
  have hι₂ : ι₂ ∈ B.A := B.chamberChart_mem (B.actCh g D)
  have hι₂_inj : Function.Injective ι₂ := B.chart_injective hι₂
  obtain ⟨hconv_ov, w, hwW, hw_eq⟩ := B.hA.2.2.2.2.2.1 ι₁ hι₁ ι₂ hι₂
  -- Every `v ∈ V₀` satisfies `ι₁ v ∈ V ⊆ (B.actCh g D).1 = ι₂ '' ΔSet B ⊆ Set.range ι₂`!
  have hV₀_in_ov : ∀ v ∈ V₀, v ∈ ι₁ ⁻¹' Set.range ι₂ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
    have hv_in : ι₁ (u_of q).1 ∈ (B.actCh g D).1 := by
      rw [hu_of q]
      induction q using Quotient.inductionOn with
      | h h =>
        change boundaryAct hcat hiso o h x₀ ∈ boundaryEquiv hcat hiso o g '' D.1
        refine ⟨boundaryAct hcat hiso o (g⁻¹ * h) x₀, horb_in_D (g⁻¹ * h), ?_⟩
        simp [boundaryEquiv, ← boundaryAct_mul]
    rw [B.chamberChart_image (B.actCh g D)] at hv_in
    rcases hv_in with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  have hc₀_ov : c₀ ∈ ι₁ ⁻¹' Set.range ι₂ := hc₀_conv _ hconv_ov hV₀_in_ov
  have hw_c₀ : ι₂ (applyOrth w c₀) = ι₁ c₀ := hw_eq c₀ hc₀_ov
  -- Define `W₀ = V₀.image (applyOrth w)`.
  let W₀ : Finset (SphereVec B.d) := V₀.image (applyOrth w)
  have hW₀_ne : W₀.Nonempty := hV₀_ne.image _
  have hW₀_nn : ∀ u ∈ W₀, ∀ v ∈ W₀, 0 ≤ inner ℝ u.1 v.1 := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
    simpa [applyOrth, w.inner_map_map] using hV₀_nn u' hu' v' hv'
  obtain ⟨_, c₁, hc₁_eq, _, _, hc₁_uniq⟩ := spherical_barycenter_spec W₀ hW₀_ne hW₀_nn
  have hw_inj : Function.Injective (applyOrth w) := fun a b hab => by
    apply Subtype.ext
    exact w.injective (congrArg Subtype.val hab)
  have hSW_eq : ∑ v ∈ W₀, v.1 = w (∑ v ∈ V₀, v.1) := by
    rw [Finset.sum_image (fun a _ b _ h => hw_inj h), map_sum]
    rfl
  have hnorm_SW : ‖∑ v ∈ W₀, v.1‖ = ‖∑ v ∈ V₀, v.1‖ := by
    rw [hSW_eq, w.norm_map]
  have hc₁_is_wc₀ : c₁ = applyOrth w c₀ := by
    apply Subtype.ext
    rw [hc₁_eq, hnorm_SW, hSW_eq]
    change ‖∑ v ∈ V₀, v.1‖⁻¹ • w (∑ v ∈ V₀, v.1) = w c₀.1
    rw [hc₀_eq, map_smul]
  have hψ_compat : ∀ u : ΔSet B, boundaryAct hcat hiso o g (ι₁ u.1) = ι₂ (B.deltaEquiv g u).1 := by
    intro u
    have h1 : ι₁ u.1 = B.chamberPt D u := rfl
    have h2 : ι₂ (B.deltaEquiv g u).1 = B.chamberPt (B.actCh g D) (B.deltaEquiv g u) := rfl
    rw [h1, h2, B.chamberPt_actCh g D u]
  let map_g : SphereVec B.d → SphereVec B.d := fun v =>
    if hv : v ∈ ΔSet B then (B.deltaEquiv g ⟨v, hv⟩).1 else v
  have hmap_g_mem : ∀ v ∈ V₀, map_g v ∈ W₀ := by
    intro v hv
    have hvΔ : v ∈ ΔSet B := hV₀_Δ v hv
    have h1 : map_g v = (B.deltaEquiv g ⟨v, hvΔ⟩).1 := by simp only [map_g, hvΔ, ↓reduceDIte]
    rw [h1]
    rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
    have hex_q' : ∃ q' : G ⧸ B.G0, orbMap q' = boundaryAct hcat hiso o g (orbMap q) := by
      induction q using Quotient.inductionOn with
      | h h =>
        refine ⟨QuotientGroup.mk (g * h), ?_⟩
        change boundaryAct hcat hiso o (g * h) x₀ = boundaryAct hcat hiso o g (boundaryAct hcat hiso o h x₀)
        exact boundaryAct_mul hcat hiso o g h x₀
    rcases hex_q' with ⟨q', hq'⟩
    have hv'_mem : (u_of q').1 ∈ V₀ := Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩
    have hEq2 : ι₂ (B.deltaEquiv g ⟨(u_of q).1, hvΔ⟩).1 = ι₂ (applyOrth w (u_of q').1) := by
      rw [← hψ_compat ⟨(u_of q).1, hvΔ⟩, hu_of q, ← hq', ← hu_of q', hw_eq _ (hV₀_in_ov _ hv'_mem)]
    rw [hι₂_inj hEq2]
    exact Finset.mem_image.mpr ⟨(u_of q').1, hv'_mem, rfl⟩
  have hmap_g_inj : Set.InjOn map_g (V₀ : Set (SphereVec B.d)) := by
    intro a ha b hb hab
    have haΔ : a ∈ ΔSet B := hV₀_Δ a ha
    have hbΔ : b ∈ ΔSet B := hV₀_Δ b hb
    simp only [map_g, haΔ, hbΔ, ↓reduceDIte] at hab
    have hsub : (⟨a, haΔ⟩ : ΔSet B) = ⟨b, hbΔ⟩ := (B.deltaEquiv g).injective (Subtype.ext hab)
    exact congrArg Subtype.val hsub
  have hmap_g_img : V₀.image map_g = W₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact hmap_g_mem v hv
    · rw [Finset.card_image_of_injOn hmap_g_inj, Finset.card_image_of_injOn hw_inj.injOn]
  have hsum_eq : ∑ v ∈ W₀, Real.cos (sphereDist (B.deltaEquiv g ⟨c₀, hc₀_Δ⟩).1 v) =
      ‖∑ v ∈ W₀, v.1‖ := by
    rw [hnorm_SW, ← hmap_g_img, Finset.sum_image hmap_g_inj]
    have hterm : ∀ v ∈ V₀,
        Real.cos (sphereDist (B.deltaEquiv g ⟨c₀, hc₀_Δ⟩).1 (map_g v)) =
        Real.cos (sphereDist c₀ v) := by
      intro v hv
      have hvΔ : v ∈ ΔSet B := hV₀_Δ v hv
      simp only [map_g, hvΔ, ↓reduceDIte]
      rw [(B.deltaEquiv_spec g).1 ⟨c₀, hc₀_Δ⟩ ⟨v, hvΔ⟩]
    rw [Finset.sum_congr rfl hterm]
    have hmax_c0 : ∑ v ∈ V₀, Real.cos (sphereDist c₀ v) = ‖∑ v ∈ V₀, v.1‖ := by
      simp_rw [cos_sphereDist, ← inner_sum]
      rw [hc₀_eq, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hS_pos.ne']
    exact hmax_c0
  have hψc₀_eq : (B.deltaEquiv g ⟨c₀, hc₀_Δ⟩).1 = applyOrth w c₀ := by
    rw [← hc₁_is_wc₀]
    exact hc₁_uniq (B.deltaEquiv g ⟨c₀, hc₀_Δ⟩).1 hsum_eq
  rw [hψ_compat ⟨c₀, hc₀_Δ⟩, hψc₀_eq, hw_c₀]

/-- **Proposition 3.5:** If the unique minimal set `M` contains no pair of opposite chambers,
then `G` fixes a point of `∂X`. -/
theorem proposition_3_5_fixed_point {w₀ : B.W}
    (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀)
    {M : Set (ChType B)} (hM_ne : M.Nonempty) (hM_cl : @IsClosed (ChType B) B.chTop M)
    (hM_inv : ∀ g : B.G0, ∀ C ∈ M, B.actCh g.1 C ∈ M)
    (hM_min : ∀ K : Set (ChType B), K ⊆ M → K.Nonempty → @IsClosed (ChType B) B.chTop K →
      (∀ g : B.G0, ∀ C ∈ K, B.actCh g.1 C ∈ K) → K = M)
    (hG_inv : ∀ g : G, ∀ C ∈ M, B.actCh g C ∈ M)
    (hlead_all : ∀ D ∈ M, ∀ C : ChType B, ∃ g : ℕ → B.G0, B.Leads g D C)
    (hno_opp : ∀ D ∈ M, ∀ E ∈ M, B.δ D E ≠ w₀) :
    FixesBoundaryPoint G o := by
  classical
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
  have : Finite B.W := B.finite_W
  let _ : Fintype B.W := Fintype.ofFinite B.W
  have : Nonempty (ChType B) := B.nonempty_Ch
  have : CompactSpace (ChType B) := B.ch_compactSpace
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  let Lens : Finset ℕ := (Finset.univ.filter fun w : B.W =>
    ∃ D ∈ M, ∃ E ∈ M, B.δ D E = w).image B.cs.length
  obtain ⟨D₀, hD₀⟩ := hM_ne
  have hLens_ne : Lens.Nonempty := ⟨0, Finset.mem_image.mpr ⟨1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, D₀, hD₀, D₀, hD₀, dist_self B.cs B.δ D₀⟩,
    B.cs.length_one⟩⟩
  obtain ⟨L, hL_mem, hL_max⟩ := Lens.exists_max_image id hLens_ne
  have hL_le : ∀ D ∈ M, ∀ E ∈ M, B.cs.length (B.δ D E) ≤ L := fun D hD E hE =>
    hL_max (B.cs.length (B.δ D E)) (Finset.mem_image.mpr ⟨B.δ D E,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, D, hD, E, hE, rfl⟩, rfl⟩)
  obtain ⟨w_ex, hw_ex_filt, hw_ex_len⟩ := Finset.mem_image.mp hL_mem
  obtain ⟨D_ex, hD_ex, E_ex, hE_ex, hδ_ex⟩ := (Finset.mem_filter.mp hw_ex_filt).2
  have hL_lt : L < B.cs.length w₀ := by
    have hle : L ≤ B.cs.length w₀ := hw_ex_len ▸ hw₀ w_ex
    refine lt_of_le_of_ne hle fun heq => ?_
    have hadd := length_add_inv_mul_longest B.cs B.δ B.isThickWeylBuilding hw₀ w_ex
    have hzero : B.cs.length (w_ex⁻¹ * w₀) = 0 := by omega
    have hw_eq : w_ex = w₀ := inv_mul_eq_one.mp (B.cs.length_eq_zero_iff.mp hzero)
    exact hno_opp D_ex hD_ex E_ex hE_ex (hδ_ex.trans hw_eq)
  by_cases hL0 : L = 0
  · have hJ_ne : (∅ : Set (Fin B.d)) ≠ Set.univ := by
      have hd : 1 ≤ B.d := B.hA.1
      intro hEq
      have hmem : (⟨0, hd⟩ : Fin B.d) ∈ (∅ : Set (Fin B.d)) := hEq.symm ▸ Set.mem_univ _
      exact hmem
    refine B.fixed_point_of_subset_proper_residue hG_inv hD₀ hJ_ne fun E hE => ?_
    have hlen0 : B.cs.length (B.δ D₀ E) = 0 := by have := hL_le D₀ hD₀ E hE; omega
    rw [B.cs.length_eq_zero_iff.mp hlen0]
    exact Subgroup.one_mem _
  -- **Step 1:** For every `D ∈ M`, there is `E ∈ M` with `ℓ(δ D E) = L`.
  have hStep1 : ∀ D ∈ M, ∃ E ∈ M, B.cs.length (B.δ D E) = L := by
    let Bad : Set (ChType B) := {D ∈ M | ∀ E ∈ M, B.cs.length (B.δ D E) ≤ L - 1}
    have hBad_sub : Bad ⊆ M := fun _ h => h.1
    have hBad_inv : ∀ g : B.G0, ∀ D ∈ Bad, B.actCh g.1 D ∈ Bad := by
      intro g D ⟨hDM, hDle⟩
      refine ⟨hM_inv g D hDM, fun E hEM => ?_⟩
      have hginvE : B.actCh g.1⁻¹ E ∈ M := hM_inv g⁻¹ E hEM
      have hδeq : B.δ (B.actCh g.1 D) E = B.δ D (B.actCh g.1⁻¹ E) := by
        have h := B.G0_actCh_preserves_delta g D (B.actCh g.1⁻¹ E)
        simpa [← B.actCh_mul, mul_inv_cancel, B.actCh_one] using h
      rw [hδeq]; exact hDle _ hginvE
    have hBad_cl : IsClosed Bad := by
      have hWords_fin : {ω : List (Fin B.d) | ω.length ≤ L - 1}.Finite := by
        let f : {ω : List (Fin B.d) // ω.length ≤ L - 1} → Σ k : Fin L, Fin k.1 → Fin B.d :=
          fun ⟨ω, hlen⟩ => ⟨⟨ω.length, by omega⟩, fun i => ω[i.1]⟩
        have hf_inj : Function.Injective f := by
          rintro ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ hEq
          apply Subtype.ext
          have hlen_eq : ω₁.length = ω₂.length := Fin.mk.inj (congrArg Sigma.fst hEq)
          refine List.ext_getElem hlen_eq fun i hi₁ hi₂ => ?_
          have hval := congrArg (fun x : Σ k : Fin L, Fin k.1 → Fin B.d =>
            if h : i < x.1.1 then some (x.2 ⟨i, h⟩) else none) hEq
          simp only [f, hi₁, hi₂, ↓reduceDIte] at hval
          exact Option.some.inj hval
        exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
      have hEq : Bad = M ∩ ⋂ (E : ChType B), ⋂ (_ : E ∈ M),
          ⋃ ω ∈ {ω : List (Fin B.d) | ω.length ≤ L - 1},
            {D : ChType B | IsGallery B.cs B.δ ω D E} := by
        ext D
        simp only [Bad, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
        refine ⟨fun ⟨hDM, hDle⟩ => ⟨hDM, fun E hE => ?_⟩, fun ⟨hDM, hDgal⟩ => ⟨hDM, fun E hE => ?_⟩⟩
        · obtain ⟨ω, hred, hω⟩ := B.cs.exists_isReduced (B.δ D E)
          refine ⟨ω, by rw [← hred.eq, ← hω]; exact hDle E hE, ?_⟩
          exact isStrictGallery_to_isGalleryChain
            (exists_isStrictGallery_of_isReduced B.cs B.δ hred hω)
        · rcases hDgal E hE with ⟨ω, hlen, hgal⟩
          exact (length_dist_le_of_isGallery B.cs B.δ hgal).trans hlen
      rw [hEq]
      refine hM_cl.inter (isClosed_iInter fun E => isClosed_iInter fun _ => ?_)
      refine hWords_fin.isClosed_biUnion fun ω _ => ?_
      exact (B.lemma_3_1_3 ω).preimage (continuous_id.prodMk continuous_const)
    have hBad_empty : Bad = ∅ := by
      by_contra hne
      have hEq := hM_min Bad hBad_sub (Set.nonempty_iff_ne_empty.mpr hne) hBad_cl hBad_inv
      have hD_in : D_ex ∈ Bad := hEq.symm ▸ hD_ex
      have hle := hD_in.2 E_ex hE_ex
      rw [hδ_ex, hw_ex_len] at hle
      omega
    intro D hD
    by_contra hno
    push Not at hno
    have hD_bad : D ∈ Bad := ⟨hD, fun E hE => by
      have h1 := hL_le D hD E hE
      have h2 := hno E hE
      omega⟩
    rw [hBad_empty] at hD_bad
    exact hD_bad
  -- **Step 2:** If `D, E ∈ M` and `w = δ D E` has length `L`, then `S_w(D) ⊆ M`.
  have hStep2 : ∀ D ∈ M, ∀ E ∈ M, B.cs.length (B.δ D E) = L →
      ∀ F : ChType B, B.δ D F = B.δ D E → F ∈ M := by
    intro D hD E hE hw_len F hDF
    let w := B.δ D E
    let v := w⁻¹ * w₀
    have hv_add : B.cs.length w + B.cs.length v = B.cs.length w₀ :=
      length_add_inv_mul_longest B.cs B.δ B.isThickWeylBuilding hw₀ w
    have hwv_eq : w * v = w₀ := by simp [v]
    have hlen_add : B.cs.length (w * v) = B.cs.length w + B.cs.length v := by
      rw [hwv_eq, hv_add]
    obtain ⟨C, hFC⟩ := exists_chamber_with_dist B.cs B.δ F v
    obtain ⟨D', hED'⟩ := exists_chamber_with_dist B.cs B.δ E v
    have hDC : B.δ D C = w₀ := by
      have := dist_mul_of_length_add B.cs B.δ (x := D) (y := F) (z := C)
        (by rw [hDF, hFC]; exact hlen_add)
      rw [this, hDF, hFC, hwv_eq]
    have hDD' : B.δ D D' = w₀ := by
      have := dist_mul_of_length_add B.cs B.δ (x := D) (y := E) (z := D')
        (by rw [hED']; exact hlen_add)
      rw [this, hED', hwv_eq]
    have hD'D : B.δ D' D = w₀ := by rw [dist_symm B.cs B.δ D D', hDD', B.longest_inv_eq hw₀]
    obtain ⟨g, hlead⟩ := hlead_all D hD C
    have hgD' : Tendsto (fun n => B.actCh (g n).1 D') atTop (nhds C) :=
      B.lemma_3_3_1a hw₀ hlead (tendsto_const_nhds (x := D')) hD'D
    obtain ⟨E', hE'M, φ, hφ_mono, hφ_lim⟩ := hM_cl.isCompact.tendsto_subseq
      (x := fun n => B.actCh (g n).1 E) (fun n => hM_inv (g n) E hE)
    obtain ⟨ω_v, hred_v, hv_eq⟩ := B.cs.exists_isReduced v
    have hgal_n : ∀ n, IsGallery B.cs B.δ ω_v (B.actCh (g (φ n)).1 E) (B.actCh (g (φ n)).1 D') := by
      intro n
      have hdist_n : B.δ (B.actCh (g (φ n)).1 E) (B.actCh (g (φ n)).1 D') = B.cs.wordProd ω_v := by
        rw [B.G0_actCh_preserves_delta, hED', hv_eq]
      exact isStrictGallery_to_isGalleryChain
        (exists_isStrictGallery_of_isReduced B.cs B.δ hred_v hdist_n)
    have hgal_E'C : IsGallery B.cs B.δ ω_v E' C :=
      (B.lemma_3_1_3 ω_v).mem_of_tendsto
        (hφ_lim.prodMk_nhds (hgD'.comp hφ_mono.tendsto_atTop)) (Eventually.of_forall hgal_n)
    have hlen_E'C : B.cs.length (B.δ E' C) ≤ B.cs.length v := by
      have := length_dist_le_of_isGallery B.cs B.δ hgal_E'C
      rwa [hv_eq, hred_v.eq]
    have hlen_DE' : B.cs.length (B.δ D E') ≤ L := hL_le D hD E' hE'M
    have htri := length_dist_triangle B.cs B.δ D E' C
    rw [hDC] at htri
    have hlen_E'C_eq : B.cs.length (B.δ E' C) = ω_v.length := by
      have h1 : B.cs.length v = ω_v.length := by rw [hv_eq, hred_v.eq]
      have hwL : B.cs.length w = L := hw_len
      omega
    have hE'C_eq : B.δ E' C = v := by
      rw [dist_eq_wordProd_of_isGallery_of_length_eq B.cs B.δ hgal_E'C hlen_E'C_eq, ← hv_eq]
    have hDE'_eq : B.δ D E' = w := by
      obtain ⟨ω₁, hred₁, h₁⟩ := B.cs.exists_isReduced (B.δ D E')
      have hg₁ := exists_isStrictGallery_of_isReduced B.cs B.δ hred₁ h₁
      have hg₂ := exists_isStrictGallery_of_isReduced B.cs B.δ hred_v (hE'C_eq.trans hv_eq)
      have hgal_cat : IsGallery B.cs B.δ (ω₁ ++ ω_v) D C :=
        isStrictGallery_to_isGalleryChain (isStrictGallery_append hg₁ hg₂)
      have hlen_cat : B.cs.length (B.δ D C) = (ω₁ ++ ω_v).length := by
        have hwL : B.cs.length w = L := hw_len
        have hv1 : B.cs.length v = ω_v.length := by rw [hv_eq, hred_v.eq]
        rw [hDC, List.length_append, ← hred₁.eq, ← h₁, ← hred_v.eq, ← hv_eq]
        omega
      have hprod_cat := dist_eq_wordProd_of_isGallery_of_length_eq B.cs B.δ hgal_cat hlen_cat
      rw [hDC, B.cs.wordProd_append, ← h₁, ← hv_eq] at hprod_cat
      have hcancel := congrArg (· * v⁻¹) hprod_cat.symm
      rw [mul_assoc, mul_inv_cancel, mul_one, ← hwv_eq, mul_assoc, mul_inv_cancel, mul_one] at hcancel
      exact hcancel
    have hEF : E' = F := eq_of_dist_split B.cs B.δ hlen_add hDF hFC hDE'_eq hE'C_eq
    exact hEF ▸ hE'M
  -- **Step 3:** `w = w_J` for some `J ≠ Set.univ`.
  let D := D_ex
  have hDM : D ∈ M := hD_ex
  let w := B.δ D E_ex
  have hw_len : B.cs.length w = L := by change B.cs.length (B.δ D_ex E_ex) = L; rw [hδ_ex, hw_ex_len]
  have hSw_sub : ∀ F : ChType B, B.δ D F = w → F ∈ M := hStep2 D hDM E_ex hE_ex hw_len
  obtain ⟨E', hE'M, hw'_len⟩ := hStep1 E_ex hE_ex
  let w' := B.δ E_ex E'
  have hSw'_sub : ∀ H : ChType B, B.δ E_ex H = w' → H ∈ M := hStep2 E_ex hE_ex E' hE'M hw'_len
  obtain ⟨ω', hred', hw'_eq⟩ := B.cs.exists_isReduced w'
  have hbuild_gal : ∀ (ω : List (Fin B.d)) (F₀ : ChType B),
      B.cs.IsReduced ω →
      ∃ F_end : ChType B, B.δ F₀ F_end = B.cs.wordProd ω ∧
        B.cs.length (B.δ D F₀) ≤ B.cs.length (B.δ D F_end) ∧
        (B.cs.length (B.δ D F_end) = B.cs.length (B.δ D F₀) →
          B.δ D F_end = B.δ D F₀ ∧ ∀ i ∈ ω, B.cs.IsRightDescent (B.δ D F₀) i) := by
    intro ω
    induction ω with
    | nil =>
      intro F₀ _
      exact ⟨F₀, by simp [dist_self B.cs B.δ F₀], le_rfl, fun _ => ⟨rfl, by simp⟩⟩
    | cons i tail ih =>
      intro F₀ hred
      have hred_tail : B.cs.IsReduced tail := by simpa using hred.drop 1
      by_cases hdesc : B.cs.IsRightDescent (B.δ D F₀) i
      · obtain ⟨F₁, _, hF01, hDF1⟩ := exists_strictAdj_same_dist_of_isRightDescent B.cs B.δ
          B.isThickWeylBuilding hdesc
        obtain ⟨F_end, hF1_end, hle_end, heq_end⟩ := ih F₁ hred_tail
        have hnotL : ¬ B.cs.IsLeftDescent (B.δ F₁ F_end) i := by
          rw [hF1_end, B.cs.not_isLeftDescent_iff, ← B.cs.wordProd_cons, hred.eq, hred_tail.eq,
            List.length_cons]
        have hF0_end : B.δ F₀ F_end = B.cs.wordProd (i :: tail) := by
          rw [dist_step_left_of_not_isLeftDescent B.cs B.δ hnotL hF01, hF1_end, B.cs.wordProd_cons]
        refine ⟨F_end, hF0_end, by rwa [← hDF1], fun heq => ?_⟩
        rw [← hDF1] at heq
        obtain ⟨hDeq, hdesc_tail⟩ := heq_end heq
        refine ⟨hDeq.trans hDF1, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hdesc
        · rw [← hDF1]; exact hdesc_tail j hj'
      · obtain ⟨F₁, hF01, hDF1⟩ := IsWeylBuilding.exists_step_right (cs := B.cs) (δ := B.δ) D F₀ i
        obtain ⟨F_end, hF1_end, hle_end, _⟩ := ih F₁ hred_tail
        have hnotL : ¬ B.cs.IsLeftDescent (B.δ F₁ F_end) i := by
          rw [hF1_end, B.cs.not_isLeftDescent_iff, ← B.cs.wordProd_cons, hred.eq, hred_tail.eq,
            List.length_cons]
        have hF0_end : B.δ F₀ F_end = B.cs.wordProd (i :: tail) := by
          rw [dist_step_left_of_not_isLeftDescent B.cs B.δ hnotL hF01, hF1_end, B.cs.wordProd_cons]
        have hinc : B.cs.length (B.δ D F₁) = B.cs.length (B.δ D F₀) + 1 := by
          rw [hDF1]; exact B.cs.not_isRightDescent_iff.mp hdesc
        exact ⟨F_end, hF0_end, by omega, fun heq => by omega⟩
  obtain ⟨F_L, hFL_dist, hFL_ge, hFL_eq⟩ := hbuild_gal ω' E_ex hred'
  have hFL_M : F_L ∈ M := hSw'_sub F_L (hFL_dist.trans hw'_eq.symm)
  have hFL_le : B.cs.length (B.δ D F_L) ≤ L := hL_le D hDM F_L hFL_M
  have hFL_len_eq : B.cs.length (B.δ D F_L) = B.cs.length (B.δ D E_ex) := by
    have hwL : B.cs.length (B.δ D E_ex) = L := hw_len
    omega
  obtain ⟨_, hall_desc⟩ := hFL_eq hFL_len_eq
  let J : Set (Fin B.d) := {i | i ∈ ω'}
  obtain ⟨wJ, ⟨hwJ_in, hwJ_desc⟩, _⟩ := existsUnique_longest_in_parabolic B.cs B.δ B.isThickWeylBuilding J
  obtain ⟨u, hu_eq, hu_len⟩ := coset_decomp_of_all_rightDescent_in_J B.cs B.δ B.isThickWeylBuilding
    hall_desc hwJ_in hwJ_desc
  have hw'_in_J : w' ∈ parabolic B.cs J := by
    rw [hw'_eq]; exact wordProd_mem_parabolic B.cs fun i hi => hi
  have hwJ_ge_w' : B.cs.length w' ≤ B.cs.length wJ := by
    have := length_le_longest_in_parabolic B.cs B.δ B.isThickWeylBuilding hwJ_in hwJ_desc hw'_in_J
    omega
  have hu_len0 : B.cs.length u = 0 := by
    have hwL : B.cs.length (B.δ D E_ex) = L := hw_len
    have hw'L : B.cs.length w' = L := hw'_len
    omega
  have hu1 : u = 1 := B.cs.length_eq_zero_iff.mp hu_len0
  have hw_eq_wJ : w = wJ := by simpa [hu1] using hu_eq
  have hJ_ne : J ≠ Set.univ := by
    intro hJ_univ
    have hwJ_max : ∀ x : B.W, B.cs.length x ≤ B.cs.length wJ := by
      intro x
      have h := length_le_longest_in_parabolic B.cs B.δ B.isThickWeylBuilding hwJ_in hwJ_desc
        (by rw [hJ_univ]; exact mem_parabolic_univ B.cs x)
      omega
    have := hwJ_max w₀
    omega
  -- **Step 4:** `M` is contained in the `J`-residue `R = {E | δ D E ∈ W_J}`.
  have hM_in_R : ∀ E₁ ∈ M, B.δ D E₁ ∈ parabolic B.cs J := by
    intro E₁ hE₁M
    obtain ⟨P, hDP, hgate⟩ := exists_residue_gate B.cs B.δ B.isThickWeylBuilding J D E₁
    obtain ⟨F, hDF, hPF⟩ := exists_common_residue_opposite B.cs B.δ B.isThickWeylBuilding
      hwJ_in hwJ_desc hDP
    have hFM : F ∈ M := hSw_sub F (hDF.trans hw_eq_wJ.symm)
    have hlen_E₁F : B.cs.length (B.δ E₁ F) ≤ L := hL_le E₁ hE₁M F hFM
    have hadd := hgate F (hDF.symm ▸ hwJ_in)
    rw [hPF, ← hw_eq_wJ, hw_len] at hadd
    have hlen_E₁P0 : B.cs.length (B.δ E₁ P) = 0 := by omega
    have hE₁P : E₁ = P := eq_of_dist_eq_one B.cs B.δ (B.cs.length_eq_zero_iff.mp hlen_E₁P0)
    rwa [hE₁P]
  -- **Step 5:** Conclude `FixesBoundaryPoint G o` via the spherical barycenter.
  exact B.fixed_point_of_subset_proper_residue hG_inv hDM hJ_ne hM_in_R

/-- **Lemma 3.6:** Suppose `M` contains a pair of opposite chambers. Then for every `r : ℕ`
and `C : Fin r → Ch`, there exists `E ∈ M` opposite to each `C j`. -/
theorem lemma_3_6_generic_opposite (hlim : HasFullLimitSet G o) {w₀ : B.W}
    (hw₀ : ∀ w : B.W, B.cs.length w ≤ B.cs.length w₀)
    {M : Set (ChType B)} (hM_inv : ∀ g : B.G0, ∀ C ∈ M, B.actCh g.1 C ∈ M)
    (hM_min : ∀ K : Set (ChType B), K ⊆ M → K.Nonempty → @IsClosed (ChType B) B.chTop K →
      (∀ g : B.G0, ∀ C ∈ K, B.actCh g.1 C ∈ K) → K = M)
    (hM_cl : @IsClosed (ChType B) B.chTop M)
    (hopp_M : ∃ D ∈ M, ∃ E ∈ M, B.δ D E = w₀) :
    ∀ (r : ℕ) (C : Fin r → ChType B), ∃ E ∈ M, ∀ j : Fin r, B.δ (C j) E = w₀ := by
  let _ : TopologicalSpace (ChType B) := B.chTop
  have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
  have : Finite B.W := B.finite_W
  have : Nonempty (ChType B) := B.nonempty_Ch
  have : CompactSpace (ChType B) := B.ch_compactSpace
  have : FirstCountableTopology (ChType B) := B.ch_firstCountable
  have hr1 : ∀ C : ChType B, ∃ E ∈ M, B.δ C E = w₀ := by
    let Bad : Set (ChType B) := {C : ChType B | ∀ E ∈ M, B.δ C E ≠ w₀}
    have hBad_inv : ∀ g : B.G0, ∀ C ∈ Bad, B.actCh g.1 C ∈ Bad := by
      intro g C hC E hEM heq
      have hginvE : B.actCh g.1⁻¹ E ∈ M := hM_inv g⁻¹ E hEM
      have h1 : B.δ C (B.actCh g.1⁻¹ E) = w₀ := by
        have := B.G0_actCh_preserves_delta g C (B.actCh g.1⁻¹ E)
        simpa [← B.actCh_mul, mul_inv_cancel, B.actCh_one, heq] using this.symm
      exact hC _ hginvE h1
    have hBad_cl : IsClosed Bad := by
      have hEq : Bad = ⋂ (E : ChType B), ⋂ (_ : E ∈ M), {C : ChType B | B.δ C E ≠ w₀} := by
        ext C; simp [Bad]
      rw [hEq]
      refine isClosed_iInter fun E => isClosed_iInter fun _ => ?_
      exact (B.lemma_3_1_4 hw₀).isClosed_compl.preimage (continuous_id.prodMk continuous_const)
    intro C
    by_contra hno
    push Not at hno
    obtain ⟨D₁, hD₁M, E₁, hE₁M, hD₁E₁⟩ := hopp_M
    obtain ⟨D, hD₁D, hCD⟩ := exists_common_opposite B.cs B.δ B.isThickWeylBuilding hw₀ D₁ C
    obtain ⟨C', g, hlead⟩ := B.lemma_3_3_2a hlim hw₀ D
    have h1 := B.lemma_3_3_1a hw₀ hlead (tendsto_const_nhds (x := D₁)) hD₁D
    have h2 := B.lemma_3_3_1a hw₀ hlead (tendsto_const_nhds (x := C)) hCD
    have hC'M : C' ∈ M := hM_cl.mem_of_tendsto h1 (Eventually.of_forall fun n => hM_inv (g n) D₁ hD₁M)
    have hC'B : C' ∈ Bad := hBad_cl.mem_of_tendsto h2 (Eventually.of_forall fun n => hBad_inv (g n) C hno)
    have hinter : M ∩ Bad = M := hM_min (M ∩ Bad) Set.inter_subset_left ⟨C', hC'M, hC'B⟩
      (hM_cl.inter hBad_cl) fun k E ⟨h1, h2⟩ => ⟨hM_inv k E h1, hBad_inv k E h2⟩
    have hD₁_bad : D₁ ∈ Bad := (hinter.symm ▸ hD₁M).2
    exact hD₁_bad E₁ hE₁M hD₁E₁
  intro r C
  cases r with
  | zero =>
    obtain ⟨D, hDM, _⟩ := hopp_M
    exact ⟨D, hDM, fun j => j.elim0⟩
  | succ r' =>
    let Q : Set (Fin (r' + 1) → ChType B) :=
      {T | ∀ E ∈ M, ∃ j : Fin (r' + 1), B.δ (T j) E ≠ w₀}
    have hQ_inv : ∀ g : B.G0, ∀ T ∈ Q, (fun j => B.actCh g.1 (T j)) ∈ Q := by
      intro g T hT E hEM
      obtain ⟨j, hj⟩ := hT (B.actCh g.1⁻¹ E) (hM_inv g⁻¹ E hEM)
      refine ⟨j, fun heq => hj ?_⟩
      have := B.G0_actCh_preserves_delta g (T j) (B.actCh g.1⁻¹ E)
      simpa [← B.actCh_mul, mul_inv_cancel, B.actCh_one, heq] using this.symm
    have hQ_cl : IsClosed Q := by
      have hEq : Q = ⋂ (E : ChType B), ⋂ (_ : E ∈ M),
          ⋃ j : Fin (r' + 1), {T : Fin (r' + 1) → ChType B | B.δ (T j) E ≠ w₀} := by
        ext T; simp [Q]
      rw [hEq]
      refine isClosed_iInter fun E => isClosed_iInter fun _ => ?_
      refine isClosed_iUnion_of_finite fun j => ?_
      have h1 : IsClosed {C : ChType B | B.δ C E ≠ w₀} :=
        (B.lemma_3_1_4 hw₀).isClosed_compl.preimage (continuous_id.prodMk continuous_const)
      have hcont_j : Continuous (fun T : Fin (r' + 1) → ChType B => T j) := continuous_apply j
      exact h1.preimage hcont_j
    have hcollapse : ∀ (k : ℕ) (hk : k ≤ r'), Q.Nonempty →
        ∃ T ∈ Q, ∃ C₀ : ChType B, ∀ j : Fin (r' + 1), j.1 ≤ k → T j = C₀ := by
      intro k
      induction k with
      | zero =>
        intro _ ⟨T, hTQ⟩
        exact ⟨T, hTQ, T ⟨0, Nat.zero_lt_succ _⟩, fun j hj => by
          have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
          rw [this]⟩
      | succ k' ih =>
        intro hk hQne
        obtain ⟨T, hTQ, C₀, hC₀⟩ := ih (Nat.le_of_succ_le hk) hQne
        let jnext : Fin (r' + 1) := ⟨k' + 1, Nat.lt_succ_of_le hk⟩
        obtain ⟨D, hC₀D, hnextD⟩ := exists_common_opposite B.cs B.δ B.isThickWeylBuilding hw₀ C₀ (T jnext)
        obtain ⟨C', g, hlead⟩ := B.lemma_3_3_2a hlim hw₀ D
        obtain ⟨T', -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq
          (x := fun n => (fun j => B.actCh (g n).1 (T j))) (fun _ => Set.mem_univ _)
        have hT'Q : T' ∈ Q := hQ_cl.mem_of_tendsto hφ_lim
          (Eventually.of_forall fun n => hQ_inv (g (φ n)) T hTQ)
        have hT'_eq : ∀ j : Fin (r' + 1), j.1 ≤ k' + 1 → T' j = C' := by
          intro j hj
          have hlim_j : Tendsto (fun n => B.actCh (g (φ n)).1 (T j)) atTop (nhds (T' j)) :=
            (tendsto_pi_nhds.mp hφ_lim) j
          have hTj_opp : B.δ (T j) D = w₀ := by
            rcases Nat.lt_or_eq_of_le hj with hlt | heq
            · rw [hC₀ j (Nat.le_of_lt_succ hlt)]; exact hC₀D
            · have : j = jnext := Fin.ext heq; rw [this]; exact hnextD
          have hlim_C' : Tendsto (fun n => B.actCh (g (φ n)).1 (T j)) atTop (nhds C') :=
            (B.lemma_3_3_1a hw₀ hlead (tendsto_const_nhds (x := T j)) hTj_opp).comp
              hφ_mono.tendsto_atTop
          have : T2Space (ChType B) := B.ch_t2Space
          exact tendsto_nhds_unique hlim_j hlim_C'
        exact ⟨T', hT'Q, C', hT'_eq⟩
    by_contra hno
    push Not at hno
    obtain ⟨T, hTQ, C₀, hC₀⟩ := hcollapse r' le_rfl ⟨C, hno⟩
    obtain ⟨E, hEM, hC₀E⟩ := hr1 C₀
    obtain ⟨j, hj⟩ := hTQ E hEM
    rw [hC₀ j (Nat.le_of_lt_succ j.2)] at hj
    exact hj hC₀E

/-- **Theorem 1.5 (main proof):** Let `X` be a proper CAT(0) space with base point `o` whose Tits
boundary `(∂X, ∠_T)` is a thick spherical building, and let `G` act by isometries on `X` with
full limit set `∂X`. Then `G` fixes a point of `∂X` or contains a nonabelian free subgroup. -/
theorem theorem_1_5_from_data (B : BuildingData hcat hiso o) (hlim : HasFullLimitSet G o) :
    FixesBoundaryPoint G o ∨ ContainsFreeSubgroup2 G := by
  by_cases hfix : FixesBoundaryPoint G o
  · exact Or.inl hfix
  · right
    let _ : TopologicalSpace (ChType B) := B.chTop
    have : IsWeylBuilding B.cs B.δ := B.isWeylBuilding
    have : Finite B.W := B.finite_W
    have : Nonempty (ChType B) := B.nonempty_Ch
    have : CompactSpace (ChType B) := B.ch_compactSpace
    have : FirstCountableTopology (ChType B) := B.ch_firstCountable
    have : T2Space (ChType B) := B.ch_t2Space
    obtain ⟨w₀, hw₀, _⟩ := existsUnique_longest B.cs B.δ B.isThickWeylBuilding
    obtain ⟨M, hM_ne, hM_cl, hM_inv, hM_min, hG_inv, hlead_all⟩ :=
      B.lemma_3_4_minimal_set hlim hw₀
    have hopp_M : ∃ D ∈ M, ∃ E ∈ M, B.δ D E = w₀ := by
      by_contra hno
      push Not at hno
      exact hfix (B.proposition_3_5_fixed_point hw₀ hM_ne hM_cl hM_inv hM_min hG_inv hlead_all hno)
    have hgen := B.lemma_3_6_generic_opposite hlim hw₀ hM_inv hM_min hM_cl hopp_M
    obtain ⟨D, hDM⟩ := hM_ne
    let C := D
    have hCM : C ∈ M := hDM
    obtain ⟨g, hlead⟩ := hlead_all D hDM C
    have horbit_dense : ∀ X₀ ∈ M, ∀ U : Set (ChType B), IsOpen U → (U ∩ M).Nonempty →
        ∃ k : B.G0, B.actCh k.1 X₀ ∈ U := by
      intro X₀ hX₀ U hU ⟨Y, hYU, hYM⟩
      let clOrb := closure {B.actCh k.1 X₀ | k : B.G0}
      have hcl_sub : clOrb ⊆ M :=
        closure_minimal (by rintro _ ⟨k, rfl⟩; exact hM_inv k X₀ hX₀) hM_cl
      have hcl_ne : clOrb.Nonempty := ⟨X₀, subset_closure ⟨1, by simp [B.actCh_one]⟩⟩
      have hcl_inv : ∀ h : B.G0, ∀ Z ∈ clOrb, B.actCh h.1 Z ∈ clOrb := by
        intro h Z hZ
        have hcont := B.continuous_actCh h.1
        have hsub : B.actCh h.1 '' {B.actCh k.1 X₀ | k : B.G0} ⊆ {B.actCh k.1 X₀ | k : B.G0} := by
          rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨h * k, B.actCh_mul h.1 k.1 X₀⟩
        exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨Z, hZ, rfl⟩)
      have hcl_eq : clOrb = M := hM_min clOrb hcl_sub hcl_ne isClosed_closure hcl_inv
      have hY_cl : Y ∈ clOrb := hcl_eq.symm ▸ hYM
      rcases mem_closure_iff.mp hY_cl U hU hYU with ⟨_, hU', ⟨k, rfl⟩⟩
      exact ⟨k, hU'⟩
    have hopp_open : ∀ (r : ℕ) (As : Fin r → ChType B),
        IsOpen {X : ChType B | ∀ j : Fin r, B.δ X (As j) = w₀} := by
      intro r As
      have hEq : {X : ChType B | ∀ j : Fin r, B.δ X (As j) = w₀} =
          ⋂ j : Fin r, {X : ChType B | B.δ X (As j) = w₀} := by ext X; simp
      rw [hEq]
      refine isOpen_iInter_of_finite fun j => ?_
      exact (B.lemma_3_1_4 hw₀).preimage (continuous_id.prodMk continuous_const)
    have hopp_symm : ∀ X Y : ChType B, B.δ X Y = w₀ ↔ B.δ Y X = w₀ := by
      intro X Y
      constructor <;> intro h <;> rw [dist_symm B.cs B.δ, h, B.longest_inv_eq hw₀]
    let A₂ := D
    have hex_k1 : ∃ k₁ : B.G0, B.δ (B.actCh k₁.1 C) A₂ = w₀ := by
      obtain ⟨Y, hYM, hYopp⟩ := hgen 1 (fun _ => A₂)
      have hopen : IsOpen {X : ChType B | B.δ X A₂ = w₀} :=
        (B.lemma_3_1_4 hw₀).preimage (continuous_id.prodMk continuous_const)
      exact horbit_dense C hCM _ hopen ⟨Y, (hopp_symm A₂ Y).mp (hYopp 0), hYM⟩
    obtain ⟨k₁, hk₁⟩ := hex_k1
    let A₁ := B.actCh k₁.1 C
    have hex_k2 : ∃ k₂ : B.G0, B.δ (B.actCh k₂.1 C) A₁ = w₀ ∧ B.δ (B.actCh k₂.1 C) A₂ = w₀ := by
      let As : Fin 2 → ChType B := ![A₁, A₂]
      obtain ⟨Y, hYM, hYopp⟩ := hgen 2 As
      obtain ⟨k₂, hk₂⟩ := horbit_dense C hCM _ (hopp_open 2 As)
        ⟨Y, fun j => (hopp_symm (As j) Y).mp (hYopp j), hYM⟩
      exact ⟨k₂, hk₂ 0, hk₂ 1⟩
    obtain ⟨k₂, hk₂₁, hk₂₂⟩ := hex_k2
    let A₃ := B.actCh k₂.1 C
    have hex_h : ∃ h : B.G0, B.δ (B.actCh h.1⁻¹ D) A₁ = w₀ ∧
        B.δ (B.actCh h.1⁻¹ D) A₂ = w₀ ∧ B.δ (B.actCh h.1⁻¹ D) A₃ = w₀ := by
      let As : Fin 3 → ChType B := ![A₁, A₂, A₃]
      obtain ⟨Y, hYM, hYopp⟩ := hgen 3 As
      obtain ⟨h', hh'⟩ := horbit_dense D hDM _ (hopp_open 3 As)
        ⟨Y, fun j => (hopp_symm (As j) Y).mp (hYopp j), hYM⟩
      exact ⟨h'⁻¹, by simpa [As] using hh' 0, by simpa [As] using hh' 1, by simpa [As] using hh' 2⟩
    obtain ⟨h, hh₁, hh₂, hh₃⟩ := hex_h
    let A₄ := B.actCh h.1⁻¹ D
    let As4 : Fin 4 → ChType B := ![A₁, A₂, A₃, A₄]
    obtain ⟨E, _, hEopp⟩ := hgen 4 As4
    have hE1 : B.δ E A₁ = w₀ := (hopp_symm A₁ E).mp (hEopp 0)
    have hE2 : B.δ E A₂ = w₀ := (hopp_symm A₂ E).mp (hEopp 1)
    have hE3 : B.δ E A₃ = w₀ := (hopp_symm A₃ E).mp (hEopp 2)
    have hE4 : B.δ E A₄ = w₀ := (hopp_symm A₄ E).mp (hEopp 3)
    have hAi_ne_E : ∀ i : Fin 4, As4 i ≠ E := by
      intro i heq
      have h1 : B.δ E (As4 i) = w₀ := (hopp_symm (As4 i) E).mp (hEopp i)
      rw [heq, dist_self B.cs B.δ E] at h1
      have hd : 1 ≤ B.d := B.hA.1
      have hlen1 := hw₀ (B.cs.simple ⟨0, hd⟩)
      rw [← h1, B.cs.length_one, B.cs.length_simple] at hlen1
      omega
    have hAi_opp : ∀ i j : Fin 4, i ≠ j → B.δ (As4 i) (As4 j) = w₀ := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · exact hk₁
      · exact (hopp_symm A₃ A₁).mp hk₂₁
      · exact (hopp_symm A₄ A₁).mp hh₁
      · exact (hopp_symm A₁ A₂).mp hk₁
      · exact (hopp_symm A₃ A₂).mp hk₂₂
      · exact (hopp_symm A₄ A₂).mp hh₂
      · exact hk₂₁
      · exact hk₂₂
      · exact (hopp_symm A₄ A₃).mp hh₃
      · exact hh₁
      · exact hh₂
      · exact hh₃
    have hex_U : ∀ i : Fin 4, ∃ U : Set (ChType B),
        IsCompact U ∧ U ∈ nhds (As4 i) ∧ E ∉ U ∧ ∀ X ∈ U, ∀ j : Fin 4, j ≠ i → B.δ X (As4 j) = w₀ := by
      intro i
      let O : Set (ChType B) :=
        {X : ChType B | X ≠ E} ∩ ⋂ j : Fin 4, ⋂ (_ : j ≠ i), {X : ChType B | B.δ X (As4 j) = w₀}
      have hO_open : IsOpen O := by
        refine (isClosed_singleton.isOpen_compl).inter
          (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_)
        exact (B.lemma_3_1_4 hw₀).preimage (continuous_id.prodMk continuous_const)
      have hO_mem : As4 i ∈ O := ⟨hAi_ne_E i, Set.mem_iInter₂.mpr fun j hj => hAi_opp i j hj.symm⟩
      obtain ⟨U, hU_comp, hU_nhds, hUO⟩ := exists_compact_subset hO_open hO_mem
      refine ⟨U, hU_comp, mem_interior_iff_mem_nhds.mp hU_nhds, fun hEU => (hUO hEU).1 rfl, fun X hXU j hj => ?_⟩
      exact Set.mem_iInter₂.mp (hUO hXU).2 j hj
    choose U hU_comp hU_nhds hEU hU_opp using hex_U
    have hcontract_fwd : ∀ (s : ℕ → B.G0) (A A' : ChType B), B.Leads s A A' →
        ∀ (K V : Set (ChType B)), IsCompact K → (∀ X ∈ K, B.δ X A = w₀) → V ∈ nhds A' →
        ∀ᶠ n in atTop, ∀ X ∈ K, B.actCh (s n).1 X ∈ V := by
      intro s A A' hs K V hK hKopp hV
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, ∃ X ∈ K, B.actCh (s n).1 X ∉ V := by
        simpa [Filter.Frequently, Filter.Eventually] using hnot
      obtain ⟨φ, hφ_mono, hφ_ex⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose X hXK hXnot using hφ_ex
      obtain ⟨X₀, hX₀K, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hXK
      have hs_sub : B.Leads (fun n => s (φ (ψ n))) A A' := by
        constructor
        · have h1 := (tendstoRay_iff_rayProj hcat).mp hs.1
          rw [tendstoRay_iff_rayProj hcat]
          exact ⟨h1.1.comp (hφ_mono.comp hψ_mono).tendsto_atTop,
            fun r => (h1.2 r).comp (hφ_mono.comp hψ_mono).tendsto_atTop⟩
        · have h2 := (tendstoRay_iff_rayProj hcat).mp hs.2
          rw [tendstoRay_iff_rayProj hcat]
          exact ⟨h2.1.comp (hφ_mono.comp hψ_mono).tendsto_atTop,
            fun r => (h2.2 r).comp (hφ_mono.comp hψ_mono).tendsto_atTop⟩
      have hlim := B.lemma_3_3_1a hw₀ hs_sub hψ_lim (hKopp X₀ hX₀K)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hV)
      exact hXnot (ψ N) (hN N le_rfl)
    have hcontract_bwd : ∀ (s : ℕ → B.G0) (A A' : ChType B), B.Leads s A A' →
        ∀ (K V : Set (ChType B)), IsCompact K → (∀ X ∈ K, B.δ A' X = w₀) → V ∈ nhds A →
        ∀ᶠ n in atTop, ∀ X ∈ K, B.actCh (s n).1⁻¹ X ∈ V := by
      intro s A A' hs K V hK hKopp hV
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop, ∃ X ∈ K, B.actCh (s n).1⁻¹ X ∉ V := by
        simpa [Filter.Frequently, Filter.Eventually] using hnot
      obtain ⟨φ, hφ_mono, hφ_ex⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose X hXK hXnot using hφ_ex
      obtain ⟨X₀, hX₀K, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hXK
      have hs_sub : B.Leads (fun n => s (φ (ψ n))) A A' := by
        constructor
        · have h1 := (tendstoRay_iff_rayProj hcat).mp hs.1
          rw [tendstoRay_iff_rayProj hcat]
          exact ⟨h1.1.comp (hφ_mono.comp hψ_mono).tendsto_atTop,
            fun r => (h1.2 r).comp (hφ_mono.comp hψ_mono).tendsto_atTop⟩
        · have h2 := (tendstoRay_iff_rayProj hcat).mp hs.2
          rw [tendstoRay_iff_rayProj hcat]
          exact ⟨h2.1.comp (hφ_mono.comp hψ_mono).tendsto_atTop,
            fun r => (h2.2 r).comp (hφ_mono.comp hψ_mono).tendsto_atTop⟩
      have hlim := B.lemma_3_3_1b hw₀ hs_sub hψ_lim (hKopp X₀ hX₀K)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hV)
      exact hXnot (ψ N) (hN N le_rfl)
    let a_seq : ℕ → B.G0 := fun n => k₁ * g n
    let b_seq : ℕ → B.G0 := fun n => k₂ * g n * h
    have ha_lead : B.Leads a_seq A₂ A₁ := by
      have h1 := B.lemma_3_3_1c hlead k₁ 1
      simpa [a_seq, A₁, A₂, B.actCh_one] using h1
    have hb_lead : B.Leads b_seq A₄ A₃ := B.lemma_3_3_1c hlead k₂ h
    have hev_a : ∀ᶠ n in atTop, ∀ X ∈ ({E} ∪ U 0 ∪ U 2 ∪ U 3 : Set (ChType B)),
        B.actCh (a_seq n).1 X ∈ U 0 := by
      refine hcontract_fwd a_seq A₂ A₁ ha_lead _ (U 0)
        (((isCompact_singleton.union (hU_comp 0)).union (hU_comp 2)).union (hU_comp 3))
        ?_ (hU_nhds 0)
      intro X hX
      rcases hX with ((rfl | h0) | h2) | h3
      · exact hE2
      · exact hU_opp 0 X h0 1 (by decide)
      · exact hU_opp 2 X h2 1 (by decide)
      · exact hU_opp 3 X h3 1 (by decide)
    have hev_a' : ∀ᶠ n in atTop, ∀ X ∈ ({E} ∪ U 1 ∪ U 2 ∪ U 3 : Set (ChType B)),
        B.actCh (a_seq n).1⁻¹ X ∈ U 1 := by
      refine hcontract_bwd a_seq A₂ A₁ ha_lead _ (U 1)
        (((isCompact_singleton.union (hU_comp 1)).union (hU_comp 2)).union (hU_comp 3))
        ?_ (hU_nhds 1)
      intro X hX
      rcases hX with ((hXE | h1) | h2) | h3
      · rw [Set.mem_singleton_iff.mp hXE]; exact (hopp_symm E A₁).mp hE1
      · exact (hopp_symm X A₁).mp (hU_opp 1 X h1 0 (by decide))
      · exact (hopp_symm X A₁).mp (hU_opp 2 X h2 0 (by decide))
      · exact (hopp_symm X A₁).mp (hU_opp 3 X h3 0 (by decide))
    have hev_b : ∀ᶠ n in atTop, ∀ X ∈ ({E} ∪ U 0 ∪ U 1 ∪ U 2 : Set (ChType B)),
        B.actCh (b_seq n).1 X ∈ U 2 := by
      refine hcontract_fwd b_seq A₄ A₃ hb_lead _ (U 2)
        (((isCompact_singleton.union (hU_comp 0)).union (hU_comp 1)).union (hU_comp 2))
        ?_ (hU_nhds 2)
      intro X hX
      rcases hX with ((hXE | h0) | h1) | h2
      · rw [Set.mem_singleton_iff.mp hXE]; exact hE4
      · exact hU_opp 0 X h0 3 (by decide)
      · exact hU_opp 1 X h1 3 (by decide)
      · exact hU_opp 2 X h2 3 (by decide)
    have hev_b' : ∀ᶠ n in atTop, ∀ X ∈ ({E} ∪ U 0 ∪ U 1 ∪ U 3 : Set (ChType B)),
        B.actCh (b_seq n).1⁻¹ X ∈ U 3 := by
      refine hcontract_bwd b_seq A₄ A₃ hb_lead _ (U 3)
        (((isCompact_singleton.union (hU_comp 0)).union (hU_comp 1)).union (hU_comp 3))
        ?_ (hU_nhds 3)
      intro X hX
      rcases hX with ((hXE | h0) | h1) | h3
      · rw [Set.mem_singleton_iff.mp hXE]; exact (hopp_symm E A₃).mp hE3
      · exact (hopp_symm X A₃).mp (hU_opp 0 X h0 2 (by decide))
      · exact (hopp_symm X A₃).mp (hU_opp 1 X h1 2 (by decide))
      · exact (hopp_symm X A₃).mp (hU_opp 3 X h3 2 (by decide))
    obtain ⟨n, hna, hna', hnb, hnb'⟩ := (hev_a.and (hev_a'.and (hev_b.and hev_b'))).exists
    refine ⟨FreeGroup.lift (fun i : Fin 2 => if i = 0 then (a_seq n).1 else (b_seq n).1), ?_⟩
    refine freeGroup2_injective_of_pingPong B.actCh B.actCh_one B.actCh_mul
      (a_seq n).1 (b_seq n).1 E (U 0) (U 1) (U 2) (U 3)
      (hEU 0) (hEU 1) (hEU 2) (hEU 3) ?_ ?_ ?_ ?_
    · intro X hX; refine hna X ?_; rcases hX with rfl | h1 | h3 | h4 <;> simp [*]
    · intro X hX; refine hna' X ?_; rcases hX with rfl | h2 | h3 | h4 <;> simp [*]
    · intro X hX; refine hnb X ?_; rcases hX with rfl | h1 | h2 | h3 <;> simp [*]
    · intro X hX; refine hnb' X ?_; rcases hX with rfl | h1 | h2 | h4 <;> simp [*]

end BuildingData

/-- Complete proof of **Theorem 1.5** matching `RegistryChallenge.lean`. -/
theorem theorem_1_5_proof {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) (hbuild : IsThickSphericalBuilding (GeodesicRay o) titsAngle)
    (hlim : HasFullLimitSet G o)
    (hB : SphericalBuildingWeylTheory (GeodesicRay o) titsAngle) :
    FixesBoundaryPoint G o ∨ ContainsFreeSubgroup2 G := by
  rcases hbuild with ⟨d, W, A, hA⟩
  rcases hB d W A hA with ⟨v₀, hv₀, t, op, M, cs, θ, δ,
    ht_reg, hΔ_acute, hop_inv, hop_iso, ht_max, hAut_fin,
    hθ_lip, hθ_orb, hθ_chart, hθ_anti, hCh_uniq,
    hWD1, hWD2a, hWD2b, hWD3, hthick, hpanel, hface, hopp, hant, hrigid⟩
  let B : BuildingData hcat hiso o :=
    { d := d, W := W, A := A, hA := hA, v₀ := v₀, hv₀ := hv₀, t := t, op := op,
      M := M, cs := cs, θ := θ, δ := δ, ht_reg := ht_reg, hΔ_acute := hΔ_acute,
      hop_inv := hop_inv, hop_iso := hop_iso, ht_max := ht_max, hAut_fin := hAut_fin,
      hθ_lip := hθ_lip, hθ_orb := hθ_orb, hθ_chart := hθ_chart, hθ_anti := hθ_anti,
      hCh_uniq := hCh_uniq, hWD1 := hWD1, hWD2a := hWD2a, hWD2b := hWD2b, hWD3 := hWD3,
      hthick := hthick, hpanel := hpanel, hface := hface, hopp := hopp, hant := hant,
      hrigid := hrigid }
  exact B.theorem_1_5_from_data hlim

end WeakTitsCAT0.Building
