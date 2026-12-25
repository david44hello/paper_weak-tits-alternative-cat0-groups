-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Defs
public import WeakTitsCAT0.Proofs.ContractingSum
public import WeakTitsCAT0.Proofs.DriftConcentration

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Volume Bound, Positive Drift, Two-Variable Law Reduction, and Proof of Theorem 1.3

Proves:
1. Exponential orbit-growth bound `|{γ : Γ | d(o, γ • o) ≤ R}| ≤ C * exp(v * R)` for any
   geometric action on a nonempty proper CAT(0) space.
2. Positive random-walk drift for the symmetrized contracting step law on a non-amenable
   subgroup `H ≤ Γ`.
3. Embedding `FreeGroup (Fin n) →* FreeGroup (Fin 2)` sending `x_i ↦ a^(i+1) b a^(-(i+1))`
   to reduce arbitrary nontrivial group laws to two-variable laws.
4. Assembly of `theorem_1_3_proof`.
-/

@[expose] public section

namespace WeakTitsCAT0

section VolumeBound

/-- Geodesic stepping exponential volume bound for a geometric action on a nonempty proper
CAT(0) space: there exist `C > 0` and `v > 0` such that for all `R ≥ 0`, the set
`{γ : Γ | dist o (γ • o) ≤ R}` is finite of cardinality at most `C * exp (v * R)`. -/
theorem geometricAction_exp_volume_bound {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (hact : IsGeometricAction Γ X) (o : X) :
    ∃ C v : ℝ, 0 < C ∧ 0 < v ∧ ∀ R : ℝ, 0 ≤ R →
      ∃ F : Finset Γ, (∀ γ : Γ, dist o (γ • o) ≤ R → γ ∈ F) ∧
        (F.card : ℝ) ≤ C * Real.exp (v * R) := by
  classical
  rcases hact with ⟨hcat, hiso, hprop, K, hKcomp, hKcov⟩
  -- Bound K inside a closed ball around o
  obtain ⟨D₀, hD₀_sub⟩ := hKcomp.isBounded.subset_closedBall o
  let D : ℝ := max D₀ 0
  have hD_nn : 0 ≤ D := le_max_right _ _
  have hK_le : ∀ k ∈ K, dist o k ≤ D := fun k hk => by
    have h1 : dist k o ≤ D₀ := Metric.mem_closedBall.mp (hD₀_sub hk)
    rw [dist_comm] at h1
    exact h1.trans (le_max_left _ _)
  -- Every point x ∈ X is within distance D of some orbit point g • o
  have hnet : ∀ x : X, ∃ g : Γ, dist x (g • o) ≤ D := by
    intro x
    obtain ⟨g, k, hk, rfl⟩ := hKcov x
    refine ⟨g, ?_⟩
    rw [(hiso g).dist_eq, dist_comm]
    exact hK_le k hk
  -- Generating ball F₀ = {h : Γ | dist o (h • o) ≤ 3 * D + 1} is finite
  let B : Set X := Metric.closedBall o (3 * D + 1)
  have hBcomp : IsCompact B := isCompact_closedBall o (3 * D + 1)
  have hF₀_fin : {h : Γ | dist o (h • o) ≤ 3 * D + 1}.Finite := by
    refine (hprop B hBcomp).subset fun h hh => ?_
    refine ⟨h • o, ⟨o, Metric.mem_closedBall_self (by linarith), rfl⟩, ?_⟩
    simpa [B, Metric.mem_closedBall, dist_comm] using hh
  let F₀ : Finset Γ := hF₀_fin.toFinset
  have hmem_F₀ : ∀ h : Γ, h ∈ F₀ ↔ dist o (h • o) ≤ 3 * D + 1 := fun h =>
    hF₀_fin.mem_toFinset
  have h1_F₀ : (1 : Γ) ∈ F₀ := (hmem_F₀ 1).mpr (by simp; linarith)
  have hF₀_pos : 1 ≤ F₀.card := Finset.card_pos.mpr ⟨1, h1_F₀⟩
  -- Define F_pow k = image of (Fin (k + 1) → F₀) under walkProd
  let Fpow : ℕ → Finset Γ := fun k =>
    Finset.univ.image (fun v : Fin (k + 1) → F₀ => walkProd (fun i => (v i).1))
  have hFpow_card : ∀ k : ℕ, (Fpow k).card ≤ F₀.card ^ (k + 1) := by
    intro k
    calc (Fpow k).card ≤ (Finset.univ : Finset (Fin (k + 1) → F₀)).card := Finset.card_image_le
      _ = F₀.card ^ (k + 1) := by simp
  -- Key induction: dist o (γ • o) ≤ k * (D + 1) → γ ∈ Fpow k
  have hcover : ∀ (k : ℕ) (γ : Γ), dist o (γ • o) ≤ (k : ℝ) * (D + 1) → γ ∈ Fpow k := by
    intro k
    induction k with
    | zero =>
      intro γ hγ
      simp only [Nat.cast_zero, zero_mul] at hγ
      have hγF : γ ∈ F₀ := (hmem_F₀ γ).mpr (by linarith)
      rw [Finset.mem_image]
      refine ⟨fun _ => ⟨γ, hγF⟩, Finset.mem_univ _, ?_⟩
      simp [walkProd]
    | succ k ih =>
      intro γ hγ
      by_cases hshort : dist o (γ • o) ≤ 3 * D + 1
      · -- Already in F₀, pad with k+1 copies of 1
        have hγF : γ ∈ F₀ := (hmem_F₀ γ).mpr hshort
        rw [Finset.mem_image]
        let v : Fin (k + 2) → F₀ := fun i => if i = 0 then ⟨γ, hγF⟩ else ⟨1, h1_F₀⟩
        refine ⟨v, Finset.mem_univ _, ?_⟩
        unfold walkProd
        rw [List.ofFn_succ, List.prod_cons]
        have hrest : (List.ofFn (fun i : Fin (k + 1) => (v i.succ).1)).prod = 1 := by
          have : (fun i : Fin (k + 1) => (v i.succ).1) = fun _ => (1 : Γ) := by
            ext i; simp [v]
          rw [this]
          simp
        rw [hrest, mul_one]
        simp [v]
      · push Not at hshort
        have hdist_pos : 0 < dist o (γ • o) := by linarith
        -- Pick point x on geodesic segment from o to γ • o at distance (2 * D + 1) from γ • o
        obtain ⟨seg, hseg0, hseg1, hsegd⟩ := hcat.1 o (γ • o)
        let t : ℝ := 1 - (2 * D + 1) / dist o (γ • o)
        have ht0 : 0 ≤ t := by
          dsimp only [t]
          rw [sub_nonneg, div_le_one hdist_pos]
          linarith
        have ht1 : t ≤ 1 := by
          dsimp only [t]
          have : 0 ≤ (2 * D + 1) / dist o (γ • o) := div_nonneg (by linarith) hdist_pos.le
          linarith
        let x : X := seg t
        have hox : dist o x = dist o (γ • o) - (2 * D + 1) := by
          have h := hsegd 0 ⟨le_refl 0, zero_le_one⟩ t ⟨ht0, ht1⟩
          rw [hseg0, zero_sub, abs_neg, abs_of_nonneg ht0] at h
          rw [h]
          dsimp only [t]
          field_simp [hdist_pos.ne']
        have hxγ : dist x (γ • o) = 2 * D + 1 := by
          have h := hsegd t ⟨ht0, ht1⟩ 1 ⟨zero_le_one, le_refl 1⟩
          rw [hseg1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht1)] at h
          rw [h]
          dsimp only [t]
          field_simp [hdist_pos.ne']
          ring
        obtain ⟨g, hgx⟩ := hnet x
        have hg_dist : dist o (g • o) ≤ (k : ℝ) * (D + 1) := by
          have htri := dist_triangle o x (g • o)
          push_cast at hγ
          linarith
        have hstep_dist : dist o ((g⁻¹ * γ) • o) ≤ 3 * D + 1 := by
          rw [← (hiso g).dist_eq, ← mul_smul, mul_inv_cancel_left]
          have htri := dist_triangle (g • o) x (γ • o)
          rw [dist_comm (g • o) x] at htri
          linarith
        have hg_mem : g ∈ Fpow k := ih g hg_dist
        have hh_mem : g⁻¹ * γ ∈ F₀ := (hmem_F₀ (g⁻¹ * γ)).mpr hstep_dist
        rw [Finset.mem_image] at hg_mem ⊢
        obtain ⟨u, _, hu_eq⟩ := hg_mem
        let v : Fin (k + 2) → F₀ := Fin.snoc u ⟨g⁻¹ * γ, hh_mem⟩
        refine ⟨v, Finset.mem_univ _, ?_⟩
        unfold walkProd
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        have hinit : (fun i : Fin (k + 1) => (v i.castSucc).1) = fun i => (u i).1 := by
          ext i; simp [v, Fin.snoc_castSucc]
        have hlast : (v (Fin.last (k + 1))).1 = g⁻¹ * γ := by simp [v, Fin.snoc_last]
        rw [hinit, hlast]
        change walkProd (fun i => (u i).1) * (g⁻¹ * γ) = γ
        rw [hu_eq]
        group
  -- Turn F₀.card ^ (k + 1) into C * exp (v * R)
  let M : ℝ := (F₀.card : ℝ) + 1
  have hM_gt1 : 1 < M := by
    have : (1 : ℝ) ≤ (F₀.card : ℝ) := by exact_mod_cast hF₀_pos
    linarith
  have hlog_pos : 0 < Real.log M := Real.log_pos hM_gt1
  refine ⟨M ^ 2, Real.log M / (D + 1), by positivity, by positivity, fun R hR => ?_⟩
  let k : ℕ := ⌈R / (D + 1)⌉₊
  have hk_ge : R / (D + 1) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < R / (D + 1) + 1 := Nat.ceil_lt_add_one (div_nonneg hR (by linarith))
  refine ⟨Fpow k, fun γ hγ => hcover k γ ?_, ?_⟩
  · have hmul : R ≤ (k : ℝ) * (D + 1) := (div_le_iff₀ (by linarith)).mp hk_ge
    linarith
  · have h1 : ((Fpow k).card : ℝ) ≤ M ^ (k + 1) := by
      have hcard : ((Fpow k).card : ℝ) ≤ (F₀.card : ℝ) ^ (k + 1) := by
        exact_mod_cast hFpow_card k
      have hle : (F₀.card : ℝ) ≤ M := by linarith
      exact hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle (k + 1))
    have h2 : M ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log M) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      push_cast; ring_nf
    have h3 : M ^ 2 * Real.exp (Real.log M / (D + 1) * R) =
        Real.exp ((R / (D + 1) + 2) * Real.log M) := by
      have hM2 : M ^ 2 = Real.exp (2 * Real.log M) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
        push_cast; ring_nf
      rw [hM2, ← Real.exp_add]
      congr 1; ring
    rw [h3]
    calc ((Fpow k).card : ℝ) ≤ M ^ (k + 1) := h1
      _ = Real.exp (((k : ℝ) + 1) * Real.log M) := h2
      _ ≤ Real.exp ((R / (D + 1) + 2) * Real.log M) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le)

/-- Positive drift for a symmetric walk with exponential Kesten point-mass decay on a subgroup
of a CAT(0) group. -/
theorem positive_drift_of_kesten_and_volume {Γ X : Type*} [Group Γ] [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (hact : IsGeometricAction Γ X) (o : X)
    (H : Subgroup Γ) (μ : FinSuppProb H) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hkesten : ∀ (n : ℕ) (h : H),
      pathProbOn μ μ.supp n (fun v => walkProd (fun i => (v i).1) = h) ≤ r ^ n) :
    ∃ ℓ : ℝ, 0 < ℓ ∧
      Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ))
        Filter.atTop (nhds ℓ) := by
  classical
  have hisoH : ∀ h : H, Isometry (fun x : X => h • x) := fun h => hact.2.1 h.1
  have hsub : Subadditive (walkExpectedDist μ o) := walkExpectedDist_subadditive hisoH μ o
  have hnn : ∀ n, 0 ≤ walkExpectedDist μ o n := fun n =>
    Finset.sum_nonneg fun v _ => mul_nonneg (pathWeightOn_nonneg μ μ.supp v) dist_nonneg
  have htend : Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ))
      Filter.atTop (nhds hsub.lim) :=
    hsub.tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnn n) (Nat.cast_nonneg n)⟩
  obtain ⟨C, v, hC, hv, hvol⟩ := geometricAction_exp_volume_bound hact o
  -- Choose c > 0 such that v * c < -log r, i.e., exp (v * c) * r < 1
  have hlogr_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  let c : ℝ := (-Real.log r) / (2 * v)
  have hc_pos : 0 < c := by positivity
  let q : ℝ := Real.exp (v * c) * r
  have hq_pos : 0 < q := mul_pos (Real.exp_pos _) hr0
  have hq_lt1 : q < 1 := by
    have hvc : v * c = -Real.log r / 2 := by dsimp only [c]; field_simp [hv.ne']
    have hr_eq : r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
    dsimp only [q]
    rw [hvc]
    conv_lhs => rw [hr_eq]
    rw [Real.log_exp, ← Real.exp_add]
    have hneg : -Real.log r / 2 + Real.log r < 0 := by linarith
    exact Real.exp_lt_one_iff.mpr hneg
  -- Show walkExpectedDist μ o n / n ≥ c * (1 - C * q ^ n) for all n ≥ 1
  have hlower : ∀ n : ℕ, 0 < n →
      c * (1 - C * q ^ n) ≤ walkExpectedDist μ o n / (n : ℝ) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨F, hF_cov, hF_card⟩ := hvol ((n : ℝ) * c) (by positivity)
    -- Bound P(dist o (w_n • o) ≤ n * c) ≤ C * q ^ n
    have htail : pathProbOn μ μ.supp n
        (fun w => dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c) ≤ C * q ^ n := by
      let FH : Finset H := F.preimage (Subtype.val : H → Γ) Subtype.val_injective.injOn
      have hFH_card : FH.card ≤ F.card := by
        calc FH.card = (FH.image (Subtype.val : H → Γ)).card :=
              (Finset.card_image_of_injective FH Subtype.val_injective).symm
          _ ≤ F.card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
              exact Finset.mem_preimage.mp ha
      have hsub_ev : pathProbOn μ μ.supp n
          (fun w => dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c) ≤
          ∑ h ∈ FH, pathProbOn μ μ.supp n (fun w => walkProd (fun i => (w i).1) = h) := by
        unfold pathProbOn
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ => ?_
        have hpw := pathWeightOn_nonneg μ μ.supp w
        by_cases hle : dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c
        · simp only [hle, ite_true]
          have hmem : walkProd (fun i => (w i).1) ∈ FH := Finset.mem_preimage.mpr (hF_cov _ hle)
          have hsingle := Finset.single_le_sum (s := FH)
            (f := fun h : H => @ite ℝ (walkProd (fun i => (w i).1) = h)
              (Classical.decPred (fun w => walkProd (fun i => (w i).1) = h) w)
              (pathWeightOn μ μ.supp w) 0)
            (fun _ _ => by split_ifs <;> linarith) hmem
          simpa only [ite_true] using hsingle
        · simp only [hle, ite_false]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      calc pathProbOn μ μ.supp n
            (fun w => dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c)
          ≤ ∑ h ∈ FH, pathProbOn μ μ.supp n (fun w => walkProd (fun i => (w i).1) = h) := hsub_ev
        _ ≤ ∑ _h ∈ FH, r ^ n := Finset.sum_le_sum fun h _ => hkesten n h
        _ = (FH.card : ℝ) * r ^ n := by simp
        _ ≤ (F.card : ℝ) * r ^ n :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hFH_card) (pow_nonneg hr0.le n)
        _ ≤ (C * Real.exp (v * ((n : ℝ) * c))) * r ^ n :=
            mul_le_mul_of_nonneg_right hF_card (pow_nonneg hr0.le n)
        _ = C * q ^ n := by
            dsimp only [q]
            rw [mul_assoc, mul_pow, ← Real.exp_nat_mul]
            congr 1; congr 1; congr 1; ring
    -- Lower bound expected distance by (n * c) * (1 - P(d ≤ n * c))
    have hexp_ge : ((n : ℝ) * c) * (1 - pathProbOn μ μ.supp n
        (fun w => dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c)) ≤
        walkExpectedDist μ o n := by
      have h1 : 1 - pathProbOn μ μ.supp n
          (fun w => dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c) =
          ∑ w : Fin n → μ.supp,
            if ¬ dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c
            then pathWeight μ w else 0 := by
        rw [← sum_pathWeight μ n]
        unfold pathProbOn pathWeight pathWeightOn
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> ring
      rw [h1, Finset.mul_sum]
      unfold walkExpectedDist
      refine Finset.sum_le_sum fun w _ => ?_
      have hpw := pathWeightOn_nonneg μ μ.supp w
      by_cases hle : dist o ((walkProd (fun i => (w i).1)) • o) ≤ (n : ℝ) * c
      · simp only [hle, not_true_eq_false, ite_false, mul_zero]
        exact mul_nonneg hpw dist_nonneg
      · simp only [hle, not_false_eq_true, ite_true]
        push Not at hle
        have : ((n : ℝ) * c) * pathWeight μ w ≤
            dist o ((walkProd (fun i => (w i).1)) • o) * pathWeight μ w :=
          mul_le_mul_of_nonneg_right hle.le hpw
        linarith
    have h2 : (n : ℝ) * (c * (1 - C * q ^ n)) ≤ walkExpectedDist μ o n := by
      have hnc : 0 ≤ (n : ℝ) * c := by positivity
      nlinarith
    exact (le_div_iff₀ hnR).mpr (by linarith)
  -- Take limit as n → ∞: c * (1 - C * q ^ n) → c, so hsub.lim ≥ c > 0
  have hlim_lb : Filter.Tendsto (fun n : ℕ => c * (1 - C * q ^ n)) Filter.atTop (nhds c) := by
    have hq0 : Filter.Tendsto (fun n : ℕ => q ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq0.const_mul C)).const_mul c
    simpa using h
  have hge : c ≤ hsub.lim :=
    le_of_tendsto_of_tendsto hlim_lb htend
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => hlower n hn⟩)
  exact ⟨hsub.lim, lt_of_lt_of_le hc_pos hge, htend⟩

end VolumeBound

/-! ### Many-Variable to Two-Variable Group Law Reduction -/

section FreeGroupEmbedding

/-- Generator embedding `Fin n → FreeGroup (Fin 2)` sending `i ↦ a^(i+1) * b * a^(-(i+1))`. -/
def embedGen (n : ℕ) (i : Fin n) : FreeGroup (Fin 2) :=
  (FreeGroup.of 0) ^ (i.1 + 1) * FreeGroup.of 1 * ((FreeGroup.of 0) ^ (i.1 + 1))⁻¹

/-- Explicit reduced word produced by expanding a reduced word `L : List (Fin n × Bool)`
under `i ↦ a^(i+1) * b * a^(-(i+1))`, cancelling adjacent `a` powers. -/
def expandReduced {n : ℕ} : List (Fin n × Bool) → List (Fin 2 × Bool)
  | [] => []
  | (i, s) :: rest =>
    List.replicate (i.1 + 1) (0, true) ++ [(1, s)] ++ expandTail i.1 rest
where
  expandTail : ℕ → List (Fin n × Bool) → List (Fin 2 × Bool)
    | prev, [] => List.replicate (prev + 1) (0, false)
    | prev, (j, t) :: rest =>
      (if prev ≤ j.1 then List.replicate (j.1 - prev) (0, true)
       else List.replicate (prev - j.1) (0, false)) ++
      [(1, t)] ++ expandTail j.1 rest

theorem mk_expandTail {n : ℕ} (prev : ℕ) (L : List (Fin n × Bool)) :
    FreeGroup.mk (expandReduced.expandTail prev L) =
      ((FreeGroup.of (0 : Fin 2)) ^ (prev + 1))⁻¹ *
        FreeGroup.lift (embedGen n) (FreeGroup.mk L) := by
  have hrep_true : ∀ m : ℕ, FreeGroup.mk (List.replicate m ((0 : Fin 2), true)) =
      (FreeGroup.of 0) ^ m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, pow_succ']; exact congrArg (FreeGroup.of 0 * ·) ih
  have hrep_false : ∀ m : ℕ, FreeGroup.mk (List.replicate m ((0 : Fin 2), false)) =
      ((FreeGroup.of 0) ^ m)⁻¹ := by
    intro m; induction m with
    | zero => simp; rfl
    | succ m ih =>
      rw [List.replicate_succ, pow_succ, mul_inv_rev]
      exact congrArg ((FreeGroup.of 0)⁻¹ * ·) ih
  induction L generalizing prev with
  | nil =>
    change FreeGroup.mk (List.replicate (prev + 1) (0, false)) =
      ((FreeGroup.of 0) ^ (prev + 1))⁻¹ * FreeGroup.lift (embedGen n) 1
    rw [hrep_false, map_one, mul_one]
  | cons x rest ih =>
    rcases x with ⟨j, t⟩
    unfold expandReduced.expandTail
    change FreeGroup.mk (if prev ≤ j.1 then List.replicate (j.1 - prev) (0, true)
        else List.replicate (prev - j.1) (0, false)) *
      FreeGroup.mk [(1, t)] * FreeGroup.mk (expandReduced.expandTail j.1 rest) = _
    rw [ih j.1]
    have hcons : FreeGroup.mk ((j, t) :: rest) = FreeGroup.mk [(j, t)] * FreeGroup.mk rest := rfl
    rw [hcons, map_mul]
    have hgen : FreeGroup.lift (embedGen n) (FreeGroup.mk [(j, t)]) =
        (FreeGroup.of 0) ^ (j.1 + 1) * (if t then FreeGroup.of 1 else (FreeGroup.of 1)⁻¹) *
          ((FreeGroup.of 0) ^ (j.1 + 1))⁻¹ := by
      cases t
      · have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ := rfl
        rw [hinv, map_inv, FreeGroup.lift_apply_of]
        unfold embedGen
        simp only [Bool.false_eq_true, ↓reduceIte]
        group
      · have hpos : FreeGroup.mk [(j, true)] = FreeGroup.of j := rfl
        rw [hpos, FreeGroup.lift_apply_of]
        rfl
    have hmid : FreeGroup.mk [(1, t)] =
        if t then FreeGroup.of (1 : Fin 2) else (FreeGroup.of 1)⁻¹ := by
      cases t <;> rfl
    have hdiff : FreeGroup.mk (if prev ≤ j.1 then List.replicate (j.1 - prev) (0, true)
        else List.replicate (prev - j.1) (0, false)) =
        ((FreeGroup.of (0 : Fin 2)) ^ (prev + 1))⁻¹ * (FreeGroup.of 0) ^ (j.1 + 1) := by
      split_ifs with hle
      · rw [hrep_true]
        have hadd : (prev + 1) + (j.1 - prev) = j.1 + 1 := by omega
        rw [← hadd, pow_add _ (prev + 1), inv_mul_cancel_left]
      · rw [hrep_false]
        have hadd : (j.1 + 1) + (prev - j.1) = prev + 1 := by omega
        rw [← hadd, pow_add _ (j.1 + 1), mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hdiff, hmid, hgen]
    group

theorem mk_expandReduced {n : ℕ} (L : List (Fin n × Bool)) :
    FreeGroup.mk (expandReduced L) = FreeGroup.lift (embedGen n) (FreeGroup.mk L) := by
  cases L with
  | nil =>
    change (1 : FreeGroup (Fin 2)) = FreeGroup.lift (embedGen n) 1
    exact (map_one _).symm
  | cons x rest =>
    rcases x with ⟨i, s⟩
    unfold expandReduced
    have hrep_true : ∀ m : ℕ, FreeGroup.mk (List.replicate m ((0 : Fin 2), true)) =
        (FreeGroup.of 0) ^ m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ, pow_succ']; exact congrArg (FreeGroup.of 0 * ·) ih
    change FreeGroup.mk (List.replicate (i.1 + 1) (0, true)) * FreeGroup.mk [(1, s)] *
        FreeGroup.mk (expandReduced.expandTail i.1 rest) = _
    rw [hrep_true, mk_expandTail]
    have hcons : FreeGroup.mk ((i, s) :: rest) = FreeGroup.mk [(i, s)] * FreeGroup.mk rest := rfl
    rw [hcons, map_mul]
    have hgen : FreeGroup.lift (embedGen n) (FreeGroup.mk [(i, s)]) =
        (FreeGroup.of 0) ^ (i.1 + 1) * (if s then FreeGroup.of 1 else (FreeGroup.of 1)⁻¹) *
          ((FreeGroup.of 0) ^ (i.1 + 1))⁻¹ := by
      cases s
      · have hinv : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [hinv, map_inv, FreeGroup.lift_apply_of]; unfold embedGen
        simp only [Bool.false_eq_true, ↓reduceIte]; group
      · have hpos : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [hpos, FreeGroup.lift_apply_of]; rfl
    have hmid : FreeGroup.mk [(1, s)] =
        if s then FreeGroup.of (1 : Fin 2) else (FreeGroup.of 1)⁻¹ := by
      cases s <;> rfl
    rw [hmid, hgen]
    group

/-- Helper: `IsChain` for a list of identical letters `(0, b)`. -/
private theorem isReduced_replicate (m : ℕ) (b : Bool) :
    FreeGroup.IsReduced (List.replicate m ((0 : Fin 2), b)) := by
  rw [FreeGroup.IsReduced]
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.replicate_succ, List.isChain_cons_cons] at ih ⊢
      exact ⟨fun _ => by simp, ih⟩

/-- `expandTail` preserves reducedness when prefixed by `(1, s)` and `((i, s) :: rest)` is reduced. -/
theorem isReduced_cons_expandTail {n : ℕ} (i : Fin n) (s : Bool) (rest : List (Fin n × Bool))
    (hred : FreeGroup.IsReduced ((i, s) :: rest)) :
    FreeGroup.IsReduced ((1, s) :: expandReduced.expandTail i.1 rest) := by
  induction rest generalizing i s with
  | nil =>
    unfold expandReduced.expandTail
    rw [FreeGroup.IsReduced]
    rw [List.replicate_succ, List.isChain_cons_cons]
    refine ⟨fun h => by simp at h, ?_⟩
    exact isReduced_replicate (i.1 + 1) false
  | cons y rest ih =>
    rcases y with ⟨j, t⟩
    rw [FreeGroup.IsReduced] at hred
    rw [List.isChain_cons_cons] at hred
    have htail_red : FreeGroup.IsReduced ((1, t) :: expandReduced.expandTail j.1 rest) :=
      ih j t hred.2
    unfold expandReduced.expandTail
    rw [List.append_assoc, List.singleton_append, ← List.cons_append]
    by_cases hij : i.1 = j.1
    · have hij_fin : i = j := Fin.ext hij
      have hst : s = t := by
        have := hred.1 hij_fin
        cases s <;> cases t <;> simp_all
      have hzero : (if i.1 ≤ j.1 then List.replicate (j.1 - i.1) ((0 : Fin 2), true)
          else List.replicate (i.1 - j.1) (0, false)) = [] := by
        simp [hij]
      rw [hzero, List.singleton_append]
      rw [FreeGroup.IsReduced] at htail_red ⊢
      rw [List.isChain_cons_cons]
      exact ⟨fun _ => by simp [hst], htail_red⟩
    · -- i.1 ≠ j.1, so the middle replicate block is nonempty of letter 0
      have hrep_chain : ∀ (m : ℕ) (hm : 0 < m) (b : Bool),
          FreeGroup.IsReduced (((1, s) :: List.replicate m ((0 : Fin 2), b)) ++
            ((1, t) :: expandReduced.expandTail j.1 rest)) := by
        intro m hm b
        rw [FreeGroup.IsReduced] at htail_red ⊢
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero =>
            simp only [Nat.zero_add, List.replicate_one, List.cons_append, List.nil_append,
              List.isChain_cons_cons]
            exact ⟨fun h => by simp at h, fun h => by simp at h, htail_red⟩
          | succ m =>
            have hstep := ihm (Nat.succ_pos m)
            simp only [List.replicate_succ, List.cons_append, List.isChain_cons_cons] at hstep ⊢
            exact ⟨fun h => by simp at h, fun _ => by simp, hstep.2⟩
      split_ifs with hle
      · exact hrep_chain (j.1 - i.1) (by omega) true
      · exact hrep_chain (i.1 - j.1) (by omega) false

theorem isReduced_expandReduced {n : ℕ} (L : List (Fin n × Bool)) (hred : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (expandReduced L) := by
  cases L with
  | nil => simp [expandReduced, FreeGroup.IsReduced]
  | cons x rest =>
    rcases x with ⟨i, s⟩
    simp only [expandReduced, List.append_assoc, List.singleton_append]
    have htail := isReduced_cons_expandTail i s rest hred
    rw [FreeGroup.IsReduced] at htail ⊢
    generalize htail_L : expandReduced.expandTail i.1 rest = tailL at htail ⊢
    induction (i.1 + 1) with
    | zero => exact htail
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.zero_add, List.replicate_one, List.singleton_append, List.isChain_cons_cons]
        exact ⟨fun h => by simp at h, htail⟩
      | succ m =>
        simp only [List.replicate_succ, List.cons_append, List.isChain_cons_cons] at ih ⊢
        exact ⟨fun _ => by simp, ih⟩

/-- `FreeGroup.lift (embedGen n) : FreeGroup (Fin n) →* FreeGroup (Fin 2)` is injective. -/
theorem embedGen_injective (n : ℕ) :
    Function.Injective (FreeGroup.lift (embedGen n)) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  have hred : FreeGroup.IsReduced (expandReduced w.toWord) :=
    isReduced_expandReduced w.toWord FreeGroup.isReduced_toWord
  have hmk_exp : FreeGroup.mk (expandReduced w.toWord) = 1 := by
    rw [mk_expandReduced, hmk, hw]
  have htoWord : (FreeGroup.mk (expandReduced w.toWord)).toWord = expandReduced w.toWord := by
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have hemp : expandReduced w.toWord = [] := by
    rw [← htoWord, hmk_exp]
    rfl
  cases hwlist : w.toWord with
  | nil =>
    rw [← hmk, hwlist]; rfl
  | cons x rest =>
    rw [hwlist] at hemp
    rcases x with ⟨i, s⟩
    simp [expandReduced, List.replicate_succ] at hemp

/-- Reduction of any nontrivial group law to a nontrivial two-variable law. -/
theorem exists_two_var_law_of_satisfiesNontrivialLaw {H : Type*} [Group H]
    (hlaw : SatisfiesNontrivialLaw H) :
    ∃ w : FreeGroup (Fin 2), w ≠ 1 ∧ ∀ φ : FreeGroup (Fin 2) →* H, φ w = 1 := by
  obtain ⟨n, w₀, hw₀, hvanish⟩ := hlaw
  refine ⟨FreeGroup.lift (embedGen n) w₀, ?_, fun φ => ?_⟩
  · intro heq
    apply hw₀
    exact embedGen_injective n (heq.trans (map_one _).symm)
  · have hcomp : φ (FreeGroup.lift (embedGen n) w₀) =
        (φ.comp (FreeGroup.lift (embedGen n))) w₀ := rfl
    rw [hcomp]
    exact hvanish _

end FreeGroupEmbedding

/-! ### Assembly of Theorem 1.3 -/

theorem theorem_1_3_proof {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hAB : AdamsBallmannCaprace Γ X hact) (H : Subgroup Γ) :
    (¬ IsVirtuallyAbelian H →
      ∀ N : ℕ, ∃ a b : H, ∀ w : FreeGroup (Fin 2), w ≠ 1 → FreeGroup.norm w ≤ N →
        FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b) w ≠ 1) ∧
    (SatisfiesNontrivialLaw H → IsVirtuallyAbelian H) := by
  have hpart1 : ¬ IsVirtuallyAbelian H →
      ∀ N : ℕ, ∃ a b : H, ∀ w : FreeGroup (Fin 2), w ≠ 1 → FreeGroup.norm w ≤ N →
        FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b) w ≠ 1 := by
    intro hnotVA N
    have hnotAm : ¬ IsAmenableGroup H := fun hAm => hnotVA (hAB H hAm)
    obtain ⟨μ, r, hsym, hr0, hr1, hkesten⟩ := Contracting.exists_symmetric_walk_kesten hnotAm
    obtain ⟨o⟩ := ‹Nonempty X›
    obtain ⟨ℓ, hℓ_pos, hℓ_tend⟩ := positive_drift_of_kesten_and_volume hact o H μ hr0 hr1 hkesten
    have hisoH : ∀ h : H, Isometry (fun x : X => h • x) := fun h => hact.2.1 h.1
    obtain ⟨a, b, hab⟩ := proposition_6_1_proof hact.1 hisoH o μ hsym ℓ hℓ_pos hℓ_tend N
    refine ⟨a, b, fun w hw hlen heq => ?_⟩
    apply hab w hw hlen
    rw [heq, one_smul]
  refine ⟨hpart1, fun hlaw => ?_⟩
  by_contra hnotVA
  obtain ⟨w, hw, hvanish⟩ := exists_two_var_law_of_satisfiesNontrivialLaw hlaw
  obtain ⟨a, b, hab⟩ := hpart1 hnotVA (FreeGroup.norm w)
  exact hab w hw (le_refl _) (hvanish _)

end WeakTitsCAT0
