-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Broken Geodesics in CAT(0) Spaces and Free-Word Bookkeeping

Proves the deterministic broken-geodesic step of Proposition 6.1 directly from the
CAT(0) triangle comparison (Bruhat–Tits CN midpoint inequality) without ultralimits,
together with reduced-word bookkeeping for words in `a = s₁ s₂⁻¹` and `b = s₃ s₄⁻¹`.
-/

@[expose] public section

namespace WeakTitsCAT0

/-- Bruhat–Tits CN midpoint inequality derived from `IsCAT0`:
for any `x, y, z : X`, there exists a midpoint `m : X` satisfying
`d(m, z)² ≤ (d(x, z)² + d(y, z)²) / 2 - d(x, y)² / 4`. -/
theorem exists_midpoint_cn {X : Type*} [MetricSpace X] (hcat : IsCAT0 X) (x y : X) :
    ∃ m : X, ∀ z : X,
      dist m z ^ 2 ≤ (dist x z ^ 2 + dist y z ^ 2) / 2 - dist x y ^ 2 / 4 := by
  obtain ⟨γ, hγ⟩ := hcat.1 x y
  refine ⟨γ (1 / 2), fun z => ?_⟩
  obtain ⟨η, hη⟩ := hcat.1 x z
  have h := hcat.2 x y z γ η hγ hη (1 / 2) (by norm_num) 1 (by norm_num)
  rw [hη.2.1] at h
  linarith

/-- Telescoping squared-distance lower bound for a finite chain `P 0, ..., P K` in a CAT(0) space
whose consecutive steps are near `L` and whose two-step jumps are near `2 * L`. -/
theorem broken_geodesic_sq_lower {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {K : ℕ} (P : ℕ → X) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδL : δ ≤ L)
    (h1 : ∀ j, j < K → |dist (P j) (P (j + 1)) - L| ≤ δ)
    (h2 : ∀ j, j + 1 < K → |dist (P j) (P (j + 2)) - 2 * L| ≤ δ) :
    let eps0 := 16 * (K : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ
    ∀ k, k ≤ K →
      (k : ℝ) ^ 2 * (L ^ 2 - eps0) ≤ dist (P 0) (P k) ^ 2 := by
  intro eps0
  have hLδ_nn : 0 ≤ L * δ := mul_nonneg hL.le hδ0
  have hsq_nn : 0 ≤ Real.sqrt (L * δ) := Real.sqrt_nonneg _
  have heps_nn : 0 ≤ eps0 := by positivity
  -- Upper bound on dist (P 0) (P j) by triangle inequality: dist (P 0) (P j) ≤ j * (L + δ)
  have htri : ∀ j, j ≤ K → dist (P 0) (P j) ≤ (j : ℝ) * (L + δ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ K := Nat.le_of_succ_le hj
      have hstep : dist (P j) (P (j + 1)) ≤ L + δ := by
        have := (abs_le.mp (h1 j hj)).2
        linarith
      calc dist (P 0) (P (j + 1))
          ≤ dist (P 0) (P j) + dist (P j) (P (j + 1)) := dist_triangle _ _ _
        _ ≤ (j : ℝ) * (L + δ) + (L + δ) := add_le_add (ih hj') hstep
        _ = ((j + 1 : ℕ) : ℝ) * (L + δ) := by push_cast; ring
  -- Lower bound on the first difference Δ(j+1) = d(P 0, P (j+1))² - d(P 0, P j)²
  have hdiff : ∀ j, j < K →
      ((2 * (j : ℝ) + 1) * L ^ 2 - ((j : ℝ) + 1) * eps0) ≤
        dist (P 0) (P (j + 1)) ^ 2 - dist (P 0) (P j) ^ 2 := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, dist_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      have hlo : L - δ ≤ dist (P 0) (P 1) := by
        have := (abs_le.mp (h1 0 hj)).1
        linarith
      have hlo_nn : 0 ≤ L - δ := sub_nonneg.mpr hδL
      have hsq : (L - δ) ^ 2 ≤ dist (P 0) (P 1) ^ 2 := by nlinarith
      have h16 : 0 ≤ 16 * (K : ℝ) * L * Real.sqrt (L * δ) := by positivity
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      dsimp only [eps0]
      nlinarith
    | succ j ih =>
      have hjlt : j < K := Nat.lt_of_succ_lt hj
      have hprev := ih hjlt
      obtain ⟨m, hm⟩ := exists_midpoint_cn hcat (P j) (P (j + 2))
      have hm_Pj := hm (P (j + 1))
      have hm_P0 := hm (P 0)
      have h_step1 : dist (P j) (P (j + 1)) ≤ L + δ := by
        have := (abs_le.mp (h1 j hjlt)).2; linarith
      have h_step2 : dist (P (j + 1)) (P (j + 2)) ≤ L + δ := by
        have := (abs_le.mp (h1 (j + 1) hj)).2; linarith
      have h_jump_lo : 2 * L - δ ≤ dist (P j) (P (j + 2)) := by
        have := (abs_le.mp (h2 j hj)).1; linarith
      have h_jump_nn : 0 ≤ 2 * L - δ := by linarith
      -- Bound d(m, P (j+1))² ≤ 4 L δ, hence d(m, P (j+1)) ≤ 2 √(L δ)
      have hmp_sq : dist m (P (j + 1)) ^ 2 ≤ 4 * (L * δ) := by
        have ha : dist (P j) (P (j + 1)) ^ 2 ≤ (L + δ) ^ 2 := by
          nlinarith [dist_nonneg (x := P j) (y := P (j + 1))]
        have hb : dist (P (j + 2)) (P (j + 1)) ^ 2 ≤ (L + δ) ^ 2 := by
          rw [dist_comm]
          nlinarith [dist_nonneg (x := P (j + 1)) (y := P (j + 2))]
        have hc : (2 * L - δ) ^ 2 ≤ dist (P j) (P (j + 2)) ^ 2 := by nlinarith
        nlinarith
      have hmp : dist m (P (j + 1)) ≤ 2 * Real.sqrt (L * δ) := by
        have hsq : dist m (P (j + 1)) ^ 2 ≤ (2 * Real.sqrt (L * δ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLδ_nn]
          linarith
        nlinarith [dist_nonneg (x := m) (y := P (j + 1)), hsq_nn]
      -- Triangle inequality: d(P 0, P (j+1)) ≤ d(P 0, m) + d(m, P (j+1))
      have htri_m : dist (P 0) (P (j + 1)) - dist m (P (j + 1)) ≤ dist (P 0) m := by
        have := dist_triangle (P 0) m (P (j + 1))
        linarith
      -- Bound d(P 0, P (j+1)) ≤ K * (2 L)
      have ha_ub : dist (P 0) (P (j + 1)) ≤ (K : ℝ) * (2 * L) := by
        have h1' := htri (j + 1) (Nat.le_of_lt hj)
        have hjk : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_lt hj)
        nlinarith
      -- Expand d(P 0, m)² ≥ d(P 0, P (j+1))² - 2 d(P 0, P (j+1)) η
      have hm0_lb : dist (P 0) (P (j + 1)) ^ 2 -
          2 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) ≤ dist m (P 0) ^ 2 := by
        rw [dist_comm m (P 0)]
        have ha0 : 0 ≤ dist (P 0) (P (j + 1)) := dist_nonneg
        have hη0 : 0 ≤ dist m (P (j + 1)) := dist_nonneg
        have hm0 : 0 ≤ dist (P 0) m := dist_nonneg
        rcases le_or_gt (dist (P 0) (P (j + 1))) (dist m (P (j + 1))) with hle | hgt
        · have hneg : dist (P 0) (P (j + 1)) ^ 2 -
              2 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) ≤ 0 := by nlinarith
          exact hneg.trans (sq_nonneg _)
        · have hsub_nn : 0 ≤ dist (P 0) (P (j + 1)) - dist m (P (j + 1)) := by linarith
          have hsq1 : (dist (P 0) (P (j + 1)) - dist m (P (j + 1))) ^ 2 ≤ dist (P 0) m ^ 2 :=
            pow_le_pow_left₀ hsub_nn htri_m 2
          have hsq2 : dist (P 0) (P (j + 1)) ^ 2 -
              2 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) ≤
              (dist (P 0) (P (j + 1)) - dist m (P (j + 1))) ^ 2 := by
            linarith [sq_nonneg (dist m (P (j + 1)))]
          exact hsq2.trans hsq1
      -- Combine with CN inequality hm_P0:
      -- 2 * d(m, P 0)² ≤ d(P j, P 0)² + d(P (j+2), P 0)² - d(P j, P (j+2))² / 2
      have hcn_step : dist (P 0) (P (j + 2)) ^ 2 - dist (P 0) (P (j + 1)) ^ 2 ≥
          (dist (P 0) (P (j + 1)) ^ 2 - dist (P 0) (P j) ^ 2) +
            dist (P j) (P (j + 2)) ^ 2 / 2 -
            4 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) := by
        rw [dist_comm (P j) (P 0), dist_comm (P (j + 2)) (P 0)] at hm_P0
        linarith
      have herr : 4 * dist (P 0) (P (j + 1)) * dist m (P (j + 1)) ≤
          16 * (K : ℝ) * L * Real.sqrt (L * δ) := by
        have h1' : 4 * dist (P 0) (P (j + 1)) ≤ 4 * ((K : ℝ) * (2 * L)) := by linarith
        have hmul := mul_le_mul h1' hmp dist_nonneg (by positivity)
        have heq : 4 * ((K : ℝ) * (2 * L)) * (2 * Real.sqrt (L * δ)) =
            16 * (K : ℝ) * L * Real.sqrt (L * δ) := by ring
        linarith
      have hj2 : 2 * L ^ 2 - 2 * L * δ ≤ dist (P j) (P (j + 2)) ^ 2 / 2 := by
        have hc : (2 * L - δ) ^ 2 ≤ dist (P j) (P (j + 2)) ^ 2 :=
          pow_le_pow_left₀ h_jump_nn h_jump_lo 2
        have hsq : (2 * L - δ) ^ 2 = 4 * L ^ 2 - 4 * L * δ + δ ^ 2 := by ring
        have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
        linarith
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      dsimp only [eps0] at hprev ⊢
      linarith
  -- Sum the first differences from 0 to k - 1 by induction on k
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hstep := hdiff k hk
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hke : ((k : ℝ) + 1) * eps0 ≤ (2 * (k : ℝ) + 1) * eps0 :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) heps_nn
    have hexpand : ((k : ℝ) + 1) ^ 2 * (L ^ 2 - eps0) =
        (k : ℝ) ^ 2 * (L ^ 2 - eps0) + ((2 * (k : ℝ) + 1) * L ^ 2 - (2 * (k : ℝ) + 1) * eps0) := by
      ring
    linarith

/-- Explicit positive-distance corollary: if `L > 0`, `K ≥ 1`, and `δ > 0` is small enough
that `16 * K * L * √(L * δ) + 2 * L * δ < L²`, then `P K ≠ P 0`. -/
theorem broken_geodesic_ne_of_small_err {X : Type*} [MetricSpace X] (hcat : IsCAT0 X)
    {K : ℕ} (hK : 0 < K) (P : ℕ → X) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδL : δ ≤ L)
    (hsmall : 16 * (K : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ < L ^ 2)
    (h1 : ∀ j, j < K → |dist (P j) (P (j + 1)) - L| ≤ δ)
    (h2 : ∀ j, j + 1 < K → |dist (P j) (P (j + 2)) - 2 * L| ≤ δ) :
    P K ≠ P 0 := by
  have hlb := broken_geodesic_sq_lower hcat P hL hδ0 hδL h1 h2 K (le_refl K)
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hK)
  have hpos : 0 < dist (P 0) (P K) ^ 2 :=
    lt_of_lt_of_le (mul_pos hKpos (sub_pos.mpr hsmall)) hlb
  intro heq
  rw [heq, dist_self] at hpos
  norm_num at hpos

/-! ### Word bookkeeping for `a = s₁ s₂⁻¹` and `b = s₃ s₄⁻¹` -/

/-- Interpret a signed letter `(i, b) : Fin 2 × Bool` as a pair of indices `(p, q) : Fin 4 × Fin 4`
so that `s p * (s q)⁻¹` equals `a`, `a⁻¹`, `b`, or `b⁻¹`. -/
def letterPair : Fin 2 × Bool → Fin 4 × Fin 4
  | (⟨0, _⟩, true)  => (0, 1)
  | (⟨0, _⟩, false) => (1, 0)
  | (⟨1, _⟩, true)  => (2, 3)
  | (⟨1, _⟩, false) => (3, 2)

/-- Group element corresponding to a signed letter `(i, b)` under `a = s 0 * (s 1)⁻¹`,
`b = s 2 * (s 3)⁻¹`. -/
def letterElem {G : Type*} [Group G] (s : Fin 4 → G) (x : Fin 2 × Bool) : G :=
  s (letterPair x).1 * (s (letterPair x).2)⁻¹

theorem letterPair_ne (x : Fin 2 × Bool) : (letterPair x).1 ≠ (letterPair x).2 := by
  rcases x with ⟨⟨i, hi⟩, b⟩
  interval_cases i <;> cases b <;> simp [letterPair]

theorem letterPair_adjacent_ne {x y : Fin 2 × Bool} (h : ¬ (x.1 = y.1 ∧ x.2 = !y.2)) :
    (letterPair x).2 ≠ (letterPair y).1 := by
  rcases x with ⟨⟨i, hi⟩, bx⟩
  rcases y with ⟨⟨j, hj⟩, by_⟩
  interval_cases i <;> interval_cases j <;> cases bx <;> cases by_ <;> simp_all [letterPair]

theorem letterElem_eq_eval {G : Type*} [Group G] (s : Fin 4 → G) (x : Fin 2 × Bool) :
    letterElem s x =
      if x.2 then (if x.1 = 0 then s 0 * (s 1)⁻¹ else s 2 * (s 3)⁻¹)
      else (if x.1 = 0 then s 0 * (s 1)⁻¹ else s 2 * (s 3)⁻¹)⁻¹ := by
  rcases x with ⟨⟨i, hi⟩, b⟩
  interval_cases i <;> cases b <;> simp [letterElem, letterPair, mul_inv_rev]

theorem freeGroup_lift_mk_eq_word_prod {G : Type*} [Group G] (s : Fin 4 → G)
    (L : List (Fin 2 × Bool)) :
    FreeGroup.lift (fun i : Fin 2 => if i = 0 then s 0 * (s 1)⁻¹ else s 2 * (s 3)⁻¹) (FreeGroup.mk L) =
      (L.map (letterElem s)).prod := by
  induction L with
  | nil =>
    change FreeGroup.lift _ (1 : FreeGroup (Fin 2)) = 1
    exact map_one _
  | cons x xs ih =>
    have hcons : FreeGroup.mk (x :: xs) = FreeGroup.mk [x] * FreeGroup.mk xs := rfl
    rw [hcons, map_mul, List.map_cons, List.prod_cons, ih]
    congr 1
    rcases x with ⟨i, b⟩
    cases b
    · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [this, map_inv, FreeGroup.lift_apply_of, letterElem_eq_eval]
      simp
    · have : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [this, FreeGroup.lift_apply_of, letterElem_eq_eval]
      simp

theorem freeGroup_lift_eq_word_prod {G : Type*} [Group G] (s : Fin 4 → G)
    (w : FreeGroup (Fin 2)) :
    FreeGroup.lift (fun i : Fin 2 => if i = 0 then s 0 * (s 1)⁻¹ else s 2 * (s 3)⁻¹) w =
      (w.toWord.map (letterElem s)).prod := by
  have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  conv_lhs => rw [← hmk]
  exact freeGroup_lift_mk_eq_word_prod s w.toWord

/-- Reducedness of a list `L : List (Fin 2 × Bool)` implies consecutive letters do not cancel. -/
theorem reduced_adjacent_not_cancel {L : List (Fin 2 × Bool)} (hred : FreeGroup.IsReduced L)
    {i : ℕ} (hi : i + 1 < L.length) :
    ¬ ((L[i]'(Nat.lt_of_succ_lt hi)).1 = (L[i + 1]'hi).1 ∧
       (L[i]'(Nat.lt_of_succ_lt hi)).2 = !(L[i + 1]'hi).2) := by
  rw [FreeGroup.IsReduced] at hred
  have hchain := List.isChain_iff_getElem.mp hred i hi
  intro ⟨h1, h2⟩
  have h3 := hchain h1
  rw [h2] at h3
  cases (L[i + 1]'hi).2 <;> simp at h3

/-- Given a reduced word `w : FreeGroup (Fin 2)` and four elements `s : Fin 4 → G` whose
normalized distances `d(o, s_i • o)` are within `δ` of `L` and whose pairwise distances
`d(s_i • o, s_j • o)` (`i ≠ j`) and `d(o, s_i s_j⁻¹ • o)` (for `(0,1), (1,0), (2,3), (3,2)`)
are within `δ` of `2 * L`, if `w ≠ 1` and `FreeGroup.norm w ≤ N` and `δ` is small enough for
`K = 2 * N`, then `lift (a, b) w • o ≠ o`. -/
theorem word_ne_fix_of_close_distances {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) (s : Fin 4 → G) {N : ℕ} {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 ≤ δ) (hδL : δ ≤ L)
    (hsmall : 16 * ((2 * N : ℕ) : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ < L ^ 2)
    (hs1 : ∀ i : Fin 4, |dist o (s i • o) - L| ≤ δ)
    (hs2 : ∀ i j : Fin 4, i ≠ j → |dist (s i • o) (s j • o) - 2 * L| ≤ δ)
    (ha : |dist o ((s 0 * (s 1)⁻¹) • o) - 2 * L| ≤ δ)
    (hb : |dist o ((s 2 * (s 3)⁻¹) • o) - 2 * L| ≤ δ)
    {w : FreeGroup (Fin 2)} (hw : w ≠ 1) (hlen : FreeGroup.norm w ≤ N) :
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then s 0 * (s 1)⁻¹ else s 2 * (s 3)⁻¹) w) • o ≠ o := by
  let Lword := w.toWord
  let r := Lword.length
  have hr_pos : 0 < r := by
    have : FreeGroup.norm w ≠ 0 := mt FreeGroup.norm_eq_zero.mp hw
    exact Nat.pos_of_ne_zero this
  have hr_le : r ≤ N := hlen
  have h2r_le : 2 * r ≤ 2 * N := by omega
  -- Prefix product up to index i
  let pref : ℕ → G := fun i => ((Lword.take i).map (letterElem s)).prod
  -- Broken geodesic sequence P 0, ..., P (2*r)
  let P : ℕ → X := fun j =>
    if h : j / 2 < r then
      if j % 2 = 0 then pref (j / 2) • o
      else (pref (j / 2) * s (letterPair (Lword[j / 2]'h)).1) • o
    else pref r • o
  have hP0 : P 0 = o := by
    simp [P, hr_pos, pref]
  have hP2r : P (2 * r) = pref r • o := by
    simp [P]
  have hpref_r : pref r =
      FreeGroup.lift (fun i : Fin 2 => if i = 0 then s 0 * (s 1)⁻¹ else s 2 * (s 3)⁻¹) w := by
    rw [freeGroup_lift_eq_word_prod]
    dsimp only [pref, r, Lword]
    rw [List.take_length]
  have hpref_succ : ∀ i (hi : i < r), pref (i + 1) = pref i * letterElem s (Lword[i]'hi) := by
    intro i hi
    simp only [pref, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
  have hP_even : ∀ i, i ≤ r → P (2 * i) = pref i • o := by
    intro i hi
    by_cases hlt : i < r
    · have hdiv : (2 * i) / 2 = i := by omega
      have hmod : (2 * i) % 2 = 0 := by omega
      simp [P, hdiv, hlt, hmod]
    · have heq : i = r := by omega
      subst heq
      exact hP2r
  have hP_odd : ∀ i (hi : i < r),
      P (2 * i + 1) = (pref i * s (letterPair (Lword[i]'hi)).1) • o := by
    intro i hi
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hmod : (2 * i + 1) % 2 = 1 := by omega
    simp [P, hdiv, hi, hmod]
  -- Helper: dist (g • x) (g • y) = dist x y
  have hdist_smul : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y :=
    fun g x y => (hiso g).dist_eq x y
  -- Helper: letterElem distance bound for all 4 signed letters
  have hletter_dist : ∀ x : Fin 2 × Bool, |dist o (letterElem s x • o) - 2 * L| ≤ δ := by
    intro x
    rcases x with ⟨⟨i, hi⟩, b⟩
    interval_cases i <;> cases b
    · -- (0, false) = (s 1 * (s 0)⁻¹) = (s 0 * (s 1)⁻¹)⁻¹
      have hinv : dist o ((s 1 * (s 0)⁻¹) • o) = dist o ((s 0 * (s 1)⁻¹) • o) := by
        rw [← hdist_smul (s 0 * (s 1)⁻¹), ← mul_smul]
        have : (s 0 * (s 1)⁻¹) * (s 1 * (s 0)⁻¹) = 1 := by group
        rw [this, one_smul, dist_comm]
      simpa [letterElem, letterPair, hinv] using ha
    · simpa [letterElem, letterPair] using ha
    · have hinv : dist o ((s 3 * (s 2)⁻¹) • o) = dist o ((s 2 * (s 3)⁻¹) • o) := by
        rw [← hdist_smul (s 2 * (s 3)⁻¹), ← mul_smul]
        have : (s 2 * (s 3)⁻¹) * (s 3 * (s 2)⁻¹) = 1 := by group
        rw [this, one_smul, dist_comm]
      simpa [letterElem, letterPair, hinv] using hb
    · simpa [letterElem, letterPair] using hb
  -- Consecutive distances: |d(P j, P (j+1)) - L| ≤ δ
  have h1 : ∀ j, j < 2 * r → |dist (P j) (P (j + 1)) - L| ≤ δ := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have hi : i < r := by omega
      rw [hP_even i hi.le, hP_odd i hi, mul_smul, hdist_smul]
      exact hs1 _
    · have hi : i < r := by omega
      have h2i2 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
      rw [h2i2, hP_odd i hi, hP_even (i + 1) hi, hpref_succ i hi]
      have hrew : dist ((pref i * s (letterPair (Lword[i]'hi)).1) • o)
          ((pref i * letterElem s (Lword[i]'hi)) • o) =
          dist o (s (letterPair (Lword[i]'hi)).2 • o) := by
        unfold letterElem
        rw [← hdist_smul ((pref i * s (letterPair (Lword[i]'hi)).1)⁻¹)]
        rw [← mul_smul, ← mul_smul]
        have h1' : (pref i * s (letterPair (Lword[i]'hi)).1)⁻¹ *
            (pref i * s (letterPair (Lword[i]'hi)).1) = 1 := inv_mul_cancel _
        have h2' : (pref i * s (letterPair (Lword[i]'hi)).1)⁻¹ *
            (pref i * (s (letterPair (Lword[i]'hi)).1 * (s (letterPair (Lword[i]'hi)).2)⁻¹)) =
            (s (letterPair (Lword[i]'hi)).2)⁻¹ := by group
        rw [h1', h2', one_smul]
        rw [← hdist_smul (s (letterPair (Lword[i]'hi)).2), ← mul_smul, mul_inv_cancel,
          one_smul, dist_comm]
      rw [hrew]
      exact hs1 _
  -- Two-step distances: |d(P j, P (j+2)) - 2 * L| ≤ δ
  have h2 : ∀ j, j + 1 < 2 * r → |dist (P j) (P (j + 2)) - 2 * L| ≤ δ := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have hi : i < r := by omega
      have h2i2 : 2 * i + 2 = 2 * (i + 1) := by omega
      rw [h2i2, hP_even i hi.le, hP_even (i + 1) hi, hpref_succ i hi, mul_smul, hdist_smul]
      exact hletter_dist _
    · have hi1 : i + 1 < r := by omega
      have hi : i < r := Nat.lt_of_succ_lt hi1
      have h2i3 : 2 * i + 1 + 2 = 2 * (i + 1) + 1 := by omega
      rw [h2i3, hP_odd i hi, hP_odd (i + 1) hi1, hpref_succ i hi]
      have hrew : dist ((pref i * s (letterPair (Lword[i]'hi)).1) • o)
          ((pref i * letterElem s (Lword[i]'hi) * s (letterPair (Lword[i + 1]'hi1)).1) • o) =
          dist (s (letterPair (Lword[i]'hi)).2 • o)
            (s (letterPair (Lword[i + 1]'hi1)).1 • o) := by
        have hleft : pref i * s (letterPair (Lword[i]'hi)).1 =
            (pref i * letterElem s (Lword[i]'hi)) * s (letterPair (Lword[i]'hi)).2 := by
          unfold letterElem; group
        rw [hleft, mul_smul (pref i * letterElem s (Lword[i]'hi)),
          mul_smul (pref i * letterElem s (Lword[i]'hi)), hdist_smul]
      rw [hrew]
      have hne : (letterPair (Lword[i]'hi)).2 ≠ (letterPair (Lword[i + 1]'hi1)).1 :=
        letterPair_adjacent_ne (reduced_adjacent_not_cancel (FreeGroup.isReduced_toWord) hi1)
      exact hs2 _ _ hne
  -- Apply broken_geodesic_ne_of_small_err for K = 2 * r ≤ 2 * N
  have hsmall_r : 16 * ((2 * r : ℕ) : ℝ) * L * Real.sqrt (L * δ) + 2 * L * δ < L ^ 2 := by
    have hle : ((2 * r : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast h2r_le
    have hnn : 0 ≤ 16 * L * Real.sqrt (L * δ) := by positivity
    nlinarith
  have hne := broken_geodesic_ne_of_small_err hcat (by omega : 0 < 2 * r) P hL hδ0 hδL
    hsmall_r h1 h2
  rw [hP2r, hP0, hpref_r] at hne
  exact hne

end WeakTitsCAT0
