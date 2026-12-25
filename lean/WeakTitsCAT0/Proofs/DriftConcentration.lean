-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WeakTitsCAT0.Defs
public import WeakTitsCAT0.Proofs.BrokenGeodesic
public import Mathlib.Analysis.Subadditive

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drift Concentration for Finitely Supported Symmetric Random Walks and Proof of Proposition 6.1

Proves convergence in probability `(1/n) d(o, w_n • o) → ℓ` for any finitely supported
random walk on a group acting by isometries on a metric space, using subadditivity
(`Subadditive.tendsto_lim`), block-cutting Chebyshev variance bounds, and an elementary
expectation sandwich. Combined with `word_ne_fix_of_close_distances` and a 4-block union
bound under symmetry, this proves Proposition 6.1 unconditionally from Lean's standard axioms.
-/

@[expose] public section

namespace WeakTitsCAT0

section PathSums

variable {G : Type*} [Group G]

/-- Weight of a path taking values in any finite superset `S` of `μ.supp`. -/
def pathWeightOn (μ : FinSuppProb G) (S : Finset G) {n : ℕ} (v : Fin n → S) : ℝ :=
  ∏ i : Fin n, μ.weight (v i).1

/-- Probability of an event `E` on `n`-step paths in `S`. -/
noncomputable def pathProbOn (μ : FinSuppProb G) (S : Finset G) (n : ℕ)
    (E : (Fin n → S) → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ v : Fin n → S, if E v then pathWeightOn μ S v else 0

omit [Group G] in
theorem pathWeightOn_nonneg (μ : FinSuppProb G) (S : Finset G) {n : ℕ} (v : Fin n → S) :
    0 ≤ pathWeightOn μ S v :=
  Finset.prod_nonneg fun i _ => μ.nonneg (v i).1

omit [Group G] in
theorem sum_weight_of_subset (μ : FinSuppProb G) {S : Finset G} (hS : μ.supp ⊆ S) :
    ∑ g : S, μ.weight g.1 = 1 := by
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun g => μ.weight g)]
  rw [← μ.sum_eq_one]
  exact (Finset.sum_subset hS (fun g _ hg => μ.support_subset g hg)).symm

omit [Group G] in
theorem sum_pathWeightOn (μ : FinSuppProb G) {S : Finset G} (hS : μ.supp ⊆ S) (n : ℕ) :
    ∑ v : Fin n → S, pathWeightOn μ S v = 1 := by
  unfold pathWeightOn
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : S) => μ.weight x.1)]
  have hw := sum_weight_of_subset μ hS
  exact Finset.prod_eq_one fun _ _ => hw

omit [Group G] in
theorem sum_pathWeight (μ : FinSuppProb G) (n : ℕ) :
    ∑ v : Fin n → μ.supp, pathWeight μ v = 1 :=
  sum_pathWeightOn μ (Finset.Subset.refl _) n

theorem walkProd_cast {m n : ℕ} (h : m = n) (v : Fin m → G) :
    walkProd (fun i : Fin n => v (i.cast h.symm)) = walkProd v := by
  subst h; rfl

theorem walkProd_append {m n : ℕ} (u : Fin m → G) (w : Fin n → G) :
    walkProd (Fin.append u w) = walkProd u * walkProd w := by
  unfold walkProd
  rw [List.ofFn_fin_append, List.prod_append]

omit [Group G] in
theorem pathWeightOn_append (μ : FinSuppProb G) (S : Finset G) {m n : ℕ}
    (u : Fin m → S) (w : Fin n → S) :
    pathWeightOn μ S (Fin.append u w) = pathWeightOn μ S u * pathWeightOn μ S w := by
  unfold pathWeightOn
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl; intro i _; simp [Fin.append_left]
  · apply Finset.prod_congr rfl; intro j _; simp [Fin.append_right]

/-- Equivalence splitting `Fin (m + n) → α` into `(Fin m → α) × (Fin n → α)`. -/
def finAppendEquiv (m n : ℕ) (α : Type*) :
    (Fin m → α) × (Fin n → α) ≃ (Fin (m + n) → α) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun j => v (Fin.natAdd m j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv v := by
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]

/-- Equivalence splitting `Fin (q * k) → α` into `q` blocks `Fin q → (Fin k → α)`. -/
def finBlocksEquiv (q k : ℕ) (α : Type*) :
    (Fin q → (Fin k → α)) ≃ (Fin (q * k) → α) :=
  (Equiv.curry (Fin q) (Fin k) α).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl α))

/-- Equivalence splitting `Fin (q * k + r) → α` into `q` blocks of length `k` plus a remainder
of length `r`. -/
def blockDecompEquiv (q k r : ℕ) (α : Type*) :
    (Fin q → (Fin k → α)) × (Fin r → α) ≃ (Fin (q * k + r) → α) :=
  (Equiv.prodCongr (finBlocksEquiv q k α) (Equiv.refl _)).trans (finAppendEquiv (q * k) r α)

theorem walkProd_blocks {q k : ℕ} (u : Fin q → (Fin k → G)) :
    walkProd (finBlocksEquiv q k G u) = walkProd (fun j : Fin q => walkProd (u j)) := by
  induction q with
  | zero =>
    simp [walkProd]
  | succ q ih =>
    have hmul : (q + 1) * k = q * k + k := Nat.succ_mul q k
    have hstep : walkProd (finBlocksEquiv (q + 1) k G u) =
        walkProd (finBlocksEquiv q k G (fun j => u j.castSucc)) * walkProd (u (Fin.last q)) := by
      rw [← walkProd_cast hmul (finBlocksEquiv (q + 1) k G u)]
      have happ : (fun i : Fin (q * k + k) =>
          finBlocksEquiv (q + 1) k G u (i.cast hmul.symm)) =
          Fin.append (finBlocksEquiv q k G (fun j => u j.castSucc)) (u (Fin.last q)) := by
        ext i
        refine Fin.addCases ?_ ?_ i
        · intro a
          rw [Fin.append_left]
          change u (finProdFinEquiv.symm (a.castAdd k |>.cast hmul.symm)).1
              (finProdFinEquiv.symm (a.castAdd k |>.cast hmul.symm)).2 =
            u (finProdFinEquiv.symm a).1.castSucc (finProdFinEquiv.symm a).2
          have h1 : (finProdFinEquiv.symm (a.castAdd k |>.cast hmul.symm)).1 =
              (finProdFinEquiv.symm a).1.castSucc := by
            apply Fin.ext
            simp [finProdFinEquiv_symm_apply]
          have h2 : (finProdFinEquiv.symm (a.castAdd k |>.cast hmul.symm)).2 =
              (finProdFinEquiv.symm a).2 := by
            apply Fin.ext
            simp [finProdFinEquiv_symm_apply]
          rw [h1, h2]
        · intro b
          rw [Fin.append_right]
          change u (finProdFinEquiv.symm (Fin.natAdd (q * k) b |>.cast hmul.symm)).1
              (finProdFinEquiv.symm (Fin.natAdd (q * k) b |>.cast hmul.symm)).2 =
            u (Fin.last q) b
          have h1 : (finProdFinEquiv.symm (Fin.natAdd (q * k) b |>.cast hmul.symm)).1 =
              Fin.last q := by
            apply Fin.ext
            simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.val_cast, Fin.val_natAdd,
              Fin.val_last]
            have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
            rw [mul_comm q k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt b.2, add_zero]
          have h2 : (finProdFinEquiv.symm (Fin.natAdd (q * k) b |>.cast hmul.symm)).2 = b := by
            apply Fin.ext
            simp only [finProdFinEquiv_symm_apply, Fin.modNat, Fin.val_cast, Fin.val_natAdd]
            rw [mul_comm q k, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
          rw [h1, h2]
      rw [happ, walkProd_append]
    rw [hstep, ih (fun j => u j.castSucc)]
    unfold walkProd
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

omit [Group G] in
theorem pathWeightOn_blocks (μ : FinSuppProb G) (S : Finset G) {q k : ℕ}
    (u : Fin q → (Fin k → S)) :
    pathWeightOn μ S (finBlocksEquiv q k S u) = ∏ j : Fin q, pathWeightOn μ S (u j) := by
  unfold pathWeightOn
  rw [← Fintype.prod_prod_type']
  exact Equiv.prod_comp finProdFinEquiv.symm (fun p : Fin q × Fin k => μ.weight (u p.1 p.2).1)

/-- Changing the carrier `S ⊇ μ.supp` does not change `walkExpectedDist`. -/
theorem walkExpectedDist_eq_on {X : Type*} [MetricSpace X] [MulAction G X]
    (μ : FinSuppProb G) {S : Finset G} (hS : μ.supp ⊆ S) (o : X) (n : ℕ) :
    walkExpectedDist μ o n =
      ∑ v : Fin n → S, pathWeightOn μ S v * dist o ((walkProd (fun i => (v i).1)) • o) := by
  classical
  let emb : (Fin n → μ.supp) ↪ (Fin n → S) :=
    ⟨fun v i => ⟨(v i).1, hS (v i).2⟩, fun v₁ v₂ h => by
      funext i; exact Subtype.ext (congrArg (Subtype.val : S → G) (congrFun h i))⟩
  unfold walkExpectedDist
  have hmap : (∑ v : Fin n → μ.supp, pathWeight μ v * dist o ((walkProd (fun i => (v i).1)) • o)) =
      ∑ v ∈ Finset.univ.map emb, pathWeightOn μ S v * dist o ((walkProd (fun i => (v i).1)) • o) := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
  have hex : ∃ i : Fin n, (v i).1 ∉ μ.supp := by
    by_contra hall
    push Not at hall
    apply hv
    rw [Finset.mem_map]
    refine ⟨fun i => ⟨(v i).1, hall i⟩, Finset.mem_univ _, ?_⟩
    ext i; rfl
  obtain ⟨i, hi⟩ := hex
  have hzero : pathWeightOn μ S v = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (μ.support_subset _ hi)
  rw [hzero, zero_mul]

/-- Subadditivity of `walkExpectedDist μ o` for any isometric action. -/
theorem walkExpectedDist_subadditive {X : Type*} [MetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (μ : FinSuppProb G) (o : X) :
    Subadditive (walkExpectedDist μ o) := by
  intro m n
  unfold walkExpectedDist
  rw [← Equiv.sum_comp (finAppendEquiv m n μ.supp)]
  rw [Fintype.sum_prod_type]
  have hbound : ∀ (u : Fin m → μ.supp) (w : Fin n → μ.supp),
      pathWeight μ (Fin.append u w) *
        dist o ((walkProd (fun i => (Fin.append u w i).1)) • o) ≤
      pathWeight μ u * pathWeight μ w *
        (dist o ((walkProd (fun i => (u i).1)) • o) +
          dist o ((walkProd (fun j => (w j).1)) • o)) := by
    intro u w
    have hw : pathWeight μ (Fin.append u w) = pathWeight μ u * pathWeight μ w :=
      pathWeightOn_append μ μ.supp u w
    have hcomp : (fun i => (Fin.append u w i).1) =
        Fin.append (fun i => (u i).1) (fun j => (w j).1) := by
      ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.append_left, Fin.append_right]
    rw [hw, hcomp, walkProd_append, mul_smul]
    have htri : dist o ((walkProd fun i => (u i).1) • (walkProd fun j => (w j).1) • o) ≤
        dist o ((walkProd fun i => (u i).1) • o) +
          dist o ((walkProd fun j => (w j).1) • o) := by
      calc dist o ((walkProd fun i => (u i).1) • (walkProd fun j => (w j).1) • o)
          ≤ dist o ((walkProd fun i => (u i).1) • o) +
              dist ((walkProd fun i => (u i).1) • o)
                ((walkProd fun i => (u i).1) • (walkProd fun j => (w j).1) • o) :=
            dist_triangle _ _ _
        _ = dist o ((walkProd fun i => (u i).1) • o) +
              dist o ((walkProd fun j => (w j).1) • o) := by
            rw [(hiso _).dist_eq]
    exact mul_le_mul_of_nonneg_left htri
      (mul_nonneg (pathWeightOn_nonneg μ μ.supp u) (pathWeightOn_nonneg μ μ.supp w))
  calc ∑ u : Fin m → μ.supp, ∑ w : Fin n → μ.supp,
        pathWeight μ (Fin.append u w) *
          dist o ((walkProd (fun i => (Fin.append u w i).1)) • o)
      ≤ ∑ u : Fin m → μ.supp, ∑ w : Fin n → μ.supp,
          pathWeight μ u * pathWeight μ w *
            (dist o ((walkProd (fun i => (u i).1)) • o) +
              dist o ((walkProd (fun j => (w j).1)) • o)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => hbound u w
    _ = (∑ u : Fin m → μ.supp, pathWeight μ u * dist o ((walkProd (fun i => (u i).1)) • o)) *
          (∑ w : Fin n → μ.supp, pathWeight μ w) +
        (∑ u : Fin m → μ.supp, pathWeight μ u) *
          (∑ w : Fin n → μ.supp, pathWeight μ w * dist o ((walkProd (fun j => (w j).1)) • o)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
    _ = _ := by
        rw [sum_pathWeight μ n, sum_pathWeight μ m, mul_one, one_mul]

/-- Deterministic bound on path displacement in terms of `M = ∑ g ∈ μ.supp, d(o, g • o) + 1`. -/
theorem dist_walkProd_le {X : Type*} [MetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) {S : Finset G} {M : ℝ} (hM : ∀ g ∈ S, dist o (g • o) ≤ M) (_hM0 : 0 ≤ M)
    {n : ℕ} (v : Fin n → S) :
    dist o ((walkProd (fun i => (v i).1)) • o) ≤ (n : ℝ) * M := by
  induction n with
  | zero => simp [walkProd]
  | succ n ih =>
    unfold walkProd
    rw [List.ofFn_succ, List.prod_cons, mul_smul]
    calc dist o ((v 0).1 • (List.ofFn (fun i : Fin n => (v i.succ).1)).prod • o)
        ≤ dist o ((v 0).1 • o) +
            dist ((v 0).1 • o)
              ((v 0).1 • (List.ofFn (fun i : Fin n => (v i.succ).1)).prod • o) :=
          dist_triangle _ _ _
      _ = dist o ((v 0).1 • o) +
            dist o ((List.ofFn (fun i : Fin n => (v i.succ).1)).prod • o) := by
          rw [(hiso _).dist_eq]
      _ ≤ M + (n : ℝ) * M := add_le_add (hM _ (v 0).2) (ih (fun i => v i.succ))
      _ = ((n + 1 : ℕ) : ℝ) * M := by push_cast; ring

/-- Variance identity for `q` i.i.d. bounded random variables on a finite probability space. -/
theorem iid_sum_variance_le {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (Y : α → ℝ) (B : ℝ) (_hB : 0 ≤ B) (hY_nn : ∀ a, 0 ≤ Y a) (hY_le : ∀ a, Y a ≤ B)
    (q : ℕ) :
    let mean := ∑ a : α, w a * Y a
    ∑ u : Fin q → α, (∏ j : Fin q, w (u j)) * (∑ j : Fin q, (Y (u j) - mean)) ^ 2 ≤
      (q : ℝ) * B ^ 2 := by
  intro mean
  have hmean_zero : ∑ a : α, w a * (Y a - mean) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    ring
  have hmean_nn : 0 ≤ mean :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw_nn a) (hY_nn a)
  have hmean_le : mean ≤ B := by
    calc mean ≤ ∑ a : α, w a * B :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hY_le a) (hw_nn a)
      _ = (∑ a : α, w a) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hw_sum, one_mul]
  have hsq_le : ∀ a : α, (Y a - mean) ^ 2 ≤ B ^ 2 := by
    intro a
    have h1 : Y a - mean ≤ B := by linarith [hY_le a, hmean_nn]
    have h2 : -B ≤ Y a - mean := by linarith [hY_nn a, hmean_le]
    nlinarith
  -- Expand the square and swap sums
  have hexpand :
      ∑ u : Fin q → α, (∏ j : Fin q, w (u j)) * (∑ j : Fin q, (Y (u j) - mean)) ^ 2 =
      ∑ j₁ : Fin q, ∑ j₂ : Fin q,
        ∑ u : Fin q → α, (∏ j : Fin q, w (u j)) * ((Y (u j₁) - mean) * (Y (u j₂) - mean)) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Finset.sum_comm]
  rw [hexpand]
  -- Evaluate each (j₁, j₂) term using Fintype.prod_sum
  have hterm : ∀ j₁ j₂ : Fin q,
      ∑ u : Fin q → α, (∏ j : Fin q, w (u j)) * ((Y (u j₁) - mean) * (Y (u j₂) - mean)) =
        if j₁ = j₂ then ∑ a : α, w a * (Y a - mean) ^ 2 else 0 := by
    intro j₁ j₂
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [ite_true]
      let f : Fin q → α → ℝ := fun j a => if j = j₁ then w a * (Y a - mean) ^ 2 else w a
      have hprod : ∀ u : Fin q → α,
          (∏ j : Fin q, w (u j)) * ((Y (u j₁) - mean) * (Y (u j₁) - mean)) =
            ∏ j : Fin q, f j (u j) := by
        intro u
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        have hrest : ∏ j ∈ Finset.univ.erase j₁, f j (u j) =
            ∏ j ∈ Finset.univ.erase j₁, w (u j) :=
          Finset.prod_congr rfl fun j hj => by simp [f, (Finset.mem_erase.mp hj).1]
        rw [hrest]
        simp only [f, ite_true, sq]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
      have hrest : ∏ j ∈ Finset.univ.erase j₁, ∑ a : α, f j a = 1 :=
        Finset.prod_eq_one fun j hj => by simp [f, (Finset.mem_erase.mp hj).1, hw_sum]
      rw [hrest, mul_one]
      simp [f]
    · simp only [heq, ite_false]
      let f : Fin q → α → ℝ := fun j a =>
        if j = j₁ then w a * (Y a - mean)
        else if j = j₂ then w a * (Y a - mean)
        else w a
      have hprod : ∀ u : Fin q → α,
          (∏ j : Fin q, w (u j)) * ((Y (u j₁) - mean) * (Y (u j₂) - mean)) =
            ∏ j : Fin q, f j (u j) := by
        intro u
        have hmem2 : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        rw [← Finset.mul_prod_erase _ _ hmem2]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        rw [← Finset.mul_prod_erase _ _ hmem2]
        have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, f j (u j) =
            ∏ j ∈ (Finset.univ.erase j₁).erase j₂, w (u j) :=
          Finset.prod_congr rfl fun j hj => by
            have hj2 := (Finset.mem_erase.mp hj).1
            have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [f, hj1, hj2]
        rw [hrest]
        simp only [f, ite_true, Ne.symm heq, ite_false]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum f]
      exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [f, hmean_zero])
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hvar : ∑ a : α, w a * (Y a - mean) ^ 2 ≤ B ^ 2 := by
    calc ∑ a : α, w a * (Y a - mean) ^ 2
        ≤ ∑ a : α, w a * B ^ 2 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsq_le a) (hw_nn a)
      _ = (∑ a : α, w a) * B ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = B ^ 2 := by rw [hw_sum, one_mul]
  exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg q)

/-- Convergence in probability of `(1/n) d(o, w_n • o)` to the drift `ℓ`. -/
theorem tendsto_in_prob_walk_dist {X : Type*} [MetricSpace X] [MulAction G X]
    (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) (μ : FinSuppProb G) (S : Finset G) (hS : μ.supp ⊆ S)
    (ℓ : ℝ)
    (hℓ : Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ))
      Filter.atTop (nhds ℓ)) :
    ∀ ε > 0, ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      pathProbOn μ S n (fun v => |dist o ((walkProd (fun i => (v i).1)) • o) - (n : ℝ) * ℓ| >
        (n : ℝ) * ε) < η := by
  classical
  -- Establish subadditivity and that ℓ ≤ walkExpectedDist μ o n / n for all n ≥ 1
  have hsub : Subadditive (walkExpectedDist μ o) := walkExpectedDist_subadditive hiso μ o
  have hnn : ∀ n, 0 ≤ walkExpectedDist μ o n := fun n =>
    Finset.sum_nonneg fun v _ => mul_nonneg (pathWeightOn_nonneg μ μ.supp v) dist_nonneg
  have hbdd_range : BddBelow (Set.range fun n : ℕ => walkExpectedDist μ o n / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnn n) (Nat.cast_nonneg n)⟩
  have hlim_eq : ℓ = hsub.lim := tendsto_nhds_unique hℓ (hsub.tendsto_lim hbdd_range)
  have hℓ_le : ∀ n : ℕ, 0 < n → ℓ ≤ walkExpectedDist μ o n / (n : ℝ) := by
    intro n hn
    rw [hlim_eq]
    exact hsub.lim_le_div hbdd_range (by omega)
  have hℓ_nn : 0 ≤ ℓ :=
    ge_of_tendsto' hℓ fun n => div_nonneg (hnn n) (Nat.cast_nonneg n)
  -- Step bound M > 0
  let M : ℝ := ∑ g ∈ S, dist o (g • o) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ g ∈ S, dist o (g • o) := Finset.sum_nonneg fun _ _ => dist_nonneg
    linarith
  have hM_bound : ∀ g ∈ S, dist o (g • o) ≤ M := fun g hg => by
    have := Finset.single_le_sum (fun x _ => dist_nonneg (x := o) (y := x • o)) hg
    linarith
  -- Step 1: Upper tail goes to 0 for every ε > 0 and η > 0
  have hupper : ∀ ε > 0, ∀ η > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      pathProbOn μ S n (fun v => dist o ((walkProd (fun i => (v i).1)) • o) ≥
        (n : ℝ) * (ℓ + ε)) < η := by
    intro ε hε η hη
    -- Pick block size k ≥ 1 with a_k / k < ℓ + ε / 2
    have hev := (Metric.tendsto_atTop.mp hℓ) (ε / 2) (by positivity)
    obtain ⟨K₀, hK₀⟩ := hev
    let k := max K₀ 1
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hak_lt : walkExpectedDist μ o k / (k : ℝ) < ℓ + ε / 2 := by
      have := hK₀ k (le_max_left _ _)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    let ak := walkExpectedDist μ o k
    have hak_eq : ak = ∑ b : Fin k → S, pathWeightOn μ S b *
        dist o ((walkProd (fun i => (b i).1)) • o) :=
      walkExpectedDist_eq_on μ hS o k
    -- Choose N₁ large enough for both remainder control and Chebyshev bound
    obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (16 * M ^ 2 / (η * ε ^ 2))
    obtain ⟨N_rem, hN_rem⟩ := exists_nat_gt (4 * (k : ℝ) * M / ε)
    refine ⟨max (k * (Q₀ + 1)) (max N_rem 1), fun n hn => ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    let q := n / k
    let r := n % k
    have hqr : q * k + r = n := by
      rw [mul_comm]; exact Nat.div_add_mod n k
    have hq_ge : Q₀ + 1 ≤ q := by
      have hn1 : k * (Q₀ + 1) ≤ n := (le_max_left _ _).trans hn
      exact (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact hn1)
    have hq_pos : 0 < q := by omega
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hr_lt : r < k := Nat.mod_lt n hk_pos
    have hrem : (k : ℝ) * M ≤ (n : ℝ) * (ε / 4) := by
      have hn2 : (N_rem : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have h1 : 4 * (k : ℝ) * M / ε < (n : ℝ) := lt_of_lt_of_le hN_rem hn2
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    -- Reindex pathProbOn μ S n via blockDecompEquiv q k r S
    unfold pathProbOn
    have hcast_sum : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (P : (Fin m₂ → S) → Prop),
        letI := Classical.decPred P
        letI := Classical.decPred (fun v : Fin m₁ → S => P (fun i => v (i.cast hm.symm)))
        (∑ v : Fin m₂ → S, if P v then pathWeightOn μ S v else 0) =
        ∑ v : Fin m₁ → S,
          if P (fun i => v (i.cast hm.symm)) then pathWeightOn μ S v else 0 := by
      intro m₁ m₂ hm P; subst hm; rfl
    rw [hcast_sum (q * k + r) n hqr]
    rw [← Equiv.sum_comp (blockDecompEquiv q k r S)]
    rw [Fintype.sum_prod_type]
    -- On each (u, rem), if dist ≥ n*(ℓ+ε), then ∑ j, (Y (u j) - ak) ≥ q * (k * ε / 4)
    let Y : (Fin k → S) → ℝ := fun b => dist o ((walkProd (fun i => (b i).1)) • o)
    let t : ℝ := (k : ℝ) * ε / 4
    have ht_pos : 0 < t := by positivity
    have himp : ∀ (u : Fin q → (Fin k → S)) (rem : Fin r → S),
        dist o ((walkProd (fun i => (blockDecompEquiv q k r S (u, rem) (i.cast hqr.symm)).1)) • o) ≥
          (n : ℝ) * (ℓ + ε) →
        (q : ℝ) * t ≤ ∑ j : Fin q, (Y (u j) - ak) := by
      intro u rem hge
      -- Bound dist of full walk by sum of block dists + remainder dist
      have hprod_eq : walkProd (fun i => (blockDecompEquiv q k r S (u, rem) (i.cast hqr.symm)).1) =
          walkProd (fun j : Fin q => walkProd (fun i => (u j i).1)) *
            walkProd (fun i => (rem i).1) := by
        have h1 : walkProd (fun i => (blockDecompEquiv q k r S (u, rem) (i.cast hqr.symm)).1) =
            walkProd (fun i => (blockDecompEquiv q k r S (u, rem) i).1) :=
          walkProd_cast hqr (fun i => (blockDecompEquiv q k r S (u, rem) i).1)
        rw [h1]
        have h2 : (fun i => (blockDecompEquiv q k r S (u, rem) i).1) =
            Fin.append (finBlocksEquiv q k G (fun j i => (u j i).1))
              (fun i => (rem i).1) := by
          ext i
          refine Fin.addCases ?_ ?_ i
          · intro a
            simp [blockDecompEquiv, finAppendEquiv, finBlocksEquiv, Fin.append_left]
          · intro b
            simp [blockDecompEquiv, finAppendEquiv, Fin.append_right]
        rw [h2, walkProd_append, walkProd_blocks]
      have htri_q : ∀ (m : ℕ) (g : Fin m → G),
          dist o ((walkProd g) • o) ≤ ∑ j : Fin m, dist o (g j • o) := by
        intro m g
        induction m with
        | zero => simp [walkProd]
        | succ m ihm =>
          unfold walkProd
          rw [List.ofFn_succ, List.prod_cons, mul_smul, Fin.sum_univ_succ]
          calc dist o (g 0 • (List.ofFn (fun i : Fin m => g i.succ)).prod • o)
              ≤ dist o (g 0 • o) +
                  dist (g 0 • o) (g 0 • (List.ofFn (fun i : Fin m => g i.succ)).prod • o) :=
                dist_triangle _ _ _
            _ = dist o (g 0 • o) +
                  dist o ((List.ofFn (fun i : Fin m => g i.succ)).prod • o) := by
                rw [(hiso _).dist_eq]
            _ ≤ dist o (g 0 • o) + ∑ j : Fin m, dist o (g j.succ • o) :=
                add_le_add (le_refl _) (ihm (fun j => g j.succ))
      have hdist_le : dist o ((walkProd (fun i =>
            (blockDecompEquiv q k r S (u, rem) (i.cast hqr.symm)).1)) • o) ≤
          (∑ j : Fin q, Y (u j)) + (k : ℝ) * M := by
        rw [hprod_eq, mul_smul]
        have h1 : dist o ((walkProd fun j => walkProd fun i => (u j i).1) •
            (walkProd fun i => (rem i).1) • o) ≤
            dist o ((walkProd fun j => walkProd fun i => (u j i).1) • o) +
              dist o ((walkProd fun i => (rem i).1) • o) := by
          calc _ ≤ dist o ((walkProd fun j => walkProd fun i => (u j i).1) • o) +
                dist ((walkProd fun j => walkProd fun i => (u j i).1) • o)
                  ((walkProd fun j => walkProd fun i => (u j i).1) •
                    (walkProd fun i => (rem i).1) • o) := dist_triangle _ _ _
            _ = _ := by rw [(hiso _).dist_eq]
        have h2 := htri_q q (fun j => walkProd fun i => (u j i).1)
        have h3 := dist_walkProd_le hiso o hM_bound hM_pos.le rem
        have hrk : (r : ℝ) * M ≤ (k : ℝ) * M :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le) hM_pos.le
        linarith
      have hsum_sub : ∑ j : Fin q, (Y (u j) - ak) = (∑ j : Fin q, Y (u j)) - (q : ℝ) * ak := by
        simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hqk_le_n : (q : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
        have : q * k ≤ n := by omega
        exact_mod_cast this
      have hak_mul : ak < (k : ℝ) * (ℓ + ε / 2) := by
        have := (div_lt_iff₀ hkR_pos).mp hak_lt
        linarith
      have hqak : (q : ℝ) * ak ≤ (q : ℝ) * (k : ℝ) * (ℓ + ε / 2) := by nlinarith
      have hqkl : (q : ℝ) * (k : ℝ) * (ℓ + 3 * ε / 4) ≤ (n : ℝ) * (ℓ + 3 * ε / 4) :=
        mul_le_mul_of_nonneg_right hqk_le_n (by linarith)
      rw [hsum_sub]
      dsimp only [t]
      nlinarith
    -- Bound the sum using Chebyshev inequality
    have hstep1 :
        (∑ u : Fin q → (Fin k → S), ∑ rem : Fin r → S,
          if dist o ((walkProd (fun i => (blockDecompEquiv q k r S (u, rem) (i.cast hqr.symm)).1)) • o) ≥
              (n : ℝ) * (ℓ + ε)
          then pathWeightOn μ S (blockDecompEquiv q k r S (u, rem)) else 0) ≤
        ∑ u : Fin q → (Fin k → S),
          (∏ j : Fin q, pathWeightOn μ S (u j)) *
            ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hwt : ∀ rem : Fin r → S,
          pathWeightOn μ S (blockDecompEquiv q k r S (u, rem)) =
            (∏ j : Fin q, pathWeightOn μ S (u j)) * pathWeightOn μ S rem := fun rem => by
        change pathWeightOn μ S (Fin.append (finBlocksEquiv q k S u) rem) = _
        rw [pathWeightOn_append, pathWeightOn_blocks]
      have hrem_le : ∀ rem : Fin r → S,
          (if dist o ((walkProd (fun i => (blockDecompEquiv q k r S (u, rem) (i.cast hqr.symm)).1)) • o) ≥
              (n : ℝ) * (ℓ + ε)
          then pathWeightOn μ S (blockDecompEquiv q k r S (u, rem)) else 0) ≤
          ((∏ j : Fin q, pathWeightOn μ S (u j)) *
            ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2)) *
            pathWeightOn μ S rem := by
        intro rem
        have hpw_nn : 0 ≤ ∏ j : Fin q, pathWeightOn μ S (u j) :=
          Finset.prod_nonneg fun j _ => pathWeightOn_nonneg μ S (u j)
        have hrem_nn : 0 ≤ pathWeightOn μ S rem := pathWeightOn_nonneg μ S rem
        split_ifs with hcond
        · rw [hwt rem]
          have hge := himp u rem hcond
          have hqt_pos : 0 < (q : ℝ) * t := mul_pos hqR_pos ht_pos
          have hratio : 1 ≤ (∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2 := by
            rw [one_le_div (sq_pos_of_pos hqt_pos)]
            exact pow_le_pow_left₀ hqt_pos.le hge 2
          have hmul1 : (∏ j : Fin q, pathWeightOn μ S (u j)) ≤
              (∏ j : Fin q, pathWeightOn μ S (u j)) *
                ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2) :=
            le_mul_of_one_le_right hpw_nn hratio
          exact mul_le_mul_of_nonneg_right hmul1 hrem_nn
        · exact mul_nonneg (mul_nonneg hpw_nn (div_nonneg (sq_nonneg _) (sq_nonneg _))) hrem_nn
      calc ∑ rem : Fin r → S, _
          ≤ ∑ rem : Fin r → S,
              ((∏ j : Fin q, pathWeightOn μ S (u j)) *
                ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2)) *
                pathWeightOn μ S rem := Finset.sum_le_sum fun rem _ => hrem_le rem
        _ = ((∏ j : Fin q, pathWeightOn μ S (u j)) *
              ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2)) *
              ∑ rem : Fin r → S, pathWeightOn μ S rem := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [sum_pathWeightOn μ hS r, mul_one]
    have hvar := iid_sum_variance_le (pathWeightOn μ S)
      (fun b => pathWeightOn_nonneg μ S b) (sum_pathWeightOn μ hS k)
      Y ((k : ℝ) * M) (mul_nonneg hkR_pos.le hM_pos.le)
      (fun _ => dist_nonneg) (fun b => dist_walkProd_le hiso o hM_bound hM_pos.le b) q
    rw [← hak_eq] at hvar
    have hqt_pos : 0 < ((q : ℝ) * t) ^ 2 := sq_pos_of_pos (mul_pos hqR_pos ht_pos)
    have hstep2 :
        (∑ u : Fin q → (Fin k → S),
          (∏ j : Fin q, pathWeightOn μ S (u j)) *
            ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2)) ≤
        ((q : ℝ) * ((k : ℝ) * M) ^ 2) / ((q : ℝ) * t) ^ 2 := by
      have hfactor :
          (∑ u : Fin q → (Fin k → S),
            (∏ j : Fin q, pathWeightOn μ S (u j)) *
              ((∑ j : Fin q, (Y (u j) - ak)) ^ 2 / ((q : ℝ) * t) ^ 2)) =
          (∑ u : Fin q → (Fin k → S),
            (∏ j : Fin q, pathWeightOn μ S (u j)) * (∑ j : Fin q, (Y (u j) - ak)) ^ 2) /
            ((q : ℝ) * t) ^ 2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hfactor]
      exact div_le_div_of_nonneg_right hvar hqt_pos.le
    have hstep3 : ((q : ℝ) * ((k : ℝ) * M) ^ 2) / ((q : ℝ) * t) ^ 2 < η := by
      have hsimp : ((q : ℝ) * ((k : ℝ) * M) ^ 2) / ((q : ℝ) * t) ^ 2 =
          16 * M ^ 2 / ((q : ℝ) * ε ^ 2) := by
        dsimp only [t]
        field_simp [hqR_pos.ne', hkR_pos.ne', hε.ne']
        ring
      rw [hsimp, div_lt_iff₀ (mul_pos hqR_pos (sq_pos_of_pos hε))]
      have hq_gt : 16 * M ^ 2 / (η * ε ^ 2) < (q : ℝ) := by
        have : (Q₀ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : Q₀ < q)
        exact lt_trans hQ₀ this
      have h1 := (div_lt_iff₀ (mul_pos hη (sq_pos_of_pos hε))).mp hq_gt
      nlinarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hstep3
  -- Step 2: Combine upper tail with expectation sandwich for lower tail
  intro ε hε η hη
  let δ := ε * η / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := hupper ε hε (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hupper δ hδ_pos (ε * η / (4 * M)) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hp_hi_ε := hN₁ n hn1
  have hp_hi_δ := hN₂ n hn2
  -- Expectation sandwich for p_lo := P(d ≤ n*(ℓ - ε))
  let p_lo := pathProbOn μ S n (fun v => dist o ((walkProd (fun i => (v i).1)) • o) ≤
    (n : ℝ) * (ℓ - ε))
  let p_hi := pathProbOn μ S n (fun v => dist o ((walkProd (fun i => (v i).1)) • o) ≥
    (n : ℝ) * (ℓ + δ))
  have hpointwise : ∀ v : Fin n → S,
      pathWeightOn μ S v * dist o ((walkProd (fun i => (v i).1)) • o) ≤
      pathWeightOn μ S v * ((n : ℝ) * (ℓ + δ)) -
        ((n : ℝ) * (ε + δ)) *
          (if dist o ((walkProd (fun i => (v i).1)) • o) ≤ (n : ℝ) * (ℓ - ε)
           then pathWeightOn μ S v else 0) +
        ((n : ℝ) * M) *
          (if dist o ((walkProd (fun i => (v i).1)) • o) ≥ (n : ℝ) * (ℓ + δ)
           then pathWeightOn μ S v else 0) := by
    intro v
    have hpw := pathWeightOn_nonneg μ S v
    have hdist_ub := dist_walkProd_le hiso o hM_bound hM_pos.le v
    by_cases h1 : dist o ((walkProd (fun i => (v i).1)) • o) ≤ (n : ℝ) * (ℓ - ε)
    · have h2 : ¬ dist o ((walkProd (fun i => (v i).1)) • o) ≥ (n : ℝ) * (ℓ + δ) := by nlinarith
      simp only [h1, h2, ite_true, ite_false]
      nlinarith
    · simp only [h1, ite_false]
      by_cases h2 : dist o ((walkProd (fun i => (v i).1)) • o) ≥ (n : ℝ) * (ℓ + δ)
      · simp only [h2, ite_true]
        have hnn_nℓδ : 0 ≤ (n : ℝ) * (ℓ + δ) := by positivity
        nlinarith
      · simp only [h2, ite_false]
        push Not at h2
        nlinarith
  have hsum_ineq := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpointwise v
  rw [← walkExpectedDist_eq_on μ hS o n] at hsum_ineq
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_pathWeightOn μ hS n, one_mul] at hsum_ineq
  have hexp_lb : (n : ℝ) * ℓ ≤ walkExpectedDist μ o n := by
    have := (le_div_iff₀ hnR_pos).mp (hℓ_le n hn_pos)
    linarith
  have hplo_bound : (n : ℝ) * (ε + δ) * p_lo ≤ (n : ℝ) * δ + (n : ℝ) * M * p_hi := by
    change _ ≤ _ at hsum_ineq
    dsimp only [p_lo, p_hi, pathProbOn] at *
    linarith
  have hplo_lt : p_lo < η / 2 := by
    have h1 : (ε + δ) * p_lo ≤ δ + M * p_hi := by
      have : (n : ℝ) * ((ε + δ) * p_lo) ≤ (n : ℝ) * (δ + M * p_hi) := by linarith
      exact le_of_mul_le_mul_left this hnR_pos
    have h2 : M * p_hi < ε * η / 4 := by
      have h' := mul_lt_mul_of_pos_left hp_hi_δ hM_pos
      have heq : M * (ε * η / (4 * M)) = ε * η / 4 := by field_simp [hM_pos.ne']
      linarith
    have h3 : (ε + δ) * p_lo < ε * η / 2 := by dsimp only [δ] at *; linarith
    have h4 : 0 ≤ p_lo := Finset.sum_nonneg fun v _ => by
      split_ifs <;> [exact pathWeightOn_nonneg μ S v; exact le_refl 0]
    nlinarith
  -- Total two-sided tail ≤ p_lo + p_hi_ε < η / 2 + η / 2 = η
  have htwo_sided :
      pathProbOn μ S n (fun v => |dist o ((walkProd (fun i => (v i).1)) • o) - (n : ℝ) * ℓ| >
        (n : ℝ) * ε) ≤ p_lo +
      pathProbOn μ S n (fun v => dist o ((walkProd (fun i => (v i).1)) • o) ≥ (n : ℝ) * (ℓ + ε)) := by
    dsimp only [p_lo, pathProbOn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hpw := pathWeightOn_nonneg μ S v
    split_ifs with hgt hlo hhi
    · linarith
    · linarith
    · linarith
    · exfalso
      have h1 : dist o ((walkProd (fun i => (v i).1)) • o) - (n : ℝ) * ℓ > (n : ℝ) * ε ∨
          (n : ℝ) * ℓ - dist o ((walkProd (fun i => (v i).1)) • o) > (n : ℝ) * ε := by
        rcases lt_or_ge (dist o ((walkProd (fun i => (v i).1)) • o) - (n : ℝ) * ℓ) 0 with hneg | hpos
        · right; rw [abs_of_neg hneg] at hgt; linarith
        · left; rw [abs_of_nonneg hpos] at hgt; linarith
      rcases h1 with h1 | h1 <;> linarith
    · positivity
    · positivity
    · positivity
    · positivity
  linarith

/-- Proof of Proposition 6.1: positive drift of a finitely supported symmetric random walk
implies the existence of `a, b ∈ G` such that no nontrivial reduced word of length at most `N`
fixes the base point `o`. -/
theorem proposition_6_1_proof {X : Type*} [MetricSpace X] [MulAction G X]
    (hcat : IsCAT0 X) (hiso : ∀ g : G, Isometry (fun x : X => g • x))
    (o : X) (μ : FinSuppProb G) (hsym : μ.IsSymmetric)
    (ℓ : ℝ) (hℓ_pos : 0 < ℓ)
    (hℓ : Filter.Tendsto (fun n : ℕ => walkExpectedDist μ o n / (n : ℝ))
      Filter.atTop (nhds ℓ)) :
    ∀ N : ℕ, ∃ a b : G, ∀ w : FreeGroup (Fin 2), w ≠ 1 → FreeGroup.norm w ≤ N →
      (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b) w) • o ≠ o := by
  classical
  intro N
  -- Symmetrized finite support S so g ∈ S ↔ g⁻¹ ∈ S
  let S : Finset G := μ.supp ∪ μ.supp.image (·⁻¹)
  have hS_sub : μ.supp ⊆ S := Finset.subset_union_left
  have hS_inv : ∀ g : G, g ∈ S → g⁻¹ ∈ S := by
    intro g hg
    rcases Finset.mem_union.mp hg with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, h1, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hx
  -- Choose δ > 0 small enough for broken_geodesic with K = 2 * N and drift ℓ
  let C : ℝ := 16 * ((2 * N : ℕ) : ℝ) + 2
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min (ℓ / 2) (ℓ / (4 * C ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_ℓ : δ ≤ ℓ := (min_le_left _ _).trans (by linarith)
  have hsmall_base : 16 * ((2 * N : ℕ) : ℝ) * ℓ * Real.sqrt (ℓ * δ) + 2 * ℓ * δ < ℓ ^ 2 := by
    have hδ1 : δ ≤ ℓ / (4 * C ^ 2) := min_le_right _ _
    have hsq : Real.sqrt (ℓ * δ) ≤ ℓ / (2 * C) := by
      have h1 : ℓ * δ ≤ (ℓ / (2 * C)) ^ 2 := by
        have : (ℓ / (2 * C)) ^ 2 = ℓ * (ℓ / (4 * C ^ 2)) := by field_simp [hC_pos.ne']; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hδ1 hℓ_pos.le
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hterm1 : 16 * ((2 * N : ℕ) : ℝ) * ℓ * Real.sqrt (ℓ * δ) ≤
        16 * ((2 * N : ℕ) : ℝ) * ℓ * (ℓ / (2 * C)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hterm2 : 2 * ℓ * δ ≤ 2 * ℓ * (ℓ / (2 * C)) := by
      have hC1 : 1 ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ 16 * ((2 * N : ℕ) : ℝ) by positivity]
      have h2C : ℓ / (4 * C ^ 2) ≤ ℓ / (2 * C) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2C_le : 2 * C ≤ 4 * C ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left h2C_le hℓ_pos.le
      exact mul_le_mul_of_nonneg_left (hδ1.trans h2C) (by positivity)
    have hsum : 16 * ((2 * N : ℕ) : ℝ) * ℓ * (ℓ / (2 * C)) + 2 * ℓ * (ℓ / (2 * C)) = ℓ ^ 2 / 2 := by
      dsimp only [C]; field_simp [hC_pos.ne']
    linarith [sq_pos_of_pos hℓ_pos]
  -- Pick m ≥ 1 so that both m-step and 2m-step concentrations have failure prob < 1 / 20
  obtain ⟨N₀, hN₀⟩ := tendsto_in_prob_walk_dist hiso o μ S hS_sub ℓ hℓ (δ / 2) (by positivity)
    (1 / 20) (by norm_num)
  let m := max N₀ 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hpm : pathProbOn μ S m
      (fun v => |dist o ((walkProd (fun i => (v i).1)) • o) - (m : ℝ) * ℓ| > (m : ℝ) * (δ / 2)) < 1 / 20 :=
    hN₀ m (le_max_left _ _)
  have hp2m : pathProbOn μ S (m + m)
      (fun v => |dist o ((walkProd (fun i => (v i).1)) • o) - ((m + m : ℕ) : ℝ) * ℓ| >
        ((m + m : ℕ) : ℝ) * (δ / 2)) < 1 / 20 :=
    hN₀ (m + m) (by omega)
  -- Reverse-inverse involution on Fin m → S
  let revInv : (Fin m → S) ≃ (Fin m → S) :=
    { toFun := fun v i => ⟨((v (Fin.rev i)).1)⁻¹, hS_inv _ (v (Fin.rev i)).2⟩
      invFun := fun v i => ⟨((v (Fin.rev i)).1)⁻¹, hS_inv _ (v (Fin.rev i)).2⟩
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have hrevInv_prod : ∀ v : Fin m → S,
      walkProd (fun i => (revInv v i).1) = (walkProd (fun i => (v i).1))⁻¹ := by
    intro v
    unfold walkProd
    have hlist : List.ofFn (fun i : Fin m => (revInv v i).1) =
        (List.ofFn (fun i : Fin m => (v i).1)).reverse.map (·⁻¹) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_reverse, List.length_ofFn,
          revInv, Equiv.coe_fn_mk, Fin.rev]
        have hidx : (⟨m - (i + 1), by simp at hi1; omega⟩ : Fin m) =
            ⟨m - 1 - i, by simp at hi1; omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]
    rw [hlist, List.map_reverse, List.prod_inv_reverse]
  have hrevInv_wt : ∀ v : Fin m → S, pathWeightOn μ S (revInv v) = pathWeightOn μ S v := by
    intro v
    unfold pathWeightOn
    have h1 : ∏ i : Fin m, μ.weight (revInv v i).1 =
        ∏ i : Fin m, μ.weight (v (Fin.rev i)).1 :=
      Finset.prod_congr rfl fun i _ => hsym _
    rw [h1]
    exact Equiv.prod_comp Fin.revPerm (fun i => μ.weight (v i).1)
  -- Product probability space of 4 independent m-step paths: Ω = Fin 4 → (Fin m → S)
  let W4 : (Fin 4 → (Fin m → S)) → ℝ := fun u => ∏ i : Fin 4, pathWeightOn μ S (u i)
  have hW4_nn : ∀ u, 0 ≤ W4 u := fun u => Finset.prod_nonneg fun i _ => pathWeightOn_nonneg μ S (u i)
  have hW4_sum : ∑ u : Fin 4 → (Fin m → S), W4 u = 1 := by
    dsimp only [W4]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (v : Fin m → S) => pathWeightOn μ S v)]
    simp [sum_pathWeightOn μ hS_sub m]
  let wOf : (Fin m → S) → G := fun v => walkProd (fun i => (v i).1)
  -- Marginal bound for single coordinate i : Fin 4
  have hmarg1 : ∀ i : Fin 4,
      (∑ u : Fin 4 → (Fin m → S),
        if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0) < 1 / 20 := by
    intro i
    have hsum_eq :
        (∑ u : Fin 4 → (Fin m → S),
          if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0) =
        pathProbOn μ S m (fun v => |dist o (wOf v • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ) := by
      let f : Fin 4 → (Fin m → S) → ℝ := fun j v =>
        if j = i then (if |dist o (wOf v • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then pathWeightOn μ S v else 0)
        else pathWeightOn μ S v
      have hpt : ∀ u : Fin 4 → (Fin m → S),
          (if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0) =
            ∏ j : Fin 4, f j (u j) := by
        intro u
        dsimp only [W4]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest : ∏ j ∈ Finset.univ.erase i, f j (u j) =
            ∏ j ∈ Finset.univ.erase i, pathWeightOn μ S (u j) :=
          Finset.prod_congr rfl fun j hj => by simp [f, (Finset.mem_erase.mp hj).1]
        rw [hrest]
        simp only [f, ite_true]
        split_ifs <;> ring
      simp_rw [hpt]
      rw [← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, ∑ v : Fin m → S, f j v = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp [f, (Finset.mem_erase.mp hj).1, sum_pathWeightOn μ hS_sub m]
      rw [hrest, mul_one]
      simp [f, pathProbOn]
    rw [hsum_eq]
    have hle : pathProbOn μ S m (fun v => |dist o (wOf v • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ) ≤
        pathProbOn μ S m (fun v => |dist o (wOf v • o) - (m : ℝ) * ℓ| > (m : ℝ) * (δ / 2)) := by
      unfold pathProbOn
      refine Finset.sum_le_sum fun v _ => ?_
      have hpw := pathWeightOn_nonneg μ S v
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2; linarith [mul_pos hmR_pos hδ_pos]
      · exact hpw
      · exact le_refl _
    exact lt_of_le_of_lt hle hpm
  -- Marginal bound for any two distinct coordinates i ≠ j with optional inversion on left/right
  have hmarg2 : ∀ (i j : Fin 4) (hij : i ≠ j) (invL invR : Bool),
      let elem : (Fin m → S) → (Fin m → S) → G := fun v₁ v₂ =>
        (if invL then (wOf v₁)⁻¹ else wOf v₁) * (if invR then (wOf v₂)⁻¹ else wOf v₂)
      (∑ u : Fin 4 → (Fin m → S),
        if |dist o (elem (u i) (u j) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ then W4 u else 0) < 1 / 20 := by
    intro i j hij invL invR elem
    -- First marginalize out the other 2 coordinates of Fin 4
    let E2 : (Fin m → S) → (Fin m → S) → Prop :=
      fun v₁ v₂ => |dist o (elem v₁ v₂ • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
    have hsum_pair :
        (∑ u : Fin 4 → (Fin m → S), if E2 (u i) (u j) then W4 u else 0) =
        ∑ v₁ : Fin m → S, ∑ v₂ : Fin m → S,
          if E2 v₁ v₂ then pathWeightOn μ S v₁ * pathWeightOn μ S v₂ else 0 := by
      -- Split Fin 4 → α by evaluating at i and j
      have hrest_sum : ∀ (v₁ v₂ : Fin m → S),
          (∑ u ∈ Finset.univ.filter (fun u : Fin 4 → (Fin m → S) => u i = v₁ ∧ u j = v₂), W4 u) =
            pathWeightOn μ S v₁ * pathWeightOn μ S v₂ := by
        intro v₁ v₂
        let f : Fin 4 → (Fin m → S) → ℝ := fun k v =>
          if k = i then (if v = v₁ then pathWeightOn μ S v else 0)
          else if k = j then (if v = v₂ then pathWeightOn μ S v else 0)
          else pathWeightOn μ S v
        have h1 :
            (∑ u ∈ Finset.univ.filter (fun u : Fin 4 → (Fin m → S) => u i = v₁ ∧ u j = v₂), W4 u) =
            ∑ u : Fin 4 → (Fin m → S), ∏ k : Fin 4, f k (u k) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
          dsimp only [W4]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (u k) =
              ∏ k ∈ (Finset.univ.erase i).erase j, pathWeightOn μ S (u k) :=
            Finset.prod_congr rfl fun k hk => by
              have hkj := (Finset.mem_erase.mp hk).1
              have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [f, hki, hkj]
          rw [hrest]
          simp only [f, ite_true, hij.symm, ite_false]
          by_cases hi1 : u i = v₁ <;> by_cases hj2 : u j = v₂ <;> simp [hi1, hj2]
        rw [h1, ← Fintype.prod_sum f]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase _ _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ v : Fin m → S, f k v = 1 :=
          Finset.prod_eq_one fun k hk => by
            have hkj := (Finset.mem_erase.mp hk).1
            have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [f, hki, hkj, sum_pathWeightOn μ hS_sub m]
        rw [hrest, mul_one]
        simp [f, hij.symm]
      calc (∑ u : Fin 4 → (Fin m → S), if E2 (u i) (u j) then W4 u else 0)
          = ∑ p : (Fin m → S) × (Fin m → S),
              ∑ u ∈ Finset.univ.filter (fun u : Fin 4 → (Fin m → S) => (u i, u j) = p),
                if E2 (u i) (u j) then W4 u else 0 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => (u i, u j))
              (fun _ _ => Finset.mem_univ _)]
        _ = ∑ v₁ : Fin m → S, ∑ v₂ : Fin m → S,
              if E2 v₁ v₂ then pathWeightOn μ S v₁ * pathWeightOn μ S v₂ else 0 := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro v₁ _
            apply Finset.sum_congr rfl; intro v₂ _
            have hfilt : Finset.univ.filter (fun u : Fin 4 → (Fin m → S) => (u i, u j) = (v₁, v₂)) =
                Finset.univ.filter (fun u : Fin 4 → (Fin m → S) => u i = v₁ ∧ u j = v₂) := by
              ext u; simp
            rw [hfilt]
            have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin 4 → (Fin m → S) => u i = v₁ ∧ u j = v₂),
                (if E2 (u i) (u j) then W4 u else 0) = if E2 v₁ v₂ then W4 u else 0 := by
              intro u hu
              rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2⟩
              rw [h1, h2]
            rw [Finset.sum_congr rfl hconst]
            by_cases hE : E2 v₁ v₂
            · simp [hE, hrest_sum v₁ v₂]
            · simp [hE]
    rw [hsum_pair]
    -- Apply revInv on left/right if invL/invR is true, then combine into Fin (m + m) → S
    let eL : (Fin m → S) ≃ (Fin m → S) := if invL then revInv else Equiv.refl _
    let eR : (Fin m → S) ≃ (Fin m → S) := if invR then revInv else Equiv.refl _
    have heL_prod : ∀ v, wOf (eL v) = if invL then (wOf v)⁻¹ else wOf v := by
      intro v; cases invL <;> simp [eL, wOf, hrevInv_prod]
    have heR_prod : ∀ v, wOf (eR v) = if invR then (wOf v)⁻¹ else wOf v := by
      intro v; cases invR <;> simp [eR, wOf, hrevInv_prod]
    have heL_wt : ∀ v, pathWeightOn μ S (eL v) = pathWeightOn μ S v := by
      intro v; cases invL <;> simp [eL, hrevInv_wt]
    have heR_wt : ∀ v, pathWeightOn μ S (eR v) = pathWeightOn μ S v := by
      intro v; cases invR <;> simp [eR, hrevInv_wt]
    have hreidx :
        (∑ v₁ : Fin m → S, ∑ v₂ : Fin m → S,
          if E2 v₁ v₂ then pathWeightOn μ S v₁ * pathWeightOn μ S v₂ else 0) =
        pathProbOn μ S (m + m)
          (fun v => |dist o ((walkProd (fun i => (v i).1)) • o) - ((m + m : ℕ) : ℝ) * ℓ| >
            ((m + m : ℕ) : ℝ) * (δ / 2)) := by
      unfold pathProbOn
      rw [← Equiv.sum_comp ((Equiv.prodCongr eL eR).trans (finAppendEquiv m m S))]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro v₁ _
      apply Finset.sum_congr rfl; intro v₂ _
      have hwt : pathWeightOn μ S (Fin.append (eL v₁) (eR v₂)) =
          pathWeightOn μ S v₁ * pathWeightOn μ S v₂ := by
        rw [pathWeightOn_append, heL_wt, heR_wt]
      have hwp : walkProd (fun k => (Fin.append (eL v₁) (eR v₂) k).1) = elem v₁ v₂ := by
        have hcomp : (fun k => (Fin.append (eL v₁) (eR v₂) k).1) =
            Fin.append (fun k => (eL v₁ k).1) (fun k => (eR v₂ k).1) := by
          ext k
          refine Fin.addCases ?_ ?_ k
          · intro a; simp [Fin.append_left]
          · intro b
            rw [Fin.append_right, Fin.append_right]
        rw [hcomp, walkProd_append]
        exact congrArg₂ (· * ·) (heL_prod v₁) (heR_prod v₂)
      have h2m : ((m + m : ℕ) : ℝ) * ℓ = 2 * ((m : ℝ) * ℓ) := by push_cast; ring
      have h2md : ((m + m : ℕ) : ℝ) * (δ / 2) = (m : ℝ) * δ := by push_cast; ring
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, finAppendEquiv,
        Equiv.coe_fn_mk, hwt, hwp, h2m, h2md, E2]
    rw [hreidx]
    exact hp2m
  -- Union bound over 4 + 12 + 2 = 18 bad events (total prob < 18 / 20 < 1)
  let bad : (Fin 4 → (Fin m → S)) → Prop := fun u =>
    (∃ i : Fin 4, |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ) ∨
    (∃ i j : Fin 4, i ≠ j ∧ |dist (wOf (u i) • o) (wOf (u j) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ) ∨
    |dist o ((wOf (u 0) * (wOf (u 1))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ ∨
    |dist o ((wOf (u 2) * (wOf (u 3))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
  have hbad_lt : (∑ u : Fin 4 → (Fin m → S), if bad u then W4 u else 0) < 1 := by
    have hpt : ∀ u : Fin 4 → (Fin m → S),
        (if bad u then W4 u else 0) ≤
        (∑ i : Fin 4, if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0) +
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
          if |dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
          then W4 u else 0) +
        (if |dist o ((wOf (u 0) * (wOf (u 1))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
         then W4 u else 0) +
        (if |dist o ((wOf (u 2) * (wOf (u 3))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
         then W4 u else 0) := by
      intro u
      have hw := hW4_nn u
      have hnn1 : 0 ≤ ∑ i : Fin 4,
          if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have hnn2 : 0 ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
          if |dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
          then W4 u else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      have hnn3 : 0 ≤ if |dist o ((wOf (u 0) * (wOf (u 1))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
          then W4 u else 0 := by split_ifs <;> linarith
      have hnn4 : 0 ≤ if |dist o ((wOf (u 2) * (wOf (u 3))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
          then W4 u else 0 := by split_ifs <;> linarith
      by_cases hb : bad u
      · simp only [hb, ite_true]
        rcases hb with ⟨i, hi⟩ | ⟨i, j, hij, hij_gt⟩ | ha_gt | hb_gt
        · have hle : W4 u ≤ ∑ i' : Fin 4,
              if |dist o (wOf (u i') • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0 := by
            have := Finset.single_le_sum (s := Finset.univ)
              (f := fun i' => if |dist o (wOf (u i') • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else 0)
              (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ i)
            simpa only [hi, ite_true] using this
          linarith
        · have hdist_eq : dist (wOf (u i) • o) (wOf (u j) • o) =
              dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) := by
            rw [← (hiso (wOf (u i))⁻¹).dist_eq, ← mul_smul, ← mul_smul, inv_mul_cancel, one_smul]
          rw [hdist_eq] at hij_gt
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
          have hinner : W4 u ≤ ∑ j' ∈ Finset.univ.erase i,
              if |dist o (((wOf (u i))⁻¹ * wOf (u j')) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
              then W4 u else 0 := by
            have := Finset.single_le_sum (s := Finset.univ.erase i)
              (f := fun j' => if |dist o (((wOf (u i))⁻¹ * wOf (u j')) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
                then W4 u else 0)
              (fun _ _ => by split_ifs <;> linarith) hj_mem
            simpa only [hij_gt, ite_true] using this
          have houter : (∑ j' ∈ Finset.univ.erase i,
              if |dist o (((wOf (u i))⁻¹ * wOf (u j')) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
              then W4 u else 0) ≤
              ∑ i' : Fin 4, ∑ j' ∈ Finset.univ.erase i',
              if |dist o (((wOf (u i'))⁻¹ * wOf (u j')) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
              then W4 u else 0 :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun i' => ∑ j' ∈ Finset.univ.erase i',
                if |dist o (((wOf (u i'))⁻¹ * wOf (u j')) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
                then W4 u else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
              (Finset.mem_univ i)
          linarith
        · simp only [ha_gt, ite_true]; linarith
        · simp only [hb_gt, ite_true]; linarith
      · simp only [hb, ite_false]; linarith
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
    simp only [Finset.sum_add_distrib] at hsum_le
    have h1 : (∑ u : Fin 4 → (Fin m → S), ∑ i : Fin 4,
        if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else (0 : ℝ)) < 4 * (1 / 20) := by
      rw [Finset.sum_comm]
      calc (∑ i : Fin 4, ∑ u : Fin 4 → (Fin m → S),
            if |dist o (wOf (u i) • o) - (m : ℝ) * ℓ| > (m : ℝ) * δ then W4 u else (0 : ℝ))
          < ∑ _i : Fin 4, (1 / 20 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hmarg1 i
        _ = 4 * (1 / 20) := by norm_num
    have h2 : (∑ u : Fin 4 → (Fin m → S), ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
        if |dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
        then W4 u else (0 : ℝ)) < 12 * (1 / 20) := by
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin 4,
          (∑ u : Fin 4 → (Fin m → S), ∑ j ∈ Finset.univ.erase i,
            if |dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
            then W4 u else (0 : ℝ)) < 3 * (1 / 20) := by
        intro i
        rw [Finset.sum_comm]
        have hne : (Finset.univ.erase i).Nonempty := by
          have hcard : (Finset.univ.erase i).card = 3 := by simp
          exact Finset.card_pos.mp (by omega)
        calc (∑ j ∈ Finset.univ.erase i, ∑ u : Fin 4 → (Fin m → S),
              if |dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
              then W4 u else (0 : ℝ))
            < ∑ _j ∈ Finset.univ.erase i, (1 / 20 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne fun j hj => by
                have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
                simpa using hmarg2 i j hij true false
          _ = 3 * (1 / 20) := by simp
      calc (∑ i : Fin 4, ∑ u : Fin 4 → (Fin m → S), ∑ j ∈ Finset.univ.erase i,
            if |dist o (((wOf (u i))⁻¹ * wOf (u j)) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
            then W4 u else (0 : ℝ))
          < ∑ _i : Fin 4, (3 * (1 / 20) : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hinner i
        _ = 12 * (1 / 20) := by norm_num
    have h3 : (∑ u : Fin 4 → (Fin m → S),
        if |dist o ((wOf (u 0) * (wOf (u 1))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
        then W4 u else 0) < 1 / 20 := by
      simpa using hmarg2 0 1 (by decide) false true
    have h4 : (∑ u : Fin 4 → (Fin m → S),
        if |dist o ((wOf (u 2) * (wOf (u 3))⁻¹) • o) - 2 * ((m : ℝ) * ℓ)| > (m : ℝ) * δ
        then W4 u else 0) < 1 / 20 := by
      simpa using hmarg2 2 3 (by decide) false true
    linarith
  -- Therefore there exists u₀ with ¬ bad u₀
  have hex_good : ∃ u₀ : Fin 4 → (Fin m → S), ¬ bad u₀ := by
    by_contra hall
    push Not at hall
    have heq : (∑ u : Fin 4 → (Fin m → S), if bad u then W4 u else 0) = 1 := by
      rw [← hW4_sum]
      exact Finset.sum_congr rfl fun u _ => by simp only [hall u, ite_true]
    linarith
  obtain ⟨u₀, hgood⟩ := hex_good
  let s : Fin 4 → G := fun i => wOf (u₀ i)
  refine ⟨s 0 * (s 1)⁻¹, s 2 * (s 3)⁻¹, fun w hw hlen => ?_⟩
  have hsmall_m :
      16 * ((2 * N : ℕ) : ℝ) * ((m : ℝ) * ℓ) * Real.sqrt (((m : ℝ) * ℓ) * ((m : ℝ) * δ)) +
        2 * ((m : ℝ) * ℓ) * ((m : ℝ) * δ) < ((m : ℝ) * ℓ) ^ 2 := by
    have hsq : Real.sqrt (((m : ℝ) * ℓ) * ((m : ℝ) * δ)) = (m : ℝ) * Real.sqrt (ℓ * δ) := by
      have : ((m : ℝ) * ℓ) * ((m : ℝ) * δ) = (m : ℝ) ^ 2 * (ℓ * δ) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmR_pos.le]
    rw [hsq]
    have hfact :
        16 * ((2 * N : ℕ) : ℝ) * ((m : ℝ) * ℓ) * ((m : ℝ) * Real.sqrt (ℓ * δ)) +
          2 * ((m : ℝ) * ℓ) * ((m : ℝ) * δ) =
        (m : ℝ) ^ 2 * (16 * ((2 * N : ℕ) : ℝ) * ℓ * Real.sqrt (ℓ * δ) + 2 * ℓ * δ) := by ring
    rw [hfact, mul_pow]
    exact mul_lt_mul_of_pos_left hsmall_base (sq_pos_of_pos hmR_pos)
  dsimp only [bad] at hgood
  push Not at hgood
  exact word_ne_fix_of_close_distances hcat hiso o s
    (mul_pos hmR_pos hℓ_pos) (mul_nonneg hmR_pos.le hδ_pos.le)
    (mul_le_mul_of_nonneg_left hδ_le_ℓ hmR_pos.le)
    hsmall_m hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2 hw hlen

end PathSums

end WeakTitsCAT0
