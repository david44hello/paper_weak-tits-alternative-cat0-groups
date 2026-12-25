-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Tactic.FinCases
public import WeakTitsCAT0.Stage2Defs
public import WeakTitsCAT0.Proofs.VisualBoundary

/-!
# Section 4.2: Rank-One Isometries and Ping-Pong (Lemma 4.2)

Formalizes Lemma 4.2 of the paper: if `G` acts by isometries on a proper CAT(0) space `Y`,
contains a rank-one isometry `g`, and no finite-index subgroup of `G` fixes a point of `∂Y`,
then `G` contains a nonabelian free subgroup `F₂`.
Uses B. H. Neumann's coset cover theorem (`Mathlib.GroupTheory.CosetCover`) and Ballmann's
north-south dynamics (`Section4PublishedInputs.ballmann_north_south`).
-/

@[expose] public section

namespace WeakTitsCAT0.Stage2

open scoped Pointwise

universe u

/-- Elementary ping-pong lemma for `FreeGroup (Fin 2)` on four subsets avoiding a base point `E`. -/
lemma rankone_pingPong_injective {G α : Type*} [Group G]
    (act : G → α → α) (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (a b : G) (E : α) (U₁ U₂ U₃ U₄ : Set α)
    (hE₁ : E ∉ U₁) (hE₂ : E ∉ U₂) (hE₃ : E ∉ U₃) (hE₄ : E ∉ U₄)
    (ha : ∀ x, x = E ∨ x ∈ U₁ ∨ x ∈ U₃ ∨ x ∈ U₄ → act a x ∈ U₁)
    (ha' : ∀ x, x = E ∨ x ∈ U₂ ∨ x ∈ U₃ ∨ x ∈ U₄ → act a⁻¹ x ∈ U₂)
    (hb : ∀ x, x = E ∨ x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ U₃ → act b x ∈ U₃)
    (hb' : ∀ x, x = E ∨ x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ U₄ → act b⁻¹ x ∈ U₄) :
    Function.Injective (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b)) := by
  let φ : FreeGroup (Fin 2) →* G := FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b)
  let letter : Fin 2 × Bool → G := fun p =>
    match p with
    | (0, true) => a
    | (0, false) => a⁻¹
    | (1, true) => b
    | (1, false) => b⁻¹
  let target : Fin 2 × Bool → Set α := fun p =>
    match p with
    | (0, true) => U₁
    | (0, false) => U₂
    | (1, true) => U₃
    | (1, false) => U₄
  have hE_not : ∀ p : Fin 2 × Bool, E ∉ target p := by
    rintro ⟨i, s⟩; fin_cases i <;> cases s <;> simpa [target]
  have hstep_E : ∀ p : Fin 2 × Bool, act (letter p) E ∈ target p := by
    rintro ⟨i, s⟩; fin_cases i <;> cases s
    · exact ha' E (Or.inl rfl)
    · exact ha E (Or.inl rfl)
    · exact hb' E (Or.inl rfl)
    · exact hb E (Or.inl rfl)
  have hstep_ne : ∀ (p q : Fin 2 × Bool), q ≠ (p.1, !p.2) →
      ∀ x ∈ target q, act (letter p) x ∈ target p := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hne x hx
    fin_cases i <;> cases s <;> fin_cases j <;> cases t
    all_goals simp only [target, letter] at hx ⊢
    · exact ha' x (Or.inr (Or.inl hx))
    · exact absurd rfl hne
    · exact ha' x (Or.inr (Or.inr (Or.inr hx)))
    · exact ha' x (Or.inr (Or.inr (Or.inl hx)))
    · exact absurd rfl hne
    · exact ha x (Or.inr (Or.inl hx))
    · exact ha x (Or.inr (Or.inr (Or.inr hx)))
    · exact ha x (Or.inr (Or.inr (Or.inl hx)))
    · exact hb' x (Or.inr (Or.inr (Or.inl hx)))
    · exact hb' x (Or.inr (Or.inl hx))
    · exact hb' x (Or.inr (Or.inr (Or.inr hx)))
    · exact absurd rfl hne
    · exact hb x (Or.inr (Or.inr (Or.inl hx)))
    · exact hb x (Or.inr (Or.inl hx))
    · exact absurd rfl hne
    · exact hb x (Or.inr (Or.inr (Or.inr hx)))
  have hφ_mk : ∀ L : List (Fin 2 × Bool),
      φ (FreeGroup.mk L) = (L.map letter).prod := by
    intro L
    induction L with
    | nil => simp [φ]
    | cons p rest ih =>
      have hcons : FreeGroup.mk (p :: rest) = FreeGroup.mk [p] * FreeGroup.mk rest := rfl
      rw [hcons, map_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      rcases p with ⟨i, s⟩
      fin_cases i <;> cases s
      · change φ (FreeGroup.of 0)⁻¹ = a⁻¹; simp [φ]
      · change φ (FreeGroup.of 0) = a; simp [φ]
      · change φ (FreeGroup.of 1)⁻¹ = b⁻¹; simp [φ]
      · change φ (FreeGroup.of 1) = b; simp [φ]
  have hred_hit : ∀ (p : Fin 2 × Bool) (rest : List (Fin 2 × Bool)),
      FreeGroup.IsReduced (p :: rest) →
      act (φ (FreeGroup.mk (p :: rest))) E ∈ target p := by
    intro p rest
    induction rest generalizing p with
    | nil =>
      intro _
      rw [hφ_mk]; simp [hstep_E p]
    | cons q tail ih =>
      intro hred
      have hred_tail : FreeGroup.IsReduced (q :: tail) :=
        List.isChain_cons_cons.mp hred |>.2
      have hpair : q ≠ (p.1, !p.2) := by
        have hrel := (List.isChain_cons_cons.mp hred).1
        intro heq
        rw [heq] at hrel
        simp at hrel
      have hsub := ih q hred_tail
      rw [hφ_mk, List.map_cons, List.prod_cons, hact_mul, ← hφ_mk]
      exact hstep_ne p q hpair _ hsub
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  let L := FreeGroup.toWord w
  have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hL_mk : FreeGroup.mk L = w := FreeGroup.mk_toWord
  cases hL : L with
  | nil =>
    rw [hL] at hL_mk
    exact hne hL_mk.symm
  | cons p rest =>
    rw [hL] at hL_red hL_mk
    have hhit := hred_hit p rest hL_red
    rw [hL_mk, hw, hact_one] at hhit
    exact hE_not p hhit

/-- Separation of finitely many pairwise distinct points in a Hausdorff space by pairwise
disjoint open neighborhoods. -/
lemma rankone_t2_separate {α ι : Type*} [TopologicalSpace α] [T2Space α] [Finite ι]
    (P : ι → α) (hP : ∀ i j : ι, i ≠ j → P i ≠ P j) :
    ∃ W : ι → Set α,
      (∀ i, IsOpen (W i)) ∧
      (∀ i, P i ∈ W i) ∧
      (∀ i k, i ≠ k → ∀ x, x ∈ W i → x ∉ W k) := by
  have hsep : ∀ (i j : ι), i ≠ j →
      ∃ u v : Set α, IsOpen u ∧ IsOpen v ∧ P i ∈ u ∧ P j ∈ v ∧ Disjoint u v :=
    fun i j hij => t2_separation (hP i j hij)
  choose A B hA_open hB_open hA_mem hB_mem hAB_disj using hsep
  refine ⟨fun i => (⋂ (j : ι) (h : i ≠ j), A i j h) ∩ (⋂ (j : ι) (h : j ≠ i), B j i h),
    ?_, ?_, ?_⟩
  · intro i
    exact (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h => hA_open i j h).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h => hB_open j i h)
  · intro i
    refine ⟨?_, ?_⟩ <;> simp only [Set.mem_iInter] <;> intro j h
    · exact hA_mem i j h
    · exact hB_mem j i h
  · intro i k hik x hxi hxk
    simp only [Set.mem_inter_iff, Set.mem_iInter] at hxi hxk
    exact Set.disjoint_left.mp (hAB_disj i k hik) (hxi.1 k hik) (hxk.2 i hik)

/-- By B. H. Neumann's coset cover theorem, if every point stabilizer has infinite index in `G`,
then no finite family of point-to-point transporter conditions can cover `G`. -/
lemma rankone_exists_forall_act_ne {G α ι : Type*} [Group G] [Fintype ι]
    (act : G → α → α) (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (stab : α → Subgroup G)
    (hstab_mem : ∀ {k : G} {ξ : α}, k ∈ stab ξ ↔ act k ξ = ξ)
    (hstab_not_fi : ∀ ξ : α, ¬ (stab ξ).FiniteIndex)
    (src dst : ι → α) :
    ∃ k : G, ∀ i : ι, act k (src i) ≠ dst i := by
  by_contra hno
  have hcover : ∀ x : G, ∃ i : ι, act x (src i) = dst i := fun x => by
    by_contra hx
    exact hno ⟨x, fun i hi => hx ⟨i, hi⟩⟩
  let T : ι → Set G := fun i => {x : G | act x (src i) = dst i}
  have hChoose : ∀ i : ι, ∃ g : G, (T i).Nonempty → g ∈ T i := fun i => by
    by_cases h : (T i).Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose g_rep hg_rep using hChoose
  let H_sub : ι → Subgroup G := fun i => stab (src i)
  have hcovers : ⋃ i ∈ (Finset.univ : Finset ι), g_rep i • (H_sub i : Set G) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨i, hxi⟩ := hcover x
    have hrep : act (g_rep i) (src i) = dst i := hg_rep i ⟨x, hxi⟩
    rw [Set.mem_iUnion₂]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Set.mem_smul_set]
    refine ⟨(g_rep i)⁻¹ * x, ?_, mul_inv_cancel_left (g_rep i) x⟩
    change (g_rep i)⁻¹ * x ∈ stab (src i)
    rw [hstab_mem, hact_mul, hxi, ← hrep, ← hact_mul, inv_mul_cancel, hact_one]
  obtain ⟨i, _, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcovers
  exact hstab_not_fi (src i) hfi

/-- Lemma 4.2: A group of isometries of a proper CAT(0) space containing a rank-one isometry,
with no finite-index subgroup fixing a boundary point, contains a nonabelian free subgroup. -/
theorem lemma_4_2_rankone {G Y : Type u} [Group G] [MetricSpace Y] [ProperSpace Y]
    [MulAction G Y] (o : Y) (hcat : IsCAT0 Y)
    (hiso : ∀ g : G, Isometry (fun y : Y => g • y))
    (hrank1 : ∃ g : G, IsRankOneIsometry Y g)
    (hnofix : ∀ H : Subgroup G, H.FiniteIndex → ¬ FixesBoundaryPoint H o)
    (hns : ∀ (g : G) (c : ℝ → Y), IsRankOneLine c → (∃ s > 0, ∀ t, g • c t = c (t + s)) →
      ∃ (gp gm : GeodesicRay o), gp ≠ gm ∧
        LineHasEndpoints c gm gp ∧
        ∀ U_p U_m : Set (GeodesicRay o), IsOpen U_p → gp ∈ U_p → IsOpen U_m → gm ∈ U_m →
          ∃ N : ℕ, ∀ n ≥ N,
            (∀ ξ : GeodesicRay o, ξ ∉ U_m →
              ∀ η : GeodesicRay o, (∃ C, ∀ t : NNReal, dist ((g ^ n) • ξ t) (η t) ≤ C) → η ∈ U_p) ∧
            (∀ ξ : GeodesicRay o, ξ ∉ U_p →
              ∀ η : GeodesicRay o, (∃ C, ∀ t : NNReal, dist ((g ^ (- (n : ℤ))) • ξ t) (η t) ≤ C) → η ∈ U_m)) :
    ContainsFreeSubgroup2 G := by
  rcases hrank1 with ⟨g, c, hc, hs⟩
  rcases hns g c hc hs with ⟨gp, gm, hneq, _, hdyn⟩
  let act : G → GeodesicRay o → GeodesicRay o := Boundary.boundaryAct hcat hiso o
  have hact_one : ∀ ξ, act 1 ξ = ξ := Boundary.boundaryAct_one hcat hiso o
  have hact_mul : ∀ k₁ k₂ ξ, act (k₁ * k₂) ξ = act k₁ (act k₂ ξ) :=
    Boundary.boundaryAct_mul hcat hiso o
  have hact_cont : ∀ k, Continuous (act k) := Boundary.continuous_boundaryAct hcat hiso o
  have hns_act : ∀ U_p U_m : Set (GeodesicRay o),
      IsOpen U_p → gp ∈ U_p → IsOpen U_m → gm ∈ U_m →
      ∃ N : ℕ, ∀ n ≥ N,
        (∀ ξ : GeodesicRay o, ξ ∉ U_m → act (g ^ n) ξ ∈ U_p) ∧
        (∀ ξ : GeodesicRay o, ξ ∉ U_p → act (g ^ n)⁻¹ ξ ∈ U_m) := by
    intro U_p U_m hUp hgp hUm hgm
    obtain ⟨N, hN⟩ := hdyn U_p U_m hUp hgp hUm hgm
    refine ⟨N, fun n hn => ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩⟩
    · exact (hN n hn).1 ξ hξ (act (g ^ n) ξ) ⟨dist o ((g ^ n) • o), fun t => by
        rw [dist_comm]
        exact Boundary.dist_boundaryAct_le hcat hiso o (g ^ n) ξ t⟩
    · exact (hN n hn).2 ξ hξ (act (g ^ n)⁻¹ ξ) ⟨dist o ((g ^ n)⁻¹ • o), fun t => by
        rw [zpow_neg, zpow_natCast, dist_comm]
        exact Boundary.dist_boundaryAct_le hcat hiso o (g ^ n)⁻¹ ξ t⟩
  let stab (ξ : GeodesicRay o) : Subgroup G :=
    { carrier := {k : G | act k ξ = ξ}
      one_mem' := hact_one ξ
      mul_mem' := fun {k₁ k₂} hk₁ hk₂ => by
        change act (k₁ * k₂) ξ = ξ
        rw [hact_mul, hk₂, hk₁]
      inv_mem' := fun {k} hk => by
        change act k⁻¹ ξ = ξ
        have h1 : act k⁻¹ (act k ξ) = ξ := by
          rw [← hact_mul, inv_mul_cancel, hact_one]
        rwa [hk] at h1 }
  have hstab_not_fi : ∀ ξ : GeodesicRay o, ¬ (stab ξ).FiniteIndex := by
    intro ξ hfi
    refine hnofix (stab ξ) hfi ⟨ξ, fun k => ⟨dist o (k.1 • o), fun t => ?_⟩⟩
    have hk : act k.1 ξ = ξ := k.2
    have h1 : dist (act k.1 ξ t) (k.1 • ξ t) ≤ dist o (k.1 • o) :=
      Boundary.dist_boundaryAct_le hcat hiso o k.1 ξ t
    rw [hk] at h1
    change dist (ξ t) (k.1 • ξ t) ≤ dist o (k.1 • o)
    exact h1
  let pt : Fin 2 → GeodesicRay o := fun i => if i = 0 then gp else gm
  obtain ⟨h, hh⟩ := rankone_exists_forall_act_ne (ι := Fin 2 × Fin 2)
    act hact_one hact_mul stab (fun {_ _} => Iff.rfl) hstab_not_fi
    (fun p => pt p.1) (fun p => pt p.2)
  have hh_gp_gp : act h gp ≠ gp := by simpa [pt] using hh (0, 0)
  have hh_gp_gm : act h gp ≠ gm := by simpa [pt] using hh (0, 1)
  have hh_gm_gp : act h gm ≠ gp := by simpa [pt] using hh (1, 0)
  have hh_gm_gm : act h gm ≠ gm := by simpa [pt] using hh (1, 1)
  have hh_gp_ne_gm : act h gp ≠ act h gm := by
    intro heq
    have h1 : act h⁻¹ (act h gp) = act h⁻¹ (act h gm) := congrArg (act h⁻¹) heq
    rw [← hact_mul, ← hact_mul, inv_mul_cancel, hact_one, hact_one] at h1
    exact hneq h1
  let A4 : Fin 4 → GeodesicRay o := fun i =>
    if i = 0 then gp
    else if i = 1 then gm
    else if i = 2 then act h gp
    else act h gm
  obtain ⟨kE, hkE⟩ := rankone_exists_forall_act_ne (ι := Fin 4)
    act hact_one hact_mul stab (fun {_ _} => Iff.rfl) hstab_not_fi
    (fun _ => gp) A4
  let E : GeodesicRay o := act kE gp
  have hE_gp : E ≠ gp := by simpa [E, A4] using hkE 0
  have hE_gm : E ≠ gm := by simpa [E, A4] using hkE 1
  have hE_hgp : E ≠ act h gp := by simpa [E, A4] using hkE 2
  have hE_hgm : E ≠ act h gm := by simpa [E, A4] using hkE 3
  let P : Fin 5 → GeodesicRay o := fun i =>
    if i = 0 then E
    else if i = 1 then gp
    else if i = 2 then gm
    else if i = 3 then act h gp
    else act h gm
  have hP_ne : ∀ i j : Fin 5, i ≠ j → P i ≠ P j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals dsimp [P]
    · exact hE_gp
    · exact hE_gm
    · exact hE_hgp
    · exact hE_hgm
    · exact hE_gp.symm
    · exact hneq
    · exact hh_gp_gp.symm
    · exact hh_gm_gp.symm
    · exact hE_gm.symm
    · exact hneq.symm
    · exact hh_gp_gm.symm
    · exact hh_gm_gm.symm
    · exact hE_hgp.symm
    · exact hh_gp_gp
    · exact hh_gp_gm
    · exact hh_gp_ne_gm
    · exact hE_hgm.symm
    · exact hh_gm_gp
    · exact hh_gm_gm
    · exact hh_gp_ne_gm.symm
  have : T2Space (GeodesicRay o) := Boundary.ray_t2Space o
  obtain ⟨W, hW_open, hW_mem, hW_disj⟩ := rankone_t2_separate P hP_ne
  obtain ⟨N₁, hN₁⟩ := hns_act (W 1) (W 2) (hW_open 1) (hW_mem 1) (hW_open 2) (hW_mem 2)
  obtain ⟨N₂, hN₂⟩ := hns_act (act h ⁻¹' (W 3)) (act h ⁻¹' (W 4))
    ((hW_open 3).preimage (hact_cont h)) (hW_mem 3)
    ((hW_open 4).preimage (hact_cont h)) (hW_mem 4)
  let n : ℕ := max N₁ N₂
  have hn₁ : n ≥ N₁ := le_max_left N₁ N₂
  have hn₂ : n ≥ N₂ := le_max_right N₁ N₂
  let a : G := g ^ n
  let b : G := h * g ^ n * h⁻¹
  have hE₁ : E ∉ W 1 := hW_disj 0 1 (by decide) E (hW_mem 0)
  have hE₂ : E ∉ W 2 := hW_disj 0 2 (by decide) E (hW_mem 0)
  have hE₃ : E ∉ W 3 := hW_disj 0 3 (by decide) E (hW_mem 0)
  have hE₄ : E ∉ W 4 := hW_disj 0 4 (by decide) E (hW_mem 0)
  refine ⟨FreeGroup.lift (fun i : Fin 2 => if i = 0 then a else b),
    rankone_pingPong_injective act hact_one hact_mul a b E (W 1) (W 2) (W 3) (W 4)
      hE₁ hE₂ hE₃ hE₄ ?_ ?_ ?_ ?_⟩
  · intro x hx
    refine (hN₁ n hn₁).1 x ?_
    rcases hx with rfl | h1 | h3 | h4
    · exact hE₂
    · exact hW_disj 1 2 (by decide) x h1
    · exact hW_disj 3 2 (by decide) x h3
    · exact hW_disj 4 2 (by decide) x h4
  · intro x hx
    refine (hN₁ n hn₁).2 x ?_
    rcases hx with rfl | h2 | h3 | h4
    · exact hE₁
    · exact hW_disj 2 1 (by decide) x h2
    · exact hW_disj 3 1 (by decide) x h3
    · exact hW_disj 4 1 (by decide) x h4
  · intro x hx
    change act (h * g ^ n * h⁻¹) x ∈ W 3
    rw [hact_mul, hact_mul]
    refine (hN₂ n hn₂).1 (act h⁻¹ x) ?_
    change act h (act h⁻¹ x) ∉ W 4
    rw [← hact_mul, mul_inv_cancel, hact_one]
    rcases hx with rfl | h1 | h2 | h3
    · exact hE₄
    · exact hW_disj 1 4 (by decide) x h1
    · exact hW_disj 2 4 (by decide) x h2
    · exact hW_disj 3 4 (by decide) x h3
  · intro x hx
    have hb_inv : b⁻¹ = h * (g ^ n)⁻¹ * h⁻¹ := by
      dsimp [b]
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    rw [hb_inv, hact_mul, hact_mul]
    refine (hN₂ n hn₂).2 (act h⁻¹ x) ?_
    change act h (act h⁻¹ x) ∉ W 3
    rw [← hact_mul, mul_inv_cancel, hact_one]
    rcases hx with rfl | h1 | h2 | h4
    · exact hE₃
    · exact hW_disj 1 3 (by decide) x h1
    · exact hW_disj 2 3 (by decide) x h2
    · exact hW_disj 4 3 (by decide) x h4

end WeakTitsCAT0.Stage2
