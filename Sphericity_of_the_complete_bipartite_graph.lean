module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Maehara's conjecture on the sphericity of complete bipartite graphs

H. Maehara, Discrete & Computational Geometry 6 (1991), pp. 57–58.
DOI 10.1007/BF02574674. Lean and Mathlib v4.38.0-rc2.

See `Biclique.conjecture` for the paper's notation and `Biclique.paper_statement`
for the expanded statement. The projection argument is based on the one-page
draft "The sphericity of Kₘ,ₙ". A choice of sign allows a single projection
in a signed bilinear form. Balancing the projected vectors produces the
code in the unused Euclidean dimensions.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Topology
open Module Filter
namespace Biclique

/-! ## 1. The graph and the sphere in the paper -/

abbrev Eucl (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- An isomorphism onto a unit neighborhood graph is an injective placement
with exactly the specified adjacencies between distinct vertices. -/
def UnitGraph {V : Type} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∃ f : V ↪ Eucl D, ∀ i j, i ≠ j → (G.Adj i j ↔ dist (f i) (f j) ≤ 1)

def sphericity {V : Type} (G : SimpleGraph V) := sInf {D | UnitGraph G D}

/-- The two parts written out separately. The within-part inequalities imply injectivity. -/
def UnitModel (a b D : ℕ) : Prop :=
  ∃ (x : Fin a → Eucl D) (y : Fin b → Eucl D),
    (∀ i j, x i ≠ y j) ∧
    (∀ i j, i ≠ j → 1 < dist (x i) (x j)) ∧
    (∀ i j, i ≠ j → 1 < dist (y i) (y j)) ∧
    (∀ i j, dist (x i) (y j) ≤ 1)

def sph (a b : ℕ) := sphericity (completeBipartiteGraph (Fin a) (Fin b))

def radius (a : ℕ) : ℝ := Real.sqrt (((a : ℝ) + 1) / (2 * a))

/-- In the paper, k is the dimension of the ambient space containing the sphere. -/
def Dispersed (a b k : ℕ) : Prop :=
  ∃ z : Fin b → Eucl k, (∀ i, ‖z i‖ = radius a) ∧
    ∀ i j, i ≠ j → 1 < dist (z i) (z j)

/-- The extension to k = 0 gives zero for every positive m. -/
def N (k m : ℕ) := sSup {n : ℕ | Dispersed m n k}

def d (m n : ℕ) := m - 1 + sInf {k : ℕ | 0 < k ∧ n ≤ N k m}

variable {a b k D : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma distinct {ι X : Type} [MetricSpace X] {z : ι → X}
    (h : ∀ i j, i ≠ j → 1 < dist (z i) (z j)) : Function.Injective z := by
  intro i j he
  by_contra hij
  have := h i j hij
  norm_num [he] at this

theorem graph_iff :
    UnitGraph (completeBipartiteGraph (Fin a) (Fin b)) D ↔ UnitModel a b D := by
  constructor
  · rintro ⟨f, h⟩
    refine ⟨fun i => f (.inl i), fun j => f (.inr j), fun i j => f.injective.ne (by simp),
      fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_⟩
    · simpa [completeBipartiteGraph] using h (.inl i) (.inl j) (by simp [hij])
    · simpa [completeBipartiteGraph] using h (.inr i) (.inr j) (by simp [hij])
    · simpa [completeBipartiteGraph] using h (.inl i) (.inr j) (by simp)
  · rintro ⟨x, y, hxy, hx, hy, hc⟩
    refine ⟨⟨Sum.elim x y, (distinct hx).sumElim (distinct hy) hxy⟩, ?_⟩
    rintro (i|i) (j|j) hij
    · simpa [completeBipartiteGraph] using hx i j (fun h => hij (congrArg Sum.inl h))
    · simpa [completeBipartiteGraph] using hc i j
    · simpa [completeBipartiteGraph] using (dist_comm (y i) (x j)).trans_le (hc j i)
    · simpa [completeBipartiteGraph] using hy i j (fun h => hij (congrArg Sum.inr h))

section Original
variable {m n : ℕ}

/-- Enumerating a dispersed subset gives exactly the tuples used in the proof. -/
theorem dispersed_iff_set : Dispersed m n k ↔
    ∃ S : Set (Eucl k), S ⊆ Metric.sphere 0 (radius m) ∧
      S.Pairwise (fun x y => 1 < dist x y) ∧ S.Finite ∧ S.ncard = n := by
  constructor
  · rintro ⟨z, hz, hp⟩
    refine ⟨Set.range z, ?_, ?_, Set.finite_range z,
      by simp [Set.ncard_range_of_injective (distinct hp)]⟩
    · rintro _ ⟨i, rfl⟩
      simpa [Metric.mem_sphere] using hz i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      exact hp i j (mt (congrArg z) h)
  · rintro ⟨S, hs, hp, hf, hc⟩
    let := hf.fintype
    let e := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hc)).symm
    exact ⟨fun i => (e i).val, fun i => by simpa [Metric.mem_sphere] using hs (e i).property,
      fun i j h => hp (e i).property (e j).property (fun h' => h (e.injective (Subtype.ext h')))⟩

/-- Each ball of radius 1/2 in a finite cover contains at most one chosen point. -/
theorem N_isGreatest (k m : ℕ) : IsGreatest {n | Dispersed m n k} (N k m) := by
  have hc := isCompact_sphere (0 : Eucl k) (radius m)
  obtain ⟨t, ht, cover⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (1/2) (by norm_num)
  let := ht.fintype
  have hb : BddAbove {n | Dispersed m n k} := by
    refine ⟨Fintype.card t, ?_⟩
    rintro n ⟨z, hz, hp⟩
    have near (i) : ∃ c : t, dist (z i) c.val < 1/2 := by
      simpa [Set.mem_iUnion, Metric.mem_ball] using
        cover (show z i ∈ Metric.sphere 0 (radius m) by simpa [Metric.mem_sphere] using hz i)
    choose f hf using near
    have hi : Function.Injective f := by
      intro i j hij
      by_contra h
      have h' := hf i
      rw [hij] at h'
      linarith [hf j, hp i j h, dist_triangle_right (z i) (z j) (f j).val]
    simpa using Fintype.card_le_of_injective f hi
  exact ⟨Nat.sSup_mem ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩ hb,
    fun _ h => le_csSup hb h⟩

theorem le_N_iff : n ≤ N k m ↔ Dispersed m n k := by
  refine ⟨fun h => ?_, fun h => (N_isGreatest k m).2 h⟩
  obtain ⟨z, hz, hp⟩ := (N_isGreatest k m).1
  exact ⟨z ∘ Fin.castLE h, fun i => hz _, fun i j hij => hp _ _ (Fin.castLE_injective h |>.ne hij)⟩

/-- For positive ambient dimension the maximum is attained by a nonempty dispersed set. -/
theorem N_isMaximum (m : ℕ) (hk : 0 < k) :
    IsGreatest {c | ∃ S : Set (Eucl k), S ⊆ Metric.sphere 0 (radius m) ∧
      S.Nonempty ∧ S.Pairwise (fun x y => 1 < dist x y) ∧ S.encard = c} (N k m : ENat) := by
  have hn : 1 ≤ N k m := le_N_iff.mpr ⟨fun _ => EuclideanSpace.single ⟨0,hk⟩ (radius m),
    fun _ => by simp [abs_of_nonneg (show 0 ≤ radius m from Real.sqrt_nonneg _)],
    fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨S, hs, hp, hf, he⟩ := dispersed_iff_set.mp (N_isGreatest k m).1
  refine ⟨⟨S, hs, (Set.ncard_pos hf).mp (he.symm ▸ hn), hp, by rw [← he, hf.cast_ncard_eq]⟩, ?_⟩
  rintro _ ⟨T, ht, _, hq, rfl⟩
  by_contra! h
  have hh : ((N k m + 1 : ℕ) : ENat) ≤ T.encard := by
    rwa [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (by simp)]
  obtain ⟨f, hT, hi⟩ := (Set.le_encard_iff_exists_fin_injective T _).mp hh
  exact Nat.not_succ_le_self _ (le_N_iff.mpr ⟨f, fun i => by
    simpa [Metric.mem_sphere] using ht (hT i), fun i j hij => hq (hT i) (hT j) (hi.ne hij)⟩)

theorem N_zero (hm : 0 < m) : N 0 m = 0 := by
  by_contra! hn
  obtain ⟨z, hz, _⟩ := le_N_iff.mp (Nat.one_le_iff_ne_zero.mpr hn)
  have he := hz 0
  rw [Subsingleton.elim (z 0) 0, norm_zero] at he
  exact (by unfold radius; positivity : 0 < radius m).ne he

end Original

/-! ## 2. Unit vectors and changes of coordinates -/

/-- A spherical code at the strict Maehara threshold, in at most d dimensions. -/
def CodeIn (a b d : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E), Module.finrank ℝ E ≤ d ∧
    ∃ u : Fin b → E, (∀ i, ‖u i‖ ^ 2 = 1) ∧
      (∀ i j, i ≠ j → ⟪u i, u j⟫ < 1 / ((a : ℝ) + 1))

def kappa (a b : ℕ) := sInf {d : ℕ | CodeIn a b d}

/-- Pad with zero coordinates, then choose an orthonormal basis. -/
private def pad [FiniteDimensional ℝ E] (hd : finrank ℝ E ≤ D) : E →ₗᵢ[ℝ] Eucl D := by
  let F := Eucl (D - finrank ℝ E)
  let Z := WithLp 2 (E × F)
  have he : finrank ℝ Z = D := by
    unfold Z F Eucl
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod,
      finrank_euclideanSpace_fin, Nat.add_sub_of_le hd]
  let ι : E →ₗᵢ[ℝ] Z :=
    ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.inl ℝ E F),
      fun x => WithLp.norm_toLp_fst 2 E F x⟩
  exact ((stdOrthonormalBasis ℝ Z).reindex (finCongr he)).repr.toLinearIsometry.comp ι

theorem codeIn_iff_euclidean (a b k : ℕ) :
    CodeIn a b k ↔ ∃ u : Fin b → Eucl k, (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪u i, u j⟫ < 1 / ((a : ℝ) + 1)) := by
  constructor
  · rintro ⟨F, hF, hI, hdim, hd, u, hu, hp⟩
    refine ⟨fun i => pad hd (u i), fun i => ?_, fun i j hij => ?_⟩
    · rw [LinearIsometry.norm_map]; nlinarith [hu i, norm_nonneg (u i)]
    · rw [LinearIsometry.inner_map_map]; exact hp i j hij
  · rintro ⟨u, hu, hp⟩
    exact ⟨Eucl k, inferInstance, inferInstance, inferInstance,
      by simp [Eucl], u, fun i => by rw [hu, one_pow], hp⟩

theorem dispersed_iff_code (ha : 0 < a) : Dispersed a b k ↔ CodeIn a b k := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hr : 0 < radius a := by unfold radius; positivity
  have hsq : radius a ^ 2 = ((a : ℝ) + 1) / (2 * a) := Real.sq_sqrt (by positivity)
  have he (x y : EuclideanSpace ℝ (Fin k)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      1 < dist (radius a • x) (radius a • y) ↔ ⟪x,y⟫ < 1 / ((a:ℝ)+1) := by
    rw [dist_eq_norm, ← smul_sub]
    have hn := norm_nonneg (radius a • (x-y))
    rw [← sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) hn, one_pow, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hsq, norm_sub_sq_real, hx, hy, one_pow,
      div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < (2:ℝ)*a),
      lt_div_iff₀ (by positivity : 0 < (a:ℝ)+1)]
    constructor <;> intro h <;> linarith
  rw [codeIn_iff_euclidean]
  constructor
  · rintro ⟨z,hz,hp⟩
    let u i := (radius a)⁻¹ • z i
    have hu i : ‖u i‖ = 1 := by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hz,
        inv_mul_cancel₀ hr.ne']
    have hv i : radius a • u i = z i := smul_inv_smul₀ hr.ne' _
    refine ⟨u,hu,fun i j hij => (he _ _ (hu i) (hu j)).mp ?_⟩
    rw [hv,hv]
    exact hp i j hij
  · rintro ⟨u,hu,hp⟩
    exact ⟨fun i => radius a • u i, fun i => by simp [norm_smul, hu, abs_of_pos hr],
      fun i j hij => (he _ _ (hu i) (hu j)).mpr (hp i j hij)⟩

/-! ## 3. Upper bound via orthogonal factors -/

/-- Strict separation of a finite family persists under a small rescaling. -/
private theorem scale_near_one {n : ℕ} (x : Fin n → E)
    (hx : ∀ i j, i ≠ j → 1 < dist (x i) (x j)) :
    ∀ᶠ t : ℝ in 𝓝 1, ∀ i j, i ≠ j → 1 < dist (t • x i) (t • x j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
  have h : Continuous (fun t : ℝ => dist (t • x i) (t • x j)) := by fun_prop
  exact (h.tendsto 1).eventually_const_lt (by simpa using hx i j hij)

private lemma shrink {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (1 : ℝ), P t) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P t := by
  have hl : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  exact ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds zero_lt_one)).and
    (hl.and (eventually_nhdsWithin_of_eventually_nhds h))).exists

/-- The centred coordinate simplex lies in a codimension-one subspace. -/
private theorem simplex (ha : 0 < a) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin a)), finrank ℝ U = a - 1 ∧
      ∃ v : Fin a → U, (∀ i, ‖v i‖ ^ 2 = 1 - 1 / (a : ℝ)) ∧
        ∀ i j, i ≠ j → ‖v i - v j‖ ^ 2 = 2 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  let e (i : Fin a) := EuclideanSpace.single i (1 : ℝ)
  let w := ∑ i, e i
  have he (i j : Fin a) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    simp [e, EuclideanSpace.inner_single_left]
  have hw (i : Fin a) : ⟪e i, w⟫ = 1 := by
    simp [w, inner_sum, he]
  have hww : ⟪w, w⟫ = (a : ℝ) := by
    calc
      _ = ∑ i, ⟪e i, w⟫ := sum_inner _ _ _
      _ = _ := by simp [hw]
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, inner_zero_left] at hww
    exact ha'.ne hww
  let U := (Submodule.span ℝ {w})ᗮ
  have hmem (i) : e i - (1 / (a : ℝ)) • w ∈ U := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_left, hw, real_inner_smul_left, hww, div_mul_cancel₀ _ ha'.ne', sub_self]
  refine ⟨U, ?_, fun i => ⟨_, hmem i⟩, ?_, ?_⟩
  · have hh := (Submodule.span ℝ {w}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw0, finrank_euclideanSpace_fin] at hh
    unfold U
    omega
  · intro i
    change ‖e i - (1 / (a : ℝ)) • w‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_smul_right, hw, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hww,
      he, ite_eq_left rfl]
    field_simp
    ring
  · intro i j hij
    change ‖(e i - (1 / (a : ℝ)) • w) - (e j - (1 / (a : ℝ)) • w)‖ ^ 2 = _
    rw [sub_sub_sub_cancel_right, norm_sub_sq_real, he i j, ite_eq_right hij]
    norm_num [e]

/-- Give the simplex unit edges, shrink the dispersed points by t, then divide
all coordinates by the common cross distance C to restore it to one. -/
theorem upper (ha : 0 < a) (h : CodeIn a b k) (hD : a - 1 + k ≤ D) :
    UnitModel a b D := by
  obtain ⟨U, hU, v, hv, hv'⟩ := simplex ha
  obtain ⟨z, hz, hp⟩ := (dispersed_iff_code ha).mpr h
  obtain ⟨t, ht, ht1, hsep⟩ := shrink (scale_near_one z hp)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  let Z := WithLp 2 (U × Eucl k)
  have hd : finrank ℝ Z ≤ D := by
    unfold Z
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, hU, finrank_euclideanSpace_fin]
    exact hD
  let s := (Real.sqrt 2)⁻¹
  have hs : s ^ 2 = 1 / 2 := by
    unfold s
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  let x (i : Fin a) : Z := WithLp.toLp 2 (s • v i, 0)
  let y (j : Fin b) : Z := WithLp.toLp 2 (0, t • z j)
  let C := Real.sqrt ((1 - 1 / (a : ℝ)) / 2 + t ^ 2 * radius a ^ 2)
  have hr : 0 < radius a ^ 2 := by unfold radius; positivity
  have hunit : (1 - 1 / (a : ℝ)) / 2 + radius a ^ 2 = 1 := by
    rw [radius, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hn : 0 ≤ 1 - 1 / (a : ℝ) := (hv ⟨0, ha⟩) ▸ sq_nonneg ‖v ⟨0, ha⟩‖
  have hc : 0 < C := by unfold C; positivity
  have hcs : C ^ 2 = (1 - 1 / (a : ℝ)) / 2 + t ^ 2 * radius a ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc1 : C < 1 := by
    rw [← sq_lt_sq₀ hc.le zero_le_one, hcs, one_pow]
    nlinarith only [hunit, mul_lt_mul_of_pos_right (show t ^ 2 < 1 by nlinarith) hr]
  let f (z : Z) := pad hd (C⁻¹ • z)
  have hdil (p q : Z) : dist (f p) (f q) = dist p q / C := by
    unfold f
    rw [(pad hd).isometry.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), ← dist_eq_norm, div_eq_inv_mul]
  have hxy (i j) : dist (f (x i)) (f (y j)) = 1 := by
    rw [hdil, div_eq_one_iff_eq hc.ne', ← sq_eq_sq₀ dist_nonneg hc.le, hcs, dist_eq_norm,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖s • v i - (0 : U)‖ ^ 2 + ‖(0 : Eucl k) - t • z j‖ ^ 2 = _
    rw [sub_zero, zero_sub, norm_neg, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs, hv, hz]
    ring
  refine ⟨fun i => f (x i), fun j => f (y j), ?_, ?_, ?_, fun i j => (hxy i j).le⟩
  · exact fun i j => dist_pos.mp (zero_lt_one.trans_eq (hxy i j).symm)
  · intro i j hij
    rw [hdil, lt_div_iff₀ hc, one_mul]
    apply lt_of_lt_of_eq hc1
    rw [WithLp.dist_toLp_fst, dist_eq_norm, ← smul_sub, ← sq_eq_sq₀ zero_le_one (norm_nonneg _),
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs, hv' i j hij]
    norm_num
  · intro i j hij
    rw [hdil, lt_div_iff₀ hc, one_mul, WithLp.dist_toLp_snd]
    exact hc1.trans (hsep i j hij)

/-! ## 4. The balanced code bound

Signed axes give the upper bound. For the lower bound, project onto a lifted
convex hull to obtain positive weights. A minimum-weight partition then
splits the code into two linearly independent sets. -/

theorem code_upper (a b : ℕ) : CodeIn a b ((b+1)/2) := by
  let axis (i : Fin b) : Fin ((b+1)/2) := ⟨i.val / 2, by omega⟩
  let sign (i : Fin b) : ℝ := if i.val % 2 = 0 then 1 else -1
  let u (i : Fin b) := EuclideanSpace.single (axis i) (sign i)
  refine ⟨EuclideanSpace ℝ (Fin ((b+1)/2)), inferInstance, inferInstance,
    inferInstance, by simp, u, ?_, ?_⟩
  · intro i
    by_cases h : i.val % 2 = 0 <;> simp [u, sign, h]
  · intro i j hij
    have hpos : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
    by_cases h : axis i = axis j
    · have hq : i.val / 2 = j.val / 2 := congrArg Fin.val h
      have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
      have hsign : sign i * sign j = -1 := by
        unfold sign
        split_ifs <;> first | norm_num; done | omega
      simp [u, EuclideanSpace.inner_single_left, h, hsign]
      rw [one_div] at hpos
      linarith
    · simpa [u, EuclideanSpace.inner_single_left, h, Ne.symm h] using hpos

section Partition
open Finset
variable {ι : Type*} [Fintype ι]

/-- At a locally optimal cut at most half the incident weight stays on the same
side, with the diagonal counted separately. -/
private theorem two_color (D : ι → ι → ℝ) (sym : ∀ i j, D i j = D j i) :
    ∃ b : ι → Bool, ∀ i, 2 * (∑ j, if b j = b i then D i j else 0)
      ≤ (∑ j, D i j) + D i i := by
  classical
  let cost (b : ι → Bool) := ∑ j, ∑ k, if b k = b j then D j k else 0
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image univ cost univ_nonempty
  refine ⟨b, fun i => ?_⟩
  let c (j : ι) := if i = j then !(b i) else b j
  let δ (j : ι) := D i j + (if i = j then D i i else 0) -
    2 * (if b j = b i then D i j else 0)
  have flip (j k : ι) :
      (if c k = c j then D j k else 0) = (if b k = b j then D j k else 0) +
        (if i = j then δ k else 0) + (if i = k then δ j else 0) := by
    dsimp only [c, δ]
    by_cases hj : i = j <;> by_cases hk : i = k <;>
      have hi := Bool.eq_false_or_eq_true (b i) <;> grind
  have change : cost c = cost b + (∑ j, δ j) + (∑ j, δ j) := by
    unfold cost
    simp_rw [flip, sum_add_distrib]
    simp [Finset.sum_ite_irrel]
  have h := hb c (mem_univ c)
  rw [change] at h
  simp only [δ, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true] at h
  linarith

/-- Project zero onto the convex hull of (uᵢ, √(1−t)eᵢ).
The extra coordinates ensure the closest point has squared norm > t. -/
private theorem scaling {n : ℕ} (u : Fin n → E) (t : ℝ) (ht : 0 < t)
    (htn : t < 1 / ((n : ℝ) + 1))
    (hoff : ∀ i j, i ≠ j → ⟪u i, u j⟫ < t) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, (∑ j, (t - ⟪u i, u j⟫) * v j) < (1 - t) * v i := by
  classical
  by_cases hn : n = 0
  · subst n; exact ⟨0, fun i => i.elim0, fun i => i.elim0⟩
  let Z := WithLp 2 (E × EuclideanSpace ℝ (Fin n))
  let r := Real.sqrt (1 - t)
  let L : (Fin n → ℝ) →ₗ[ℝ] Z :=
    { toFun := fun x => WithLp.toLp 2 (∑ i, x i • u i, r • WithLp.toLp 2 x)
      map_add' := by intros; simp [add_smul, sum_add_distrib, WithLp.toLp_add, smul_add]; rfl
      map_smul' := by
        intro c x; simp [mul_smul, ← smul_sum, WithLp.toLp_smul, smul_comm r c]; rfl }
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  let S := convexHull ℝ (Set.range e)
  have hc := (convex_convexHull ℝ (Set.range e)).linear_image L
  have hk := ((Set.finite_range e).isCompact_convexHull ℝ).image L.continuous_of_finiteDimensional
  have he (i : Fin n) : L (e i) ∈ L '' S :=
    Set.mem_image_of_mem L (subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨_, ⟨v, hv, rfl⟩, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_, he ⟨0, Nat.pos_of_ne_zero hn⟩⟩ hk.isComplete hc 0
  have hvs : (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 := by
    refine convexHull_min (t := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}) ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; simp [e, Pi.single_apply, ite_nonneg]
    · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
      exact ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
        by simp [← mul_sum, sum_add_distrib, hx', hy', hab]⟩
  have hlt : t * (n : ℝ) < 1 - t := by
    linarith [(lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp htn]
  have hr : r ^ 2 = 1 - t := Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hd : t < ‖L v‖ ^ 2 := by
    have cs : 1 ≤ (n : ℝ) * ∑ i, (v i)^2 := by
      simpa [hvs.2] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) v
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change t < ‖∑ i, v i • u i‖ ^ 2 + ‖r • (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr, EuclideanSpace.real_norm_sq_eq]
    have hs : 0 < ∑ i, v i ^ 2 := pos_of_mul_pos_right (by linarith : 0 < (n:ℝ) * ∑ i, v i^2)
      (Nat.cast_nonneg _)
    change t < ‖∑ i, v i • u i‖ ^ 2 + (1 - t) * ∑ i, v i ^ 2
    nlinarith [mul_lt_mul_of_pos_right hlt hs, mul_le_mul_of_nonneg_left cs ht.le,
      sq_nonneg ‖∑ i, v i • u i‖]
  have row (i : Fin n) : (∑ j, (t - ⟪u i, u j⟫) * v j) < (1 - t) * v i := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hc ⟨v, hv, rfl⟩).mp hmin _ (he i)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm, WithLp.prod_inner_apply] at h
    have hrow : ‖L v‖ ^ 2 ≤ (∑ j, v j * ⟪u i, u j⟫) + r * v i * r := by
      simpa [L, e, Pi.single_apply, PiLp.inner_apply, inner_sum, real_inner_smul_right] using h
    rw [mul_right_comm r, ← sq, hr] at hrow
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hvs.2, mul_comm ⟪u i, _⟫]
    linarith
  refine ⟨v, fun i => (hvs.1 i).lt_of_ne fun hi => ?_, row⟩
  have h := row i
  rw [← hi, mul_zero] at h
  refine h.not_ge (sum_nonneg fun j _ => ?_)
  by_cases hij : i = j
  · subst j; simp [← hi]
  exact mul_nonneg (sub_nonneg.mpr (hoff i j hij).le) (hvs.1 j)

/-- On one side of the cut the scaled rows have strictly negative sums.
Testing a putative dependence at a maximal coefficient ratio proves independence. -/
private theorem independent_side (u : ι → E) (t : ℝ) (ht : 0 < t)
    (hoff : ∀ i j, i ≠ j → ⟪u i, u j⟫ < t)
    (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (hs : ∀ i, (∑ j, (t - ⟪u i, u j⟫) * v j) < 0) :
    LinearIndependent ℝ u := by
  classical
  have claim (x : ι → ℝ) (hx : ∑ j, x j • u j = 0)
      (hxsum : 0 ≤ ∑ j, x j) : ∀ j, x j = 0 := by
    have nonpos (k : ι) : x k ≤ 0 := by
      by_contra! hk
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ (fun j => x j / v j)
        ⟨k, mem_univ k⟩
      have hp : 0 < x i / v i := (div_pos hk (hv k)).trans_le (hi k (mem_univ k))
      have hz := congrArg (fun z => ⟪u i, z⟫) hx
      simp only [inner_sum, real_inner_smul_right, inner_zero_right] at hz
      have hneg : (∑ j, (t - ⟪u i, u j⟫) * x j) < 0 := by
        apply lt_of_le_of_lt _ (mul_neg_of_pos_of_neg hp (hs i))
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rw [mul_left_comm (x i / v i)]
        by_cases h : i = j
        · subst j
          rw [div_mul_cancel₀ _ (hv i).ne']
        · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv j)).mp (hi j (mem_univ j)))
            (sub_nonneg.mpr (hoff i j h).le)
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, mul_comm ⟪u i, _⟫, hz, sub_zero] at hneg
      exact (mul_nonneg ht.le hxsum).not_gt hneg
    have hz := le_antisymm (sum_nonpos (s := univ) (fun j _ => nonpos j)) hxsum
    exact fun j => (sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp hz j (mem_univ j)
  apply Fintype.linearIndependent_iff.mpr
  intro x hx
  rcases le_total 0 (∑ j, x j) with h | h
  · exact claim x hx h
  · simpa using claim (fun i => -x i) (by simp [sum_neg_distrib, hx])
      (by simpa [sum_neg_distrib] using h)

/-- The strict code threshold 1/(n+1) forces dimension at least ceil(n/2). -/
theorem code_lower [FiniteDimensional ℝ E] {n : ℕ} (u : Fin n → E)
    (hu : ∀ i, ‖u i‖ ^ 2 = 1)
    (hp : ∀ i j, i ≠ j → ⟪u i, u j⟫ < 1 / ((n : ℝ) + 1)) :
    (n + 1) / 2 ≤ Module.finrank ℝ E := by
  classical
  -- Finiteness lets us work at a slightly smaller, still positive threshold.
  let T := 1 / ((n : ℝ) + 1)
  have he : ∀ᶠ t : ℝ in 𝓝 T, 0 < t ∧ ∀ i j, i ≠ j → ⟪u i, u j⟫ < t :=
    (eventually_gt_nhds (by unfold T; positivity : 0 < T)).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j =>
        eventually_all.mpr fun hij => eventually_gt_nhds (hp i j hij))
  have hl : ∀ᶠ t : ℝ in 𝓝[<] T, t < T := self_mem_nhdsWithin
  obtain ⟨t, htn, ht, hoff⟩ := (hl.and (eventually_nhdsWithin_of_eventually_nhds he)).exists
  obtain ⟨v, hv, hav⟩ := scaling u t ht htn hoff
  let D (i j : Fin n) := v i * ((t - ⟪u i, u j⟫) * v j)
  have sym (i j : Fin n) : D i j = D j i := by
    unfold D
    rw [real_inner_comm (u i)]
    ring
  obtain ⟨b, hb⟩ := two_color D sym
  have side (c : Bool) : Fintype.card {i // b i = c} ≤ Module.finrank ℝ E := by
    let S := {i // b i = c}
    let w (i : S) := u i.val
    let z (i : S) := v i.val
    have hs (i : S) : (∑ j : S, (t - ⟪w i, w j⟫) * z j) < 0 := by
      have hsum : (∑ j : S, D i.val j.val) =
          ∑ j, if b j = b i.val then D i.val j else 0 := by
        rw [i.property, ← sum_filter]
        exact (sum_subtype (p := fun j => b j = c) _ (by simp) (D i.val)).symm
      have hall : (∑ j, D i.val j) + D i.val i.val < 0 := by
        unfold D
        rw [← mul_sum, real_inner_self_eq_norm_sq, hu]
        nlinarith only [mul_lt_mul_of_pos_left (hav i.val) (hv i.val)]
      have hneg := lt_of_le_of_lt (hb i.val) hall
      rw [← hsum] at hneg
      unfold D at hneg
      rw [← mul_sum] at hneg
      exact neg_of_mul_neg_right (neg_of_mul_neg_right hneg (by norm_num)) (hv i.val).le
    have hi := independent_side w t ht
      (fun i j hij => hoff i.val j.val (fun he => hij (Subtype.ext he)))
      z (fun i => hv i.val) hs
    exact hi.fintype_card_le_finrank
  have h₁ := side true
  have h₂ := side false
  have hcard : Fintype.card {i // b i = false} = n - Fintype.card {i // b i = true} := by
    simpa using Fintype.card_subtype_compl (fun i => b i = true)
  omega

end Partition

/-! ## Minimum code dimension -/

theorem kappa_spec (a b : ℕ) : CodeIn a b (kappa a b) :=
  Nat.sInf_mem (s := {n | CodeIn a b n}) ⟨_, code_upper a b⟩

theorem kappa_le (h : CodeIn a b k) : kappa a b ≤ k :=
  Nat.sInf_le (s := {n | CodeIn a b n}) h

theorem kappa_pos (a : ℕ) (hb : 0 < b) : 0 < kappa a b := by
  obtain ⟨E, hE, hI, hF, hd, u, hu, _⟩ := kappa_spec a b
  have hn : u ⟨0,hb⟩ ≠ 0 := by
    intro he
    have := hu ⟨0,hb⟩
    simp [he] at this
  exact lt_of_lt_of_le (Module.finrank_pos_iff.mpr ⟨_,_,hn⟩) hd

theorem kappa_balanced (n : ℕ) : kappa n n = (n+1)/2 := by
  apply le_antisymm (kappa_le (code_upper n n))
  obtain ⟨E,hE,hI,hF,hd,u,hu,hp⟩ := kappa_spec n n
  exact (code_lower u hu hp).trans hd

/-! ## 5. The signed form and the choice of orientation -/

section Projection
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type) := ι → ℝ
abbrev Form (ι : Type) := Vec ι →ₗ[ℝ] Vec ι →ₗ[ℝ] ℝ
abbrev axis (i : ι) : Vec ι := Pi.single i 1

structure SignedData (ι : Type) [Fintype ι] [DecidableEq ι] where
  Q : Form ι
  σ : Vec ι →ₗ[ℝ] ℝ
  sym : ∀ x y, Q x y = Q y x
  diag : ∀ i, Q (axis i) (axis i) = 1
  off : ∀ i j, i ≠ j → Q (axis i) (axis j) < 0
  sign : ∀ i, σ (axis i) = 1 ∨ σ (axis i) = -1
  cross : ∀ i j, σ (axis i) = 1 → σ (axis j) = -1 → -1 < Q (axis i) (axis j)
  pos : ∀ x, σ x = 0 → 0 ≤ Q x x

private lemma data_eval {E : Type} [AddCommMonoid E] [Module ℝ E] (v : ι → E) (i : ι) :
    Fintype.linearCombination ℝ v (axis i) = v i := by
  simp [Fintype.linearCombination_apply, axis, Pi.single_apply, ite_smul]

/-- Expanding the signed squared distances gives the Gram form of the signed
first moment on the kernel of the signed mass. -/
private theorem data_form {D : ℕ} (p : ι → Eucl D) (s : ι → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hoff : ∀ i j, i ≠ j → s i * s j * (1 - ‖p i - p j‖ ^ 2) < 0)
    (hc : ∀ i j, s i = 1 → s j = -1 → 0 < ‖p i - p j‖ ^ 2) :
    ∃ (A : SignedData ι) (T : Vec ι →ₗ[ℝ] Eucl D),
      (∀ i, A.σ (axis i) = s i) ∧
      ∀ x y, A.σ x = 0 → A.σ y = 0 → ⟪T x, T y⟫ = A.Q x y := by
  let σ := Fintype.linearCombination ℝ s
  let R := Fintype.linearCombination ℝ (fun i => s i * ‖p i‖ ^ 2)
  let T := Real.sqrt 2 • Fintype.linearCombination ℝ (fun i => s i • p i)
  let Q : Form ι := LinearMap.mk₂ ℝ
    (fun x y => σ x * σ y - σ x * R y - R x * σ y + ⟪T x, T y⟫)
    (by intros; simp only [map_add, inner_add_left]; ring)
    (by intros; simp only [map_smul, smul_eq_mul, real_inner_smul_left]; ring)
    (by intros; simp only [map_add, inner_add_right]; ring)
    (by intros; simp only [map_smul, smul_eq_mul, real_inner_smul_right]; ring)
  have he (i j) : Q (axis i) (axis j) = s i * s j * (1 - ‖p i - p j‖ ^ 2) := by
    simp only [Q, LinearMap.mk₂_apply, σ, R, T, LinearMap.smul_apply, data_eval]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (Real.sqrt 2),
      Real.mul_self_sqrt (by norm_num), real_inner_smul_left, real_inner_smul_right,
      norm_sub_sq_real]
    ring
  have hk (x y) (hx : σ x = 0) (hy : σ y = 0) : ⟪T x, T y⟫ = Q x y := by
    simp [Q, hx, hy]
  refine ⟨⟨Q, σ, ?_, ?_, ?_, ?_, ?_, ?_⟩, T, data_eval s, hk⟩
  · intro x y
    simp only [Q, LinearMap.mk₂_apply, real_inner_comm (T x) (T y)]
    ring
  · intro i
    rw [he]
    rcases hs i with hi | hi <;> simp [hi]
  · intro i j hij
    rw [he]
    exact hoff i j hij
  · intro i
    rw [show σ (axis i) = s i from data_eval s i]
    exact hs i
  · intro i j hi hj
    rw [show σ (axis i) = s i from data_eval s i] at hi
    rw [show σ (axis j) = s j from data_eval s j] at hj
    rw [he, hi, hj]
    linarith only [hc i j hi hj]
  · intro x hx
    rw [← hk x x hx hx]
    exact real_inner_self_nonneg

/-- A common contraction makes all cross distances strictly between zero and one. -/
theorem model_form {a b D : ℕ} (h : UnitModel a b D) :
    ∃ (A : SignedData (Fin a ⊕ Fin b)) (T : Vec (Fin a ⊕ Fin b) →ₗ[ℝ] Eucl D),
      (∀ i, A.σ (axis (.inl i)) = 1) ∧ (∀ j, A.σ (axis (.inr j)) = -1) ∧
      ∀ x y, A.σ x = 0 → A.σ y = 0 → ⟪T x, T y⟫ = A.Q x y := by
  obtain ⟨x, y, hxy, hx, hy, hc⟩ := h
  obtain ⟨t, ht, ht1, tx, ty⟩ := shrink ((scale_near_one x hx).and (scale_near_one y hy))
  let p := Sum.elim (fun i => t • x i) (fun j => t • y j)
  let s : Fin a ⊕ Fin b → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have cross (i j) : 0 < ‖p (.inl i) - p (.inr j)‖ ^ 2 ∧
      ‖p (.inl i) - p (.inr j)‖ ^ 2 < 1 := by
    change 0 < ‖t • x i - t • y j‖ ^ 2 ∧ ‖t • x i - t • y j‖ ^ 2 < 1
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
    have hpos := mul_pos ht (dist_pos.mpr (hxy i j))
    exact ⟨sq_pos_of_pos hpos, pow_lt_one₀ hpos.le
      ((mul_le_of_le_one_right ht.le (hc i j)).trans_lt ht1) (by decide)⟩
  have hs : ∀ i, s i = 1 ∨ s i = -1 := by rintro (i|j) <;> simp [s]
  have hoff (i j) (hij : i ≠ j) : s i * s j * (1 - ‖p i - p j‖ ^ 2) < 0 := by
    rcases i with i|i <;> rcases j with j|j
    · simpa [p, s, dist_eq_norm, sub_neg] using tx i j (fun h => hij (congrArg Sum.inl h))
    · change 1 * (-1) * (1 - ‖p (.inl i) - p (.inr j)‖ ^ 2) < 0
      linarith only [(cross i j).2]
    · rw [norm_sub_rev]
      change -1 * 1 * (1 - ‖p (.inl j) - p (.inr i)‖ ^ 2) < 0
      linarith only [(cross j i).2]
    · simpa [p, s, dist_eq_norm, sub_neg] using ty i j (fun h => hij (congrArg Sum.inr h))
  have hpos : ∀ i j, s i = 1 → s j = -1 → 0 < ‖p i - p j‖ ^ 2 := by
    rintro (i|i) (j|j) hi hj
    · norm_num [s] at hj
    · exact (cross i j).1
    · norm_num [s] at hi
    · norm_num [s] at hi
  obtain ⟨A, T, he, hk⟩ := data_form p s hs hoff hpos
  exact ⟨A, T, fun i => he (.inl i), fun j => he (.inr j), hk⟩

private lemma sgn_expand (A : SignedData ι) (x : Vec ι) :
    A.Q x x = ∑ i, ∑ j, A.Q (axis i) (axis j) * (x i * x j) := by
  have hx : x = ∑ i, x i • axis i := by
    ext j
    simp [Finset.sum_apply, axis, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [A.sym (axis j) (axis i)]
  ring

/-- Opposite masses force a nonzero two-by-two minor of the two vectors. -/
private lemma sgn_minor (A : SignedData ι) {a b : Vec ι}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hsa : A.σ a < 0) (hsb : 0 < A.σ b) :
    ∃ i j, a i * b j ≠ b i * a j := by
  have hne : a ≠ 0 := by
    rintro rfl
    simp at hsa
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hpos : 0 < a i := (ha i).lt_of_ne (Ne.symm hi)
  by_contra! h
  have he : a i • b = b i • a := funext (h i)
  have he' := congrArg A.σ he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he'
  exact (mul_pos hpos hsb).not_ge (he'.le.trans (mul_nonpos_of_nonneg_of_nonpos (hb i) hsa.le))

/-- Interpolating the squared coordinates strictly decreases the quadratic form
relative to its chord when some minor is nonzero. -/
private lemma sgn_chord (A : SignedData ι) (a b w : Vec ι) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w i ^ 2 = u * a i ^ 2 + v * b i ^ 2)
    (hne : ∃ i j, a i * b j ≠ b i * a j) :
    A.Q w w < u * A.Q a a + v * A.Q b b := by
  let c i j := u * (a i * a j) + v * (b i * b j)
  have hid (i j) : (w i * w j) ^ 2 = c i j ^ 2 + u * v * (a i * b j - b i * a j) ^ 2 := by
    rw [mul_pow, hs, hs]
    unfold c
    ring
  have hl (i j) : c i j ≤ w i * w j := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw i) (hw j))
    rw [hid]
    exact le_add_of_nonneg_right (by positivity)
  have hle (i j) : A.Q (axis i) (axis j) * (w i * w j) ≤
      u * (A.Q (axis i) (axis j) * (a i * a j)) +
      v * (A.Q (axis i) (axis j) * (b i * b j)) := by
    calc
      _ ≤ A.Q (axis i) (axis j) * c i j := by
        by_cases hij : i = j
        · subst j
          exact le_of_eq (by simp only [c, ← sq, hs])
        · exact mul_le_mul_of_nonpos_left (hl i j) (A.off i j hij).le
      _ = _ := by unfold c; ring
  obtain ⟨i, j, h⟩ := hne
  have hij : i ≠ j := by rintro rfl; exact h (mul_comm _ _)
  have hlt : c i j < w i * w j := by
    apply (hl i j).lt_of_ne
    intro he
    have hh := hid i j
    rw [he] at hh
    linarith only [hh, mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]
  simp only [sgn_expand, mul_sum, ← sum_add_distrib]
  refine sum_lt_sum (fun k _ => sum_le_sum fun l _ => hle k l) ⟨i, mem_univ _, ?_⟩
  refine sum_lt_sum (fun l _ => hle i l) ⟨j, mem_univ _, ?_⟩
  apply lt_of_lt_of_eq (mul_lt_mul_of_neg_left hlt (A.off i j hij))
  unfold c
  ring

/-- Reversing the signs if necessary places the entire nonpositive part of the
quadratic form in one closed half-space of the nonnegative cone. -/
theorem orient (A : SignedData ι) :
    (∀ x, (∀ i, 0 ≤ x i) → A.Q x x ≤ 0 → 0 ≤ A.σ x) ∨
    (∀ x, (∀ i, 0 ≤ x i) → A.Q x x ≤ 0 → A.σ x ≤ 0) := by
  by_contra! h
  obtain ⟨⟨a, ha, hqa, hsa⟩, ⟨b, hb, hqb, hsb⟩⟩ := h
  let w (t : ℝ) (i : ι) := Real.sqrt ((1 - t) * a i ^ 2 + t * b i ^ 2)
  have hw : Continuous w := continuous_pi fun i => by unfold w; fun_prop
  have hc : Continuous (fun t => A.σ (w t)) := A.σ.continuous_of_finiteDimensional.comp hw
  have h₀ : w 0 = a := by ext i; simp [w, Real.sqrt_sq (ha i)]
  have h₁ : w 1 = b := by ext i; simp [w, Real.sqrt_sq (hb i)]
  have hm : 0 ∈ Set.Ioo (A.σ (w 0)) (A.σ (w 1)) := by
    rw [h₀, h₁]
    exact ⟨hsa, hsb⟩
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ :=
    intermediate_value_Ioo zero_le_one hc.continuousOn hm
  have hu := sub_pos.mpr ht'
  have hlt := sgn_chord A a b (w t) hu ht (fun i => Real.sqrt_nonneg _)
    (fun i => Real.sq_sqrt (by positivity)) (sgn_minor A ha hb hsa hsb)
  exact (A.pos _ he).not_gt (hlt.trans_le (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hu.le hqa) (mul_nonpos_of_nonneg_of_nonpos ht.le hqb)))

/-! ## 6. Orthogonal projection for the signed form -/

/-- Retain a negative axis throughout the extensions. All outside coordinates
pair negatively with the current vectors. -/
private def proj_good (A : SignedData ι) (b : ι) (s : Finset ι) (h : ι → Vec ι) : Prop :=
  b ∈ s ∧ h b = axis b ∧
  (∀ j ∈ s, (∀ l, 0 ≤ h j l) ∧ A.σ (h j) ≤ -1 ∧
    ∀ k ∉ s, A.Q (axis k) (h j) < 0) ∧
  ∀ j ∈ s, ∀ k ∈ s, A.Q (h j) (h k) = if j = k then 1 else 0

private theorem proj_start (A : SignedData ι) (b : ι) (hb : A.σ (axis b) = -1) :
    proj_good A b {b} axis := by
  refine ⟨mem_singleton_self _, rfl, ?_, ?_⟩
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    refine ⟨fun l => ?_, hb.le, fun k hk => A.off k j (fun e => hk (mem_singleton.mpr e))⟩
    by_cases e : l = j <;> simp [axis, e]
  · intro j hj k hk
    have e := (mem_singleton.mp hj).trans (mem_singleton.mp hk).symm
    rw [e, ite_eq_left rfl, A.diag]

private theorem proj_extend (A : SignedData ι) {b i : ι} {s : Finset ι} {h : ι → Vec ι}
    (H : proj_good A b s h) (hi : i ∉ s) (v : Vec ι) (hv : ∀ l, 0 ≤ v l)
    (ht : A.σ v ≤ -1) (ho : ∀ j ∈ s, A.Q v (h j) = 0) (hn : A.Q v v = 1)
    (hk : ∀ k ∉ s, k ≠ i → A.Q (axis k) v < 0) :
    proj_good A b (insert i s) (Function.update h i v) := by
  have ne (j) (hj : j ∈ s) : j ≠ i := fun e => hi (e ▸ hj)
  refine ⟨mem_insert_of_mem H.1, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (ne b H.1), H.2.1]
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ⟨hv, ht, fun k hnk => hk k (fun h => hnk (mem_insert_of_mem h))
        (fun e => hnk (mem_insert.mpr (.inl e)))⟩
    · rw [Function.update_of_ne (ne j hj)]
      obtain ⟨hnn, ht', hq⟩ := H.2.2.1 j hj
      exact ⟨hnn, ht', fun k hnk => hq k (fun h => hnk (mem_insert_of_mem h))⟩
  · intro j hj0 k hk0
    rcases mem_insert.mp hj0 with rfl|hj
    · rw [Function.update_self]
      rcases mem_insert.mp hk0 with rfl|hks
      · rw [Function.update_self, hn, ite_eq_left rfl]
      · rw [Function.update_of_ne (ne k hks), ho k hks, ite_eq_right (ne k hks).symm]
    · rw [Function.update_of_ne (ne j hj)]
      rcases mem_insert.mp hk0 with rfl|hks
      · rw [Function.update_self, A.sym, ho j hj, ite_eq_right (ne j hj)]
      · rw [Function.update_of_ne (ne k hks), H.2.2.2 j hj k hks]

omit [Fintype ι] [DecidableEq ι] in
/-- If the sum of coefficients is at most one, their squares sum to at most
that much. The retained axis rules out the boundary case when the sign is +1. -/
private theorem proj_bounds (s : Finset ι) {b : ι} (hb : b ∈ s)
    (a : ι → ℝ) (ha : ∀ j ∈ s, 0 < a j) (q t e : ℝ)
    (he : e = 1 ∨ e = -1) (hab : e = 1 → a b < 1)
    (hq : q = 1 - ∑ j ∈ s, a j ^ 2) (ht : t ≤ e - ∑ j ∈ s, a j)
    (hor : q ≤ 0 → 0 ≤ t) :
    0 < q ∧ t < Real.sqrt q ∧ (e = -1 → t ≤ -Real.sqrt q) := by
  have he1 : e ≤ 1 := by rcases he with rfl|rfl <;> norm_num
  have hp := sum_pos ha ⟨b, hb⟩
  have hsq (h : ∑ j ∈ s, a j ≤ 1) (j) (hj : j ∈ s) : a j ^ 2 ≤ a j := by
    have hu := (single_le_sum (f := a) (fun k hk => (ha k hk).le) hj).trans h
    nlinarith only [mul_le_mul_of_nonneg_left hu (ha j hj).le]
  have hpos : 0 < q := by
    by_contra! h
    have ht0 := hor h
    have hu : ∑ j ∈ s, a j ≤ 1 := by linarith
    have heq : e = 1 := he.resolve_right (by linarith)
    have hlt : a b ^ 2 < a b := by nlinarith [ha b hb, hab heq]
    have := sum_lt_sum (hsq hu) ⟨b, hb, hlt⟩
    linarith
  refine ⟨hpos, ?_, ?_⟩
  · by_cases h : ∑ j ∈ s, a j < 1
    · refine lt_of_le_of_lt (by linarith : t ≤ 1 - ∑ j ∈ s, a j) ?_
      apply Real.lt_sqrt_of_sq_lt
      nlinarith only [hq, sum_le_sum (hsq h.le), mul_pos hp (sub_pos.mpr h)]
    · linarith [Real.sqrt_pos.mpr hpos]
  · intro hn
    have hn0 : 0 ≤ ∑ j ∈ s, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have hu : Real.sqrt q ≤ 1 := by nlinarith [Real.sq_sqrt hpos.le]
    linarith

/-- Project one outside coordinate off the chosen family and normalize. -/
private theorem proj_residual (A : SignedData ι)
    (hor : ∀ x, (∀ l, 0 ≤ x l) → A.Q x x ≤ 0 → 0 ≤ A.σ x)
    {b : ι} (hb : A.σ (axis b) = -1) {s : Finset ι} {h : ι → Vec ι}
    (H : proj_good A b s h) (i : ι) (hi : i ∉ s) :
    ∃ v : Vec ι, (∀ l, 0 ≤ v l) ∧ (∀ j ∈ s, A.Q v (h j) = 0) ∧ A.Q v v = 1 ∧
      A.σ v < 1 ∧ (A.σ (axis i) = -1 → A.σ v ≤ -1) ∧
      (∀ k ∉ s, k ≠ i → A.Q (axis k) v < 0) ∧
      ∀ z, (∀ j ∈ s, A.Q z (h j) = 0) → A.Q z (axis i) < 0 → A.Q z v < 0 := by
  let a j := -A.Q (axis i) (h j)
  have ha (j) (hj : j ∈ s) : 0 < a j := neg_pos.mpr ((H.2.2.1 j hj).2.2 i hi)
  let w := axis i + ∑ j ∈ s, a j • h j
  have hw (l) : 0 ≤ w l := by
    have hei : 0 ≤ axis i l := by by_cases e : l = i <;> simp [axis, e]
    unfold w
    rw [Pi.add_apply, Finset.sum_apply]
    exact add_nonneg hei (sum_nonneg fun j hj =>
      mul_nonneg (ha j hj).le ((H.2.2.1 j hj).1 l))
  have eval (z) : A.Q z w = A.Q z (axis i) + ∑ j ∈ s, a j * A.Q z (h j) := by
    simp only [w, map_add, map_sum, map_smul, smul_eq_mul]
  have ho (j) (hj : j ∈ s) : A.Q w (h j) = 0 := by
    rw [A.sym, eval, sum_eq_single_of_mem j hj]
    · rw [H.2.2.2 j hj j hj, ite_eq_left rfl, A.sym (h j) (axis i)]
      unfold a
      ring
    · intro k hk hkj
      rw [H.2.2.2 j hj k hk, ite_eq_right hkj.symm, mul_zero]
  have hz (z) (hzo : ∀ j ∈ s, A.Q z (h j) = 0) : A.Q z w = A.Q z (axis i) := by
    rw [eval, sum_eq_zero fun j hj => by rw [hzo j hj, mul_zero], add_zero]
  have hq : A.Q w w = 1 - ∑ j ∈ s, a j ^ 2 := by
    rw [hz w ho, A.sym, eval, A.diag, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by unfold a; ring
  have ht : A.σ w ≤ A.σ (axis i) - ∑ j ∈ s, a j := by
    simp only [w, map_add, map_sum, map_smul, smul_eq_mul, sub_eq_add_neg, ← sum_neg_distrib]
    exact add_le_add le_rfl (sum_le_sum fun j hj => by
      simpa using mul_le_mul_of_nonneg_left (H.2.2.1 j hj).2.1 (ha j hj).le)
  have hab (e : A.σ (axis i) = 1) : a b < 1 := by
    unfold a
    rw [H.2.1]
    linarith only [A.cross i b e hb]
  obtain ⟨hp, ht1, htm⟩ :=
    proj_bounds s H.1 a ha _ _ _ (A.sign i) hab hq ht (hor w hw)
  let r := Real.sqrt (A.Q w w)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  refine ⟨r⁻¹ • w, fun l => mul_nonneg (inv_pos.mpr hr).le (hw l), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [map_smul, LinearMap.smul_apply, ho j hj, smul_zero]
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have hs : r ^ 2 = A.Q w w := Real.sq_sqrt hp.le
    rw [← hs]
    field_simp
  · rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hr, mul_one]
    exact ht1
  · intro he
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hr, mul_neg_one]
    exact htm he
  · intro k hk hki
    rw [map_smul, smul_eq_mul, eval]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr)
      (add_neg_of_neg_of_nonpos (A.off k i hki) (sum_nonpos fun j hj =>
        mul_nonpos_of_nonneg_of_nonpos (ha j hj).le ((H.2.2.1 j hj).2.2 k hk).le))
  · intro z hzo hzneg
    rw [map_smul, smul_eq_mul, hz z hzo]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) hzneg

/-- For a largest admissible family, every residual has signed sum strictly
between −1 and 1, so the family accounts for every negative coordinate. -/
theorem project_once (A : SignedData ι)
    (hor : ∀ x, (∀ i, 0 ≤ x i) → A.Q x x ≤ 0 → 0 ≤ A.σ x)
    (hb : ∃ i, A.σ (axis i) = -1) :
    ∃ (s : Finset ι) (h : s → Vec ι) (u : (↥(sᶜ : Finset ι)) → Vec ι),
      (∀ i, A.σ (axis i) = -1 → i ∈ s) ∧ (∀ j, A.σ (h j) ≤ -1) ∧
      (∀ j k, A.Q (h j) (h k) = if j = k then 1 else 0) ∧
      (∀ i j, A.Q (u i) (h j) = 0) ∧ (∀ i, A.Q (u i) (u i) = 1) ∧
      (∀ i, |A.σ (u i)| < 1) ∧ (∀ i k, i ≠ k → A.Q (u i) (u k) < 0) := by
  classical
  obtain ⟨b, hb⟩ := hb
  let T := univ.filter (fun s : Finset ι => ∃ h, proj_good A b s h)
  have ht : T.Nonempty := ⟨{b}, mem_filter.mpr
    ⟨mem_univ _, axis, proj_start A b hb⟩⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image T card ht
  obtain ⟨h, H⟩ := (mem_filter.mp hs).2
  have hn (i : ↥(sᶜ : Finset ι)) : i.val ∉ s := mem_compl.mp i.property
  choose u hu ho hq hup hneg hpair hz using
    (fun i : ↥(sᶜ : Finset ι) => proj_residual A hor hb H i.val (hn i))
  have hlo (i : ↥(sᶜ : Finset ι)) : -1 < A.σ (u i) := by
    by_contra! hle
    have H' := proj_extend A H (hn i) (u i) (hu i) hle (ho i) (hq i) (hpair i)
    exact (card_lt_card (ssubset_insert (hn i))).not_ge
      (hmax _ (mem_filter.mpr ⟨mem_univ _, _, H'⟩))
  refine ⟨s, fun j => h j.val, u, ?_, fun j => (H.2.2.1 _ j.property).2.1, ?_,
    fun i j => ho i _ j.property, hq, fun i => abs_lt.mpr ⟨hlo i, hup i⟩, ?_⟩
  · intro i he
    by_contra hi
    let j : ↥(sᶜ : Finset ι) := ⟨i, mem_compl.mpr hi⟩
    exact (hlo j).not_ge (hneg j he)
  · intro j k
    simpa [Subtype.val_inj] using H.2.2.2 _ j.property _ k.property
  · intro i k hik
    apply hz k (u i) (ho i)
    rw [A.sym]
    exact hpair i _ (hn k) (fun e => hik (Subtype.ext e.symm))

/-! ## 7. Balancing and counting dimensions -/

/-- A rank-one correction to an identity Gram matrix loses at most one dimension. -/
private theorem bal_dim {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] (f : J → E) (s : J → ℝ) (α : ℝ)
    (h : ∀ i j, ⟪f i, f j⟫ = (if i = j then 1 else 0) - s i * (s j / α)) :
    Fintype.card J ≤ finrank ℝ E + 1 := by
  let w (i : J) := (f i, s i)
  have hw : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.mpr fun c he j => ?_
    have hf : ∑ i, c i • f i = 0 := by
      simpa [Prod.fst_sum, w] using congrArg Prod.fst he
    have hs : ∑ i, c i * s i = 0 := by
      simpa [Prod.snd_sum, w] using congrArg Prod.snd he
    have hz : ⟪∑ i, c i • f i, f j⟫ = 0 := by rw [hf, inner_zero_left]
    simpa [sum_inner, real_inner_smul_left, h, mul_sub, sum_sub_distrib,
      mul_ite, ← mul_assoc, ← sum_mul, hs] using hz
  simpa [finrank_prod] using hw.fintype_card_le_finrank

/-- Normalize the balanced images, using |tᵢ| < 1 on each factor. -/
private theorem bal_normalize {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype K] {m : ℕ} (x : K → E) (t : K → ℝ) {α : ℝ}
    (hα : 0 < α) (hm : (m : ℝ) ≤ α) (ht : ∀ i, |t i| < 1)
    (hn : ∀ i, ‖x i‖ ^ 2 = 1 + t i * (t i / α))
    (hp : ∀ i j, i ≠ j → ⟪x i, x j⟫ < t i * (t j / α)) :
    CodeIn m (Fintype.card K) (finrank ℝ E) := by
  have hx (i) : 0 < ‖x i‖ := by
    have h := hn i
    rw [← mul_div_assoc, ← sq] at h
    exact lt_of_not_ge fun hle => by
      rw [le_antisymm hle (norm_nonneg _)] at h
      linarith [div_nonneg (sq_nonneg (t i)) hα.le]
  have hb (i) : ((m : ℝ) + 1) * (t i) ^ 2 ≤ α * ‖x i‖ ^ 2 := by
    have hs := (sq_lt_one_iff_abs_lt_one _).mpr (ht i)
    rw [hn, mul_add, mul_one, mul_left_comm α, mul_div_cancel₀ _ hα.ne']
    nlinarith [mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α := ℝ) m)]
  have hpair (i j) (hij : i ≠ j) : ⟪x i, x j⟫ * ((m : ℝ) + 1) < ‖x i‖ * ‖x j‖ := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (hp i j hij) (by positivity))
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ hα).mpr
    apply le_of_sq_le_sq _ (by positivity)
    have h := mul_le_mul (hb i) (hb j) (by positivity) (by positivity)
    convert h using 1 <;> ring
  let e := (Fintype.equivFin K).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, le_rfl,
    fun i => ‖x (e i)‖⁻¹ • x (e i), ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx _)),
      inv_mul_cancel₀ (hx _).ne', one_pow]
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right]
    have hi := hx (e i)
    have hj := hx (e j)
    field_simp
    exact hpair _ _ (e.injective.ne hij)

/-- Balance the two families into ker σ. The first family costs at least
card J − 1 dimensions, and the second gives a code in its orthogonal complement. -/
theorem balance_count {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] {m D : ℕ}
    (hm : 0 < m) (hmJ : m ≤ Fintype.card J) (A : SignedData ι)
    (T : Vec ι →ₗ[ℝ] Eucl D)
    (hT : ∀ x y, A.σ x = 0 → A.σ y = 0 → ⟪T x, T y⟫ = A.Q x y)
    (h : J → Vec ι) (u : K → Vec ι)
    (hs : ∀ j, A.σ (h j) ≤ -1)
    (hon : ∀ j k, A.Q (h j) (h k) = if j = k then 1 else 0)
    (ho : ∀ i j, A.Q (u i) (h j) = 0) (hu : ∀ i, A.Q (u i) (u i) = 1)
    (ht : ∀ i, |A.σ (u i)| < 1)
    (hp : ∀ i k, i ≠ k → A.Q (u i) (u k) < 0) :
    ∃ k, CodeIn m (Fintype.card K) k ∧ Fintype.card J - 1 + k ≤ D := by
  let b := ∑ j, A.σ (h j) • h j
  let α := A.σ b
  have hh (j) : A.Q (h j) b = A.σ (h j) := by
    simp [b, map_sum, hon, mul_ite]
  have h0 (i) : A.Q (u i) b = 0 := by simp [b, map_sum, ho]
  have hbb : A.Q b b = α := by
    simp [α, b, map_sum, hon, mul_ite]
  have hma : (m : ℝ) ≤ α := by
    refine (Nat.cast_le.mpr hmJ).trans ?_
    have he : α = ∑ j, A.σ (h j) * A.σ (h j) := by simp [α, b, map_sum]
    rw [he]
    simpa using sum_le_sum (s := univ) (f := fun _ => (1 : ℝ))
      (g := fun j => A.σ (h j) * A.σ (h j)) fun j _ => by nlinarith [hs j]
  have ha : 0 < α := lt_of_lt_of_le (by exact_mod_cast hm) hma
  let P (x : Vec ι) := T (x - (A.σ x / α) • b)
  have hk (x) : A.σ (x - (A.σ x / α) • b) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, show A.σ b = α from rfl, div_mul_cancel₀ _ ha.ne', sub_self]
  have hP (x y) : ⟪P x, P y⟫ = A.Q x y - (A.σ x / α) * A.Q y b -
      (A.σ y / α) * (A.Q x b - A.σ x) := by
    unfold P
    rw [hT _ _ (hk x) (hk y)]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hbb, A.sym b y, div_mul_cancel₀ _ ha.ne']
  let V := Submodule.span ℝ (Set.range fun j => P (h j))
  have hdim : Fintype.card J ≤ finrank ℝ V + 1 := by
    let f : J → V := fun j => ⟨P (h j), Submodule.subset_span (Set.mem_range_self j)⟩
    refine bal_dim f (fun j => A.σ (h j)) α ?_
    intro i j
    change ⟪P (h i), P (h j)⟫ = _
    rw [hP, hh, hh, hon]
    ring
  have horth (i) : P (u i) ∈ Vᗮ := by
    apply (V.mem_orthogonal' _).mpr
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [hP, ho, h0, hh]
      ring
    | zero => exact inner_zero_right _
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul _ _ _ hx => rw [real_inner_smul_right, hx, mul_zero]
  let g : K → ↥(Vᗮ) := fun i => ⟨P (u i), horth i⟩
  refine ⟨finrank ℝ (Vᗮ), bal_normalize g (fun i => A.σ (u i)) ha hma ht ?_ ?_, ?_⟩
  · intro i
    rw [← real_inner_self_eq_norm_sq]
    change ⟪P (u i), P (u i)⟫ = _
    rw [hP, h0, hu]
    ring
  · intro i j hij
    change ⟪P (u i), P (u j)⟫ < _
    rw [hP, h0, h0]
    linarith only [hp i j hij]
  · have hdim' := V.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hdim'
    omega

theorem append_axes {a b d m : ℕ} (hab : a ≤ b) (h : CodeIn m a d) :
    CodeIn m b (d + (b - a)) := by
  obtain ⟨E, hE, hI, hF, hd, u, hu, hp⟩ := h
  let F := EuclideanSpace ℝ (Fin (b - a))
  let e (i : Fin (b - a)) : F := EuclideanSpace.single i (1 : ℝ)
  let v : Fin a ⊕ Fin (b - a) → WithLp 2 (E × F) :=
    Sum.elim (fun i => WithLp.toLp 2 (u i, 0)) (fun i => WithLp.toLp 2 (0, e i))
  let f : Fin b ≃ Fin a ⊕ Fin (b - a) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega)
  have ht : 0 < (1:ℝ) / ((m : ℝ) + 1) := by positivity
  have hpair (i j : Fin a ⊕ Fin (b - a)) (hij : i ≠ j) :
      ⟪v i, v j⟫ < 1 / ((m : ℝ) + 1) := by
    rw [WithLp.prod_inner_apply]
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hij
    · simpa [v] using hp i j hij
    · simpa [v] using ht
    · simpa [v] using ht
    · simpa [v, e, F, EuclideanSpace.inner_single_left, hij] using ht
  have hv (i : Fin a ⊕ Fin (b - a)) : ‖v i‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    cases i <;> simp [v, e, F, hu]
  refine ⟨WithLp 2 (E × F), inferInstance, inferInstance, inferInstance, ?_,
    v ∘ f, fun i => hv (f i), fun i j hne => hpair _ _ (f.injective.ne hne)⟩
  rw [(WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq, finrank_prod]
  unfold F
  rw [finrank_euclideanSpace_fin]
  exact Nat.add_le_add_right hd _

/-! ## Completing the code with fresh orthogonal axes -/

private def flip_form (A : SignedData ι) : SignedData ι where
  Q := A.Q
  σ := -A.σ
  sym := A.sym
  diag := A.diag
  off := A.off
  sign i := by
    rcases A.sign i with h|h <;> simp [h]
  cross i j hi hj := by
    rw [A.sym]
    change -A.σ (axis i) = 1 at hi
    change -A.σ (axis j) = -1 at hj
    exact A.cross j i (by linarith) (by linarith)
  pos x hx := A.pos x (neg_eq_zero.mp hx)

variable {m n : ℕ}

private theorem oriented_code (hm : 0 < m) (hc : Fintype.card ι = m + n)
    (A : SignedData ι) (T : Vec ι →ₗ[ℝ] Eucl D)
    (hT : ∀ x y, A.σ x = 0 → A.σ y = 0 → ⟪T x, T y⟫ = A.Q x y)
    (hor : ∀ x, (∀ i, 0 ≤ x i) → A.Q x x ≤ 0 → 0 ≤ A.σ x)
    (f : Fin m → ι) (hf : Function.Injective f) (hn : ∀ i, A.σ (axis (f i)) = -1) :
    ∃ k, CodeIn m n k ∧ m - 1 + k ≤ D := by
  obtain ⟨s, h, u, hs, hh, hon, ho, hu, ht, hp⟩ :=
    project_once A hor ⟨_, hn ⟨0, hm⟩⟩
  let g : Fin m → s := fun i => ⟨f i, hs _ (hn i)⟩
  have hj : m ≤ Fintype.card s := by
    have hg : Function.Injective g := fun _ _ he => hf (congrArg Subtype.val he)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  obtain ⟨k, hcode, hdim⟩ := balance_count hm hj A T hT h u hh hon ho hu ht hp
  have hcount : Fintype.card s + Fintype.card (↥(sᶜ : Finset ι)) = m + n := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, ← hc]
    exact Nat.add_sub_of_le (card_le_univ s)
  have he : Fintype.card (↥(sᶜ : Finset ι)) ≤ n := by omega
  exact ⟨_, append_axes he hcode, by omega⟩

/-- The projection gives a code for the larger part, whichever sign was chosen. -/
theorem extract_code (hm : 0 < m) (hmn : m ≤ n) (h : UnitModel m n D) :
    ∃ k, CodeIn m n k ∧ m - 1 + k ≤ D := by
  obtain ⟨A, T, hl, hr, hT⟩ := model_form h
  have hc : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rcases orient A with hor | hor
  · let f : Fin m → Fin m ⊕ Fin n := fun i => Sum.inr (Fin.castLE hmn i)
    exact oriented_code hm hc A T hT hor f
      (Sum.inr_injective.comp (Fin.castLE_injective hmn)) (fun i => hr _)
  · have hT' (x y) (hx : (flip_form A).σ x = 0) (hy : (flip_form A).σ y = 0) :
        ⟪T x, T y⟫ = (flip_form A).Q x y :=
      hT _ _ (neg_eq_zero.mp hx) (neg_eq_zero.mp hy)
    exact oriented_code hm hc (flip_form A) T hT'
      (fun x hx hq => neg_nonneg.mpr (hor x hx hq)) Sum.inl Sum.inl_injective
      (fun i => congrArg Neg.neg (hl i))

end Projection

/-! ## 8. The balanced case -/

/-- Count the extra code dimensions before generalizing to unequal sizes. -/
theorem balanced_iff {n D : ℕ} (hn : 0 < n) :
    UnitModel n n D ↔ n - 1 + (n + 1) / 2 ≤ D := by
  refine ⟨fun h => ?_, upper hn (code_upper n n)⟩
  obtain ⟨k, hc, hk⟩ := extract_code hn le_rfl h
  rw [← kappa_balanced]
  exact (Nat.add_le_add_left (kappa_le hc) _).trans hk

theorem balanced {n : ℕ} (hn : 0 < n) :
    sph n n = n - 1 + (n + 1) / 2 := by
  have h : IsLeast {d | UnitGraph (completeBipartiteGraph (Fin n) (Fin n)) d}
      (n - 1 + (n + 1) / 2) := by
    simp only [graph_iff, balanced_iff hn]
    exact isLeast_Ici
  exact h.csInf_eq

/-! ## 9. Arbitrary sizes and the original conjecture -/

theorem lower (ha : 0 < a) (hab : a ≤ b) (h : UnitModel a b D) :
    a - 1 + kappa a b ≤ D := by
  obtain ⟨k, hc, hk⟩ := extract_code ha hab h
  exact (Nat.add_le_add_left (kappa_le hc) _).trans hk

/-- Both directions, in every ambient dimension. -/
theorem unitModel_iff (ha : 0 < a) (hab : a ≤ b) :
    UnitModel a b D ↔ a - 1 + kappa a b ≤ D :=
  ⟨lower ha hab, upper ha (kappa_spec a b)⟩

theorem least_dispersed (ha : 0 < a) (b : ℕ) :
    IsLeast {k | Dispersed a b k} (kappa a b) :=
  ⟨(dispersed_iff_code ha).mpr (kappa_spec a b),
    fun _ h => kappa_le ((dispersed_iff_code ha).mp h)⟩

/-- The minimum over sphere dimensions is attained, and is positive for b > 0. -/
theorem least_dimension (ha : 0 < a) (hb : 0 < b) :
    IsLeast {k | 0 < k ∧ b ≤ N k a} (kappa a b) := by
  have h := least_dispersed ha b
  exact ⟨⟨kappa_pos a hb, le_N_iff.mpr h.1⟩, fun _ hk => h.2 (le_N_iff.mp hk.2)⟩

theorem d_eq (ha : 0 < a) (hb : 0 < b) : d a b = a - 1 + kappa a b :=
  congrArg (a - 1 + ·) (least_dimension ha hb).csInf_eq

theorem least_model (ha : 0 < a) (hab : a ≤ b) :
    IsLeast {D | UnitGraph (completeBipartiteGraph (Fin a) (Fin b)) D} (a - 1 + kappa a b) := by
  simp only [graph_iff, unitModel_iff ha hab]
  exact isLeast_Ici

theorem maehara (ha : 0 < a) (hab : a ≤ b) :
    sph a b = a - 1 + kappa a b := (least_model ha hab).csInf_eq

/-- Maehara's conjecture, Discrete & Computational Geometry 6 (1991), p. 58. -/
theorem conjecture {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    sphericity (completeBipartiteGraph (Fin m) (Fin n)) = d m n :=
  (maehara hm hmn).trans (d_eq hm (hm.trans_le hmn)).symm

theorem maehara_original (ha : 0 < a) (hab : a ≤ b) :
    sph a b = a - 1 + sInf {k : ℕ | Dispersed a b k} := by
  rw [maehara ha hab, (least_dispersed ha b).csInf_eq]

theorem sph_symm (a b : ℕ) : sph a b = sph b a := by
  have flip {m n k : ℕ} : UnitModel m n k → UnitModel n m k := by
    rintro ⟨x, y, hxy, px, py, pc⟩
    exact ⟨y, x, fun j i => (hxy i j).symm, py, px, fun j i => by rw [dist_comm]; exact pc i j⟩
  simp only [sph, sphericity, graph_iff]
  exact congrArg sInf (Set.ext fun _ => ⟨flip, flip⟩)

/-- Arbitrary ordering of the two parts. -/
theorem general (ha : 0 < a) (hb : 0 < b) :
    sph a b = min a b - 1 + kappa (min a b) (max a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,maehara ha h]
  · rw [min_eq_right h,max_eq_left h,sph_symm,maehara hb h]

/-- The complete statement without any locally defined predicates.
The graph minimum is attained. On the right, a set of at least n points
on the displayed sphere must have all distinct pairs farther than 1 apart. -/
theorem paper_statement {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    IsLeast {D : ℕ | ∃ f : (Fin m ⊕ Fin n) ↪ EuclideanSpace ℝ (Fin D),
      ∀ i j, i ≠ j → ((completeBipartiteGraph (Fin m) (Fin n)).Adj i j ↔ dist (f i) (f j) ≤ 1)}
    (m - 1 + sInf {k : ℕ | 0 < k ∧ ∃ S : Set (EuclideanSpace ℝ (Fin k)),
      S ⊆ Metric.sphere 0 (Real.sqrt (((m : ℝ) + 1) / (2 * m))) ∧ S.Nonempty ∧
      S.Pairwise (fun x y => 1 < dist x y) ∧ (n : ENat) ≤ S.encard}) := by
  let P (k : ℕ) := ∃ S : Set (Eucl k), S ⊆ Metric.sphere 0 (radius m) ∧ S.Nonempty ∧
    S.Pairwise (fun x y => 1 < dist x y) ∧ (n : ENat) ≤ S.encard
  have he : {k | 0 < k ∧ P k} = {k | 0 < k ∧ n ≤ N k m} := by
    ext k
    refine and_congr_right fun hk => ?_
    have h := N_isMaximum m hk
    constructor
    · rintro ⟨S, hs, hne, hp, hn⟩
      exact_mod_cast hn.trans (h.2 ⟨S, hs, hne, hp, rfl⟩)
    · intro hn
      obtain ⟨S, hs, hne, hp, hc⟩ := h.1
      exact ⟨S, hs, hne, hp, by rw [hc]; exact_mod_cast hn⟩
  change IsLeast {D | UnitGraph (completeBipartiteGraph (Fin m) (Fin n)) D}
    (m - 1 + sInf {k | 0 < k ∧ P k})
  rw [he, (least_dimension hm (hm.trans_le hmn)).csInf_eq]
  exact least_model hm hmn

/-! ## 10. The two formulas as printed -/

theorem halfUp {n : ℕ} (hn : 0 < n) :
    ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  apply (Nat.ceil_eq_iff (by omega)).2
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show ((n + 1) / 2 - 1) * 2 < n by omega)
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show n ≤ (n + 1) / 2 * 2 by omega)

/-- Theorem A with both real ceilings and the graph definition of sphericity. -/
theorem theoremA (hn : 0 < n) :
    sph n n = n - 1 + ⌈(n : ℝ) / 2⌉₊ ∧ sph n n = ⌈3 * (n : ℝ) / 2⌉₊ - 1 := by
  have hmin : IsLeast {d | UnitGraph (completeBipartiteGraph (Fin n) (Fin n)) d}
      (n - 1 + (n + 1) / 2) := by
    simp only [graph_iff, balanced_iff hn]
    exact isLeast_Ici
  have hs : sph n n = n - 1 + (n + 1) / 2 := hmin.csInf_eq
  have he := halfUp (n := 3 * n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  rw [hs, halfUp hn, he]
  omega

/-- Theorem B in the original dispersed-point notation, for either order. -/
theorem theoremB (ha : 0 < a) (hb : 0 < b) :
    sph a b = min a b - 1 + sInf {k : ℕ | 0 < k ∧ max a b ≤ N k (min a b)} := by
  rw [general ha hb, (least_dimension (lt_min ha hb)
    (lt_of_lt_of_le ha (le_max_left a b))).csInf_eq]

end Biclique
end

#print axioms Biclique.conjecture
#print axioms Biclique.paper_statement
#print axioms Biclique.theoremA
#print axioms Biclique.theoremB
