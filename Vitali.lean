import Mathlib

/-!
# A non-measurable set of reals (Vitali)

`vitaliSet` picks one representative in `[0,1]` from each coset of `ℚ` in `ℝ`.
We prove it is not even null-measurable for `volume` (i.e. not Lebesgue measurable),
and deduce the commissioned `∃ s : Set ℝ, ¬ MeasurableSet s`.
-/

open MeasureTheory Set

noncomputable section

namespace LeanLab.Vitali

/-- The rationals as an additive subgroup of `ℝ`. -/
def Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

lemma mem_Q {x : ℝ} : x ∈ Q ↔ ∃ q : ℚ, (q : ℝ) = x := Iff.rfl

lemma ratCast_mem_Q (q : ℚ) : (q : ℝ) ∈ Q := ⟨q, rfl⟩

/-- Every coset meets `[0,1]`. -/
lemma exists_rep (c : ℝ ⧸ Q) : ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (x : ℝ ⧸ Q) = c := by
  induction c using QuotientAddGroup.induction_on with
  | H y =>
    refine ⟨y - ⌊y⌋, ⟨by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y]⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    have : -(y - ⌊y⌋) + y = ((⌊y⌋ : ℚ) : ℝ) := by push_cast; ring
    rw [this]; exact ratCast_mem_Q _

/-- The chosen representative of a coset. -/
def rep (c : ℝ ⧸ Q) : ℝ := Classical.choose (exists_rep c)

lemma rep_mem (c : ℝ ⧸ Q) : rep c ∈ Icc (0 : ℝ) 1 := (Classical.choose_spec (exists_rep c)).1

lemma mk_rep (c : ℝ ⧸ Q) : ((rep c : ℝ) : ℝ ⧸ Q) = c := (Classical.choose_spec (exists_rep c)).2

/-- The Vitali set. -/
def vitaliSet : Set ℝ := range rep

lemma vitaliSet_subset : vitaliSet ⊆ Icc 0 1 := by
  rintro _ ⟨c, rfl⟩; exact rep_mem c

/-- Two points of the Vitali set differing by a rational are equal. -/
lemma eq_of_sub_rat {v w : ℝ} (hv : v ∈ vitaliSet) (hw : w ∈ vitaliSet) (q : ℚ)
    (h : w = v + q) : v = w := by
  obtain ⟨c, rfl⟩ := hv
  obtain ⟨d, rfl⟩ := hw
  have : c = d := by
    rw [← mk_rep c, ← mk_rep d, QuotientAddGroup.eq, h]
    simpa using ratCast_mem_Q q
  rw [this]

/-- Rational translates `V - q` cover `[0,1]`. -/
lemma Icc_subset_iUnion : Icc (0 : ℝ) 1 ⊆ ⋃ q : ℚ, (· + (q : ℝ)) ⁻¹' vitaliSet := by
  intro x _
  have hx : -x + rep (x : ℝ ⧸ Q) ∈ Q := by
    rw [← QuotientAddGroup.eq, mk_rep]
  obtain ⟨q, hq⟩ := hx
  refine mem_iUnion.2 ⟨q, ?_⟩
  show x + (q : ℝ) ∈ vitaliSet
  have : x + (q : ℝ) = rep (x : ℝ ⧸ Q) := by
    have hq' : ((q : ℚ) : ℝ) = -x + rep (x : ℝ ⧸ Q) := hq
    rw [hq']; ring
  rw [this]; exact ⟨_, rfl⟩

/-- Step 1 (no measurability used): the Vitali set has positive outer measure. -/
lemma volume_vitaliSet_ne_zero : volume vitaliSet ≠ 0 := by
  intro h0
  have hnull : volume (⋃ q : ℚ, (· + (q : ℝ)) ⁻¹' vitaliSet) = 0 := by
    apply measure_iUnion_null
    intro q
    rw [measure_preimage_add_right]; exact h0
  have : volume (Icc (0 : ℝ) 1) = 0 := measure_mono_null Icc_subset_iUnion hnull
  simp [Real.volume_Icc] at this

/-- The translates used in step 2: `r n = 1/(n+1)`. -/
def r (n : ℕ) : ℚ := 1 / (n + 1)

lemma r_injective : Function.Injective r := by
  intro m n h
  simp only [r, one_div, inv_inj] at h
  norm_cast at h
  omega

lemma r_mem (n : ℕ) : (r n : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [r, one_div, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])⟩

/-- The translate `V - r n`. -/
def T (n : ℕ) : Set ℝ := (· + (r n : ℝ)) ⁻¹' vitaliSet

/-- The translates `V - r n` are pairwise disjoint. -/
lemma pairwise_disjoint : Pairwise (Function.onFun Disjoint T) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x hm hn
  simp only [T, mem_preimage] at hm hn
  have := eq_of_sub_rat hm hn (r n - r m) (by push_cast; ring)
  exact hmn (r_injective (by exact_mod_cast (add_left_cancel this)))

/-- The translates sit inside `[-1,1]`. -/
lemma iUnion_T_subset : (⋃ n : ℕ, T n) ⊆ Icc (-1 : ℝ) 1 := by
  refine Set.iUnion_subset fun n x hx ↦ ?_
  have h := vitaliSet_subset hx
  have hr := r_mem n
  simp only [mem_Icc] at h hr ⊢
  constructor <;> linarith

/-- Main theorem (strong form): the Vitali set is not Lebesgue measurable. -/
theorem not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume := by
  intro hV
  have hmeas : ∀ n : ℕ, NullMeasurableSet (T n) volume := fun n ↦
    hV.preimage (measurePreserving_add_right volume (r n : ℝ)).quasiMeasurePreserving
  have hsum : volume (⋃ n : ℕ, T n) = ⊤ := by
    rw [measure_iUnion₀ (fun m n h ↦ (pairwise_disjoint h).aedisjoint) hmeas]
    simp only [T, measure_preimage_add_right]
    exact ENNReal.tsum_const_eq_top_of_ne_zero volume_vitaliSet_ne_zero
  have hle := measure_mono (μ := volume) iUnion_T_subset
  rw [hsum, Real.volume_Icc] at hle
  exact absurd (top_le_iff.1 hle) ENNReal.ofReal_ne_top

/-- **The commissioned statement.** There is a set of reals that is not measurable
for ℝ's standard measurable structure (the one carrying `volume`). -/
theorem exists_not_measurableSet : ∃ s : Set ℝ, ¬ MeasurableSet s :=
  ⟨vitaliSet, fun h ↦ not_nullMeasurableSet_vitaliSet h.nullMeasurableSet⟩

end LeanLab.Vitali

end

#print axioms LeanLab.Vitali.exists_not_measurableSet
#print axioms LeanLab.Vitali.not_nullMeasurableSet_vitaliSet
