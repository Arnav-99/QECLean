import Mathlib.Tactic
import QEC.Stabilizer.Codes.Toric.Decoder
import QEC.Stabilizer.Codes.Toric.Distance

/-!
# Minimum-weight decoders correct up to `⌊(d - 1) / 2⌋` errors

For any decoder satisfying the `ToricMWPMDecoder` interface
(`Toric/Decoder.lean`) and any `d` with
`HasCodeDistance (toricStabilizerCode L) d`, every X error and every Z error
of weight at most `⌊(d - 1) / 2⌋` is corrected: error times correction is a
stabilizer element, so it acts trivially on the codespace.

The proof uses only the interface (`syndrome_correction`,
`weight_correction_le`) and the distance, never the internals of a decoder.

## The argument (X sector)

Let `e` be the error chain with `|e| ≤ ⌊(d - 1) / 2⌋` and `R` the correction.

1. Minimality (`weight_correction_le`) gives `|R| ≤ |e|`.
2. So the residual `e + R` has `|e + R| ≤ |e| + |R| ≤ 2⌊(d - 1) / 2⌋ ≤ d - 1`.
3. The residual has zero syndrome (`xResidual_mem_toricCycles`): it is a
   cycle.
4. A cycle that is not a boundary encodes a nontrivial logical
   (`xNontrivialLogical_iff_cycle_not_boundary`) and so, by the distance,
   has weight `≥ d`. The residual has weight `< d`, so it is a boundary.
5. A boundary encodes a product of face checks, so `X(e) X(R)` lies in the
   stabilizer group.

The Z sector is the same argument on the dual lattice, with dual cycles
and dual boundaries and products of vertex checks.

## Main declarations

* `ToricMWPMDecoder.xResidual_mem_toricBoundaries`,
  `ToricMWPMDecoder.zResidual_mem_toricDualBoundaries`: chain-level form.
* `ToricMWPMDecoder.xErrorCorrection_mem_stabilizer`,
  `ToricMWPMDecoder.zErrorCorrection_mem_stabilizer`: the corrected operator
  is a stabilizer element.
* `ToricMWPMDecoder.xErrorCorrection_not_nontrivialLogical`,
  `ToricMWPMDecoder.zErrorCorrection_not_nontrivialLogical`: in particular, it
  is not a nontrivial logical operator.
* `…_of_weight_le_half_L` variants: the same with `d = L`, the proven toric
  distance (`toricCodeN_distance_eq_L`).
* `ToricMWPMDecoder.exists_uncorrectable_xError`,
  `ToricMWPMDecoder.exists_uncorrectable_zError`: the bound is tight. For
  every decoder, some error of weight `⌊(d - 1) / 2⌋ + 1` is decoded to a
  residual that wraps the torus, a nontrivial logical operator.
-/

namespace Quantum
namespace Stabilizer
namespace Lattice

open scoped ToricChain
open StabilizerGroup StabilizerGroup.ToricCodeN NQubitPauliGroupElement

/-! ## Weight helpers -/

/-- Chain weight is subadditive: `supp (a + b) ⊆ supp a ∪ supp b`. -/
lemma edgeWeight_add_le {L : ℕ} (a b : C1 L) :
    edgeWeight (a + b) ≤ edgeWeight a + edgeWeight b := by
  classical
  unfold edgeWeight
  calc (edgeSupport (a + b)).card
      ≤ (edgeSupport a ∪ edgeSupport b).card := by
        apply Finset.card_le_card
        intro e he
        simp only [mem_edgeSupport, Pi.add_apply, Finset.mem_union] at he ⊢
        by_contra h
        push Not at h
        exact he (by rw [h.1, h.2, add_zero])
    _ ≤ (edgeSupport a).card + (edgeSupport b).card := Finset.card_union_le _ _

/-- The Pauli weight of the X-string on `c` is the chain weight of `c`. -/
lemma weight_toricXOperatorOfChain {L : ℕ} [Fact (0 < L)] (c : C1 L) :
    weight (toricXOperatorOfChain L c) = edgeWeight c :=
  (toricHomologicalCode L).weight_chainXOperator c

/-- The Pauli weight of the Z-string on `c` is the chain weight of `c`. -/
lemma weight_toricZOperatorOfChain {L : ℕ} [Fact (0 < L)] (c : C1 L) :
    weight (toricZOperatorOfChain L c) = edgeWeight c :=
  (toricHomologicalCode L).weight_chainZOperator c

/-! ## Distance as a statement about chains -/

section DistanceOnChains

variable {L d : ℕ} [Fact (2 ≤ L)]

/-- X sector: a cycle that is not a boundary has weight at least the code
distance, since its X-string is a nontrivial logical operator. -/
theorem le_edgeWeight_of_mem_cycles_not_mem_boundaries
    (hd : HasCodeDistance (toricStabilizerCode L) d) {c : C1 L}
    (hc : c ∈ Z₁ L) (hnb : c ∉ B₁ L) : d ≤ edgeWeight c := by
  have hlog : IsNontrivialLogicalOperator (toricXOperatorOfChain L c)
      (toricStabilizerCode L).toStabilizerGroup :=
    (IsNontrivialLogicalOperator_of_toSubgroup_eq _
      (toricStabilizerCode_subgroup_eq L)).mpr
      ((xNontrivialLogical_iff_cycle_not_boundary L c).mpr ⟨hc, hnb⟩)
  have hpos : 0 < edgeWeight c := by
    refine Nat.pos_of_ne_zero fun h0 => hnb ?_
    rw [MinWeightDecoder.eq_zero_of_edgeWeight_eq_zero h0]
    exact (B₁ L).zero_mem
  rw [← weight_toricXOperatorOfChain] at hpos ⊢
  exact HasCodeDistance.min_weight _ _ hd _ hlog hpos

/-- Z sector: a dual cycle that is not a dual boundary has weight at least
the code distance, since its Z-string is a nontrivial logical operator. -/
theorem le_edgeWeight_of_mem_dualCycles_not_mem_dualBoundaries
    (hd : HasCodeDistance (toricStabilizerCode L) d) {c : C1 L}
    (hc : c ∈ Z¹ L) (hnb : c ∉ B¹ L) : d ≤ edgeWeight c := by
  have hlog : IsNontrivialLogicalOperator (toricZOperatorOfChain L c)
      (toricStabilizerCode L).toStabilizerGroup :=
    (IsNontrivialLogicalOperator_of_toSubgroup_eq _
      (toricStabilizerCode_subgroup_eq L)).mpr
      ((zNontrivialLogical_iff_dualCycle_not_dualBoundary L c).mpr ⟨hc, hnb⟩)
  have hpos : 0 < edgeWeight c := by
    refine Nat.pos_of_ne_zero fun h0 => hnb ?_
    rw [MinWeightDecoder.eq_zero_of_edgeWeight_eq_zero h0]
    exact (B¹ L).zero_mem
  rw [← weight_toricZOperatorOfChain] at hpos ⊢
  exact HasCodeDistance.min_weight _ _ hd _ hlog hpos

end DistanceOnChains

/-! ## Correctness of minimum-weight decoding -/

/-- The residual of a minimum-weight correction is light: when
`|e| ≤ ⌊(d - 1) / 2⌋`, error plus correction has weight at most `d - 1`.
Holds for any single-sector decoder: `|e + R| ≤ |e| + |R| ≤ 2|e|`. -/
lemma MinWeightDecoder.edgeWeight_residual_lt {L d : ℕ} {S : Type*}
    [AddCommGroup S] [Module (ZMod 2) S] {σ : C1 L →ₗ[ZMod 2] S}
    (M : MinWeightDecoder σ) (hd : 1 ≤ d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) : edgeWeight (M.residual e) < d := by
  have hR := M.weight_correction_le e
  have hsum := edgeWeight_add_le e (M.correction e)
  rw [MinWeightDecoder.residual]
  omega

namespace ToricMWPMDecoder

variable {L d : ℕ} [Fact (2 ≤ L)] (D : ToricMWPMDecoder L)

/-! ### X errors -/

/-- **X errors of weight `≤ ⌊(d - 1) / 2⌋` are corrected (chain level).**
The residual `e + R` is a boundary: a cycle of weight `< d` cannot wrap the
torus. -/
theorem xResidual_mem_toricBoundaries
    (hd : HasCodeDistance (toricStabilizerCode L) d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) :
    D.xDecoder.residual e ∈ B₁ L := by
  by_contra hnb
  have hge := le_edgeWeight_of_mem_cycles_not_mem_boundaries hd
    (D.xResidual_mem_toricCycles e) hnb
  have hlt := D.xDecoder.edgeWeight_residual_lt hd.1 e he
  omega

/-- **X errors of weight `≤ ⌊(d - 1) / 2⌋` are corrected.** The error times
the decoder's correction is a stabilizer element, so applying the correction
restores the encoded state. -/
theorem xErrorCorrection_mem_stabilizer
    (hd : HasCodeDistance (toricStabilizerCode L) d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) :
    toricXOperatorOfChain L e * toricXOperatorOfChain L (D.xDecoder.correction e)
      ∈ (toricStabilizerCode L).toStabilizerGroup.toSubgroup := by
  rw [← D.toricXOperatorOfChain_xResidual, toricStabilizerCode_subgroup_eq,
    ← toricHomologicalCode_homologicalStabilizerGroup_toSubgroup_eq]
  have hcl :=
    ((toricHomologicalCode L).chainXOperator_mem_XClosure_iff_mem_boundaries _).mpr
      (D.xResidual_mem_toricBoundaries hd e he)
  exact Subgroup.closure_mono Set.subset_union_right hcl

/-- The corrected X error is not a nontrivial logical operator: decoding
never introduces a logical X fault. -/
theorem xErrorCorrection_not_nontrivialLogical
    (hd : HasCodeDistance (toricStabilizerCode L) d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) :
    ¬ IsNontrivialLogicalOperator
      (toricXOperatorOfChain L e * toricXOperatorOfChain L (D.xDecoder.correction e))
      (toricStabilizerCode L).toStabilizerGroup := fun h =>
  RepresentsNontrivialCoset.not_mem h (D.xErrorCorrection_mem_stabilizer hd e he)

/-! ### Z errors -/

/-- **Z errors of weight `≤ ⌊(d - 1) / 2⌋` are corrected (chain level).**
The residual `e + R` is a dual boundary. -/
theorem zResidual_mem_toricDualBoundaries
    (hd : HasCodeDistance (toricStabilizerCode L) d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) :
    D.zDecoder.residual e ∈ B¹ L := by
  by_contra hnb
  have hge := le_edgeWeight_of_mem_dualCycles_not_mem_dualBoundaries hd
    (D.zResidual_mem_toricDualCycles e) hnb
  have hlt := D.zDecoder.edgeWeight_residual_lt hd.1 e he
  omega

/-- **Z errors of weight `≤ ⌊(d - 1) / 2⌋` are corrected.** The error times
the decoder's correction is a stabilizer element. -/
theorem zErrorCorrection_mem_stabilizer
    (hd : HasCodeDistance (toricStabilizerCode L) d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) :
    toricZOperatorOfChain L e * toricZOperatorOfChain L (D.zDecoder.correction e)
      ∈ (toricStabilizerCode L).toStabilizerGroup.toSubgroup := by
  rw [← D.toricZOperatorOfChain_zResidual, toricStabilizerCode_subgroup_eq,
    ← toricHomologicalCode_homologicalStabilizerGroup_toSubgroup_eq]
  have hcl :=
    ((toricHomologicalCode L).chainZOperator_mem_ZClosure_iff_mem_dualBoundaries _).mpr
      ((toricHomologicalCode_dualBoundaries_eq L).symm ▸
        D.zResidual_mem_toricDualBoundaries hd e he)
  exact Subgroup.closure_mono Set.subset_union_left hcl

/-- The corrected Z error is not a nontrivial logical operator: decoding
never introduces a logical Z fault. -/
theorem zErrorCorrection_not_nontrivialLogical
    (hd : HasCodeDistance (toricStabilizerCode L) d) (e : C1 L)
    (he : edgeWeight e ≤ (d - 1) / 2) :
    ¬ IsNontrivialLogicalOperator
      (toricZOperatorOfChain L e * toricZOperatorOfChain L (D.zDecoder.correction e))
      (toricStabilizerCode L).toStabilizerGroup := fun h =>
  RepresentsNontrivialCoset.not_mem h (D.zErrorCorrection_mem_stabilizer hd e he)

/-! ### Specialization to the proven distance `d = L` -/

/-- X errors of weight `≤ ⌊(L - 1) / 2⌋` are corrected on the `L × L` torus.
-/
theorem xErrorCorrection_mem_stabilizer_of_weight_le_half_L (e : C1 L)
    (he : edgeWeight e ≤ (L - 1) / 2) :
    toricXOperatorOfChain L e * toricXOperatorOfChain L (D.xDecoder.correction e)
      ∈ (toricStabilizerCode L).toStabilizerGroup.toSubgroup :=
  D.xErrorCorrection_mem_stabilizer (toricCodeN_distance_eq_L L) e he

/-- Z errors of weight `≤ ⌊(L - 1) / 2⌋` are corrected on the `L × L` torus.
-/
theorem zErrorCorrection_mem_stabilizer_of_weight_le_half_L (e : C1 L)
    (he : edgeWeight e ≤ (L - 1) / 2) :
    toricZOperatorOfChain L e * toricZOperatorOfChain L (D.zDecoder.correction e)
      ∈ (toricStabilizerCode L).toStabilizerGroup.toSubgroup :=
  D.zErrorCorrection_mem_stabilizer (toricCodeN_distance_eq_L L) e he

end ToricMWPMDecoder

/-! ## Sharpness: an uncorrectable error of weight `⌊(d - 1) / 2⌋ + 1`

The bound above is tight for *every* minimum-weight decoder. Split a
noncontractible loop `ℓ` into two pieces `e₁ + e₂ = ℓ`. Since `ℓ` has zero
syndrome, `e₁` and `e₂` have the same syndrome, so the decoder, which sees
only the syndrome, applies the same correction `R` to both. The two
residuals then add up to `ℓ`:

  `(e₁ + R) + (e₂ + R) = e₁ + e₂ = ℓ`.

So the two residuals cannot both be boundaries, and one of the two errors
is decoded to a residual that wraps the torus: a nontrivial logical.
Splitting the length-`L` loop as `⌈L/2⌉ + ⌊L/2⌋` makes the failing error
weigh exactly `⌊(L - 1) / 2⌋ + 1`. When `L` is odd only the heavier piece
can fail, because the lighter one is within the correctable bound.
-/

/-- The code distance is unique. -/
lemma hasCodeDistance_unique {n k d d' : ℕ} {C : StabilizerCode n k}
    (h : HasCodeDistance C d) (h' : HasCodeDistance C d') : d = d' := by
  obtain ⟨g, hg, hgw⟩ := h.2.2
  obtain ⟨g', hg', hgw'⟩ := h'.2.2
  have h1 := h'.2.1 g hg (by have := h.1; omega)
  have h2 := h.2.1 g' hg' (by have := h'.1; omega)
  omega

/-- **The two halves of a loop cannot both be corrected.** If `e₁ + e₂ = ℓ`
with `ℓ` of zero syndrome, then the residuals of `e₁` and `e₂` sum to `ℓ`.
If `ℓ ∉ B` for a submodule `B`, they cannot both lie in `B`. -/
lemma MinWeightDecoder.residual_not_mem_or {L : ℕ} {S : Type*}
    [AddCommGroup S] [Module (ZMod 2) S] {σ : C1 L →ₗ[ZMod 2] S}
    (M : MinWeightDecoder σ) {B : Submodule (ZMod 2) (C1 L)} {e₁ e₂ ℓ : C1 L}
    (hsum : e₁ + e₂ = ℓ) (hℓ : σ ℓ = 0) (hℓB : ℓ ∉ B) :
    M.residual e₁ ∉ B ∨ M.residual e₂ ∉ B := by
  -- Same syndrome, hence the same correction.
  have hsyn : σ e₂ = σ e₁ := by
    rw [← hsum, map_add] at hℓ
    calc σ e₂ = σ e₁ + (σ e₁ + σ e₂) := by
          rw [← add_assoc, MinWeightDecoder.zmod2_add_self, zero_add]
      _ = σ e₁ := by rw [hℓ, add_zero]
  have hR := M.correction_eq_of_syndrome_eq hsyn
  -- The residuals add up to the loop.
  have hres : M.residual e₁ + M.residual e₂ = ℓ := by
    rw [MinWeightDecoder.residual, MinWeightDecoder.residual, hR, ← hsum,
      show e₁ + M.correction e₁ + (e₂ + M.correction e₁) =
        e₁ + e₂ + (M.correction e₁ + M.correction e₁) by abel,
      MinWeightDecoder.zmod2_add_self, add_zero]
  by_contra h
  push Not at h
  exact hℓB (hres ▸ B.add_mem h.1 h.2)

section RowSegments

variable (L : ℕ) [Fact (0 < L)]

/-- The horizontal edges of row `0` whose column satisfies `p`: a piece of
the horizontal loop `horizontalLoopChain L`. -/
def hRowSegment (p : Fin L → Bool) : C1 L
  | .h x y => if y = zeroCoord L ∧ p x then 1 else 0
  | .v _ _ => 0

/-- The vertical edges of row `0` whose column satisfies `p`: a piece of the
dual loop `verticalVRowChain L`. -/
def vRowSegment (p : Fin L → Bool) : C1 L
  | .h _ _ => 0
  | .v x y => if y = zeroCoord L ∧ p x then 1 else 0

/-- A segment and its complement make up the horizontal loop. -/
lemma hRowSegment_add_not (p : Fin L → Bool) :
    hRowSegment L p + hRowSegment L (fun x => !p x) = horizontalLoopChain L := by
  funext e
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;>
    simp only [hRowSegment, horizontalLoopChain, Pi.add_apply] <;>
    by_cases hy : y = zeroCoord L <;> by_cases hp : p x = true <;> simp [hy, hp]

/-- A segment and its complement make up the dual loop. -/
lemma vRowSegment_add_not (p : Fin L → Bool) :
    vRowSegment L p + vRowSegment L (fun x => !p x) = verticalVRowChain L := by
  funext e
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;>
    simp only [vRowSegment, verticalVRowChain, Pi.add_apply] <;>
    by_cases hy : y = zeroCoord L <;> by_cases hp : p x = true <;> simp [hy, hp]

/-- A horizontal segment weighs as many edges as columns it selects. -/
lemma edgeWeight_hRowSegment (p : Fin L → Bool) :
    edgeWeight (hRowSegment L p) = (Finset.univ.filter fun x => p x = true).card := by
  unfold edgeWeight
  rw [show edgeSupport (hRowSegment L p) =
      (Finset.univ.filter fun x => p x = true).image
        (fun x => EdgeIdx.h x (zeroCoord L)) by
    ext e
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp [edgeSupport, hRowSegment]
    aesop]
  exact Finset.card_image_of_injective _ fun a b hab => (EdgeIdx.h.inj hab).1

/-- A vertical segment weighs as many edges as columns it selects. -/
lemma edgeWeight_vRowSegment (p : Fin L → Bool) :
    edgeWeight (vRowSegment L p) = (Finset.univ.filter fun x => p x = true).card := by
  unfold edgeWeight
  rw [show edgeSupport (vRowSegment L p) =
      (Finset.univ.filter fun x => p x = true).image
        (fun x => EdgeIdx.v x (zeroCoord L)) by
    ext e
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp [edgeSupport, vRowSegment]
    aesop]
  exact Finset.card_image_of_injective _ fun a b hab => (EdgeIdx.v.inj hab).1

omit [Fact (0 < L)] in
/-- Columns `< k`: there are `k` of them. -/
lemma card_filter_val_lt {k : ℕ} (hk : k < L) :
    (Finset.univ.filter fun x : Fin L => decide (x.val < k) = true).card = k := by
  rw [show (Finset.univ.filter fun x : Fin L => decide (x.val < k) = true) =
      Finset.Iio ⟨k, hk⟩ by ext x; simp [Fin.lt_def]]
  simp

omit [Fact (0 < L)] in
/-- Columns `≥ k`: there are `L - k` of them. -/
lemma card_filter_not_val_lt {k : ℕ} (hk : k < L) :
    (Finset.univ.filter fun x : Fin L => (!decide (x.val < k)) = true).card = L - k := by
  rw [show (Finset.univ.filter fun x : Fin L => (!decide (x.val < k)) = true) =
      Finset.Ici ⟨k, hk⟩ by ext x; simp [Fin.le_def]]
  simp

end RowSegments

namespace ToricMWPMDecoder

variable {L d : ℕ} [Fact (2 ≤ L)] (D : ToricMWPMDecoder L)

/-- **Some X error of weight `⌊(d - 1) / 2⌋ + 1` is not corrected.** For every
minimum-weight decoder there is an X error `e` of that weight whose residual
`e + R` is a cycle but not a boundary: it wraps the torus. So error times
correction is a nontrivial logical operator. The witness is one of the two
halves of the horizontal loop. -/
theorem exists_uncorrectable_xError
    (hd : HasCodeDistance (toricStabilizerCode L) d) :
    ∃ e : C1 L, edgeWeight e = (d - 1) / 2 + 1 ∧
      D.xDecoder.residual e ∈ Z₁ L ∧ D.xDecoder.residual e ∉ B₁ L ∧
      IsNontrivialLogicalOperator
        (toricXOperatorOfChain L e * toricXOperatorOfChain L (D.xDecoder.correction e))
        (toricStabilizerCode L).toStabilizerGroup := by
  rw [hasCodeDistance_unique hd (toricCodeN_distance_eq_L L)]
  have hL : 2 ≤ L := Fact.out
  set k := (L - 1) / 2 + 1 with hk
  have hkL : k < L := by omega
  -- Split the horizontal loop into columns `< k` and columns `≥ k`.
  set e₁ := hRowSegment L fun x => decide (x.val < k)
  set e₂ := hRowSegment L fun x => !decide (x.val < k)
  have hw₁ : edgeWeight e₁ = k := by
    rw [edgeWeight_hRowSegment, card_filter_val_lt L hkL]
  have hw₂ : edgeWeight e₂ = L - k := by
    rw [edgeWeight_hRowSegment, card_filter_not_val_lt L hkL]
  -- Whichever residual is not a boundary gives the witness.
  have key : ∀ e, D.xDecoder.residual e ∉ B₁ L →
      D.xDecoder.residual e ∈ Z₁ L ∧ D.xDecoder.residual e ∉ B₁ L ∧
      IsNontrivialLogicalOperator
        (toricXOperatorOfChain L e * toricXOperatorOfChain L (D.xDecoder.correction e))
        (toricStabilizerCode L).toStabilizerGroup := fun e hnb => by
    refine ⟨D.xResidual_mem_toricCycles e, hnb, ?_⟩
    rw [← D.toricXOperatorOfChain_xResidual]
    exact (IsNontrivialLogicalOperator_of_toSubgroup_eq _
      (toricStabilizerCode_subgroup_eq L)).mpr
      ((xNontrivialLogical_iff_cycle_not_boundary L _).mpr
        ⟨D.xResidual_mem_toricCycles e, hnb⟩)
  rcases D.xDecoder.residual_not_mem_or (hRowSegment_add_not L _)
      (LinearMap.mem_ker.mp (horizontalLoopChain_mem_toricCycles L))
      (horizontalLoopChain_not_mem_toricBoundaries L) with h | h
  · exact ⟨e₁, hw₁, key e₁ h⟩
  · -- `e₂` failed, so it is above the correctable bound: it weighs `k` too.
    have hgt : (L - 1) / 2 < edgeWeight e₂ := by
      by_contra hle
      push Not at hle
      exact h (D.xResidual_mem_toricBoundaries (toricCodeN_distance_eq_L L) e₂ hle)
    exact ⟨e₂, by omega, key e₂ h⟩

/-- **Some Z error of weight `⌊(d - 1) / 2⌋ + 1` is not corrected.** The dual
of `exists_uncorrectable_xError`: the residual is a dual cycle but not a dual
boundary, so error times correction is a nontrivial logical operator. The
witness is one of the two halves of the dual loop `verticalVRowChain L`. -/
theorem exists_uncorrectable_zError
    (hd : HasCodeDistance (toricStabilizerCode L) d) :
    ∃ e : C1 L, edgeWeight e = (d - 1) / 2 + 1 ∧
      D.zDecoder.residual e ∈ Z¹ L ∧ D.zDecoder.residual e ∉ B¹ L ∧
      IsNontrivialLogicalOperator
        (toricZOperatorOfChain L e * toricZOperatorOfChain L (D.zDecoder.correction e))
        (toricStabilizerCode L).toStabilizerGroup := by
  rw [hasCodeDistance_unique hd (toricCodeN_distance_eq_L L)]
  have hL : 2 ≤ L := Fact.out
  set k := (L - 1) / 2 + 1 with hk
  have hkL : k < L := by omega
  -- Split the dual loop into columns `< k` and columns `≥ k`.
  set e₁ := vRowSegment L fun x => decide (x.val < k)
  set e₂ := vRowSegment L fun x => !decide (x.val < k)
  have hw₁ : edgeWeight e₁ = k := by
    rw [edgeWeight_vRowSegment, card_filter_val_lt L hkL]
  have hw₂ : edgeWeight e₂ = L - k := by
    rw [edgeWeight_vRowSegment, card_filter_not_val_lt L hkL]
  -- Whichever residual is not a dual boundary gives the witness.
  have key : ∀ e, D.zDecoder.residual e ∉ B¹ L →
      D.zDecoder.residual e ∈ Z¹ L ∧ D.zDecoder.residual e ∉ B¹ L ∧
      IsNontrivialLogicalOperator
        (toricZOperatorOfChain L e * toricZOperatorOfChain L (D.zDecoder.correction e))
        (toricStabilizerCode L).toStabilizerGroup := fun e hnb => by
    refine ⟨D.zResidual_mem_toricDualCycles e, hnb, ?_⟩
    rw [← D.toricZOperatorOfChain_zResidual]
    exact (IsNontrivialLogicalOperator_of_toSubgroup_eq _
      (toricStabilizerCode_subgroup_eq L)).mpr
      ((zNontrivialLogical_iff_dualCycle_not_dualBoundary L _).mpr
        ⟨D.zResidual_mem_toricDualCycles e, hnb⟩)
  rcases D.zDecoder.residual_not_mem_or (vRowSegment_add_not L _)
      (LinearMap.mem_ker.mp (verticalVRowChain_mem_toricDualCycles L))
      (verticalVRowChain_not_mem_toricDualBoundaries L) with h | h
  · exact ⟨e₁, hw₁, key e₁ h⟩
  · -- `e₂` failed, so it is above the correctable bound: it weighs `k` too.
    have hgt : (L - 1) / 2 < edgeWeight e₂ := by
      by_contra hle
      push Not at hle
      exact h (D.zResidual_mem_toricDualBoundaries (toricCodeN_distance_eq_L L) e₂ hle)
    exact ⟨e₂, by omega, key e₂ h⟩

end ToricMWPMDecoder

end Lattice
end Stabilizer
end Quantum
