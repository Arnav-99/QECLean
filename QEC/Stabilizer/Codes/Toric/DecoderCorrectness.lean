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

end Lattice
end Stabilizer
end Quantum
