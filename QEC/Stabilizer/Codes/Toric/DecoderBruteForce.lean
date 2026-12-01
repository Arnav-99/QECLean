import Mathlib.Tactic
import QEC.Stabilizer.Codes.Toric.Decoder

/-!
# Computable brute-force minimum-weight decoder

A computable implementation of the decoder interface in
`Toric/Decoder.lean`. Given a syndrome `s`, it enumerates every 1-chain on
the `L × L` torus, keeps those with syndrome `s`, and returns one of least
weight (`List.argmin`, so the first lightest one in enumeration order). It
returns `0` if no chain has syndrome `s`.

This is exponential: there are `2 ^ (2 L²)` chains. It is a correctness
reference that can actually be run on small lattices, not a practical
decoder.

## Enumeration

`Finset.univ.toList` is noncomputable, so the chains are enumerated
explicitly. `allEdges L` lists every edge. `chainsOn es` lists every chain
supported on the edges `es`, by recursion on `es`: each chain on the tail is
extended by both values `0` and `1` at the head edge. `mem_chainsOn` proves
that every chain vanishing off `es` is in the list, so `allChains L`
contains every chain (`mem_allChains`).

## Main declarations

* `allChains L`: an explicit list of all 1-chains.
* `MinWeightDecoder.bruteForce σ`: the single-sector decoder, for any
  syndrome map `σ` into a type with decidable equality.
* `ToricMWPMDecoder.bruteForce L`: both toric sectors.
-/

namespace Quantum
namespace Stabilizer
namespace Lattice

/-! ## Enumerating chains -/

section Enumeration

variable {L : ℕ}

/-- Every edge of the `L × L` torus, as an explicit list. -/
def allEdges (L : ℕ) : List (EdgeIdx L) :=
  (List.finRange L).flatMap fun x =>
    (List.finRange L).flatMap fun y => [EdgeIdx.h x y, EdgeIdx.v x y]

lemma mem_allEdges (e : EdgeIdx L) : e ∈ allEdges L := by
  cases e <;> simp [allEdges]

/-- Every chain supported on the edges `es`: extend each chain on the tail
by both values at the head edge. -/
def chainsOn : List (EdgeIdx L) → List (C1 L)
  | [] => [0]
  | e :: es => (chainsOn es).flatMap fun c => [Function.update c e 0, Function.update c e 1]

/-- A value in `ZMod 2` is `0` or `1`. -/
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Completeness of `chainsOn`: every chain vanishing off `es` is listed. -/
lemma mem_chainsOn (es : List (EdgeIdx L)) (c : C1 L)
    (hc : ∀ e, e ∉ es → c e = 0) : c ∈ chainsOn es := by
  induction es generalizing c with
  | nil =>
    have : c = 0 := funext fun e => hc e List.not_mem_nil
    simp [chainsOn, this]
  | cons e es ih =>
    -- Clear the head edge: what is left is supported on the tail.
    have htail : Function.update c e 0 ∈ chainsOn es := by
      apply ih
      intro e' he'
      by_cases h : e' = e
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact hc e' (by simp [h, he'])
    -- Putting back the original value (`0` or `1`) at the head edge
    -- recovers `c`.
    simp only [chainsOn, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Function.update c e 0, htail, ?_⟩
    rcases zmod2_cases (c e) with h | h
    · left; funext x; rcases eq_or_ne x e with rfl | hx <;> simp [*]
    · right; funext x; rcases eq_or_ne x e with rfl | hx <;> simp [*]

/-- Every 1-chain on the torus, as an explicit list. -/
def allChains (L : ℕ) : List (C1 L) := chainsOn (allEdges L)

/-- `allChains L` contains every chain. -/
lemma mem_allChains (c : C1 L) : c ∈ allChains L :=
  mem_chainsOn _ c fun e he => absurd (mem_allEdges e) he

end Enumeration

/-! ## The single-sector decoder -/

namespace MinWeightDecoder

variable {L : ℕ} {S : Type*} [AddCommGroup S] [Module (ZMod 2) S] [DecidableEq S]

/-- The chains with syndrome `s`, in enumeration order. -/
def candidates (σ : C1 L →ₗ[ZMod 2] S) (s : S) : List (C1 L) :=
  (allChains L).filter fun c => σ c = s

/-- Brute-force decoding: the first lightest chain with syndrome `s`, or `0`
if there is none. -/
def bruteForceDecode (σ : C1 L →ₗ[ZMod 2] S) (s : S) : C1 L :=
  ((candidates σ s).argmin edgeWeight).getD 0

lemma mem_candidates_iff (σ : C1 L →ₗ[ZMod 2] S) (s : S) (c : C1 L) :
    c ∈ candidates σ s ↔ σ c = s := by
  simp [candidates, mem_allChains]

/-- On a syndrome that some error `e` produces, brute-force decoding returns
the `argmin` of the (nonempty) candidate list. -/
lemma bruteForceDecode_mem_argmin (σ : C1 L →ₗ[ZMod 2] S) (e : C1 L) :
    bruteForceDecode σ (σ e) ∈ (candidates σ (σ e)).argmin edgeWeight := by
  have hne : (candidates σ (σ e)).argmin edgeWeight ≠ none := by
    rw [Ne, List.argmin_eq_none]
    exact List.ne_nil_of_mem ((mem_candidates_iff σ _ e).mpr rfl)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
  simp [bruteForceDecode, hm]

/-- The brute-force decoder satisfies the minimum-weight decoder interface:
its correction is a candidate (so it has the right syndrome), and it is no
heavier than any candidate (in particular, than the error). -/
def bruteForce (σ : C1 L →ₗ[ZMod 2] S) : MinWeightDecoder σ where
  decode := bruteForceDecode σ
  syndrome_decode e :=
    (mem_candidates_iff σ _ _).mp
      (List.argmin_mem (bruteForceDecode_mem_argmin σ e))
  weight_le e :=
    List.le_of_mem_argmin ((mem_candidates_iff σ _ e).mpr rfl)
      (bruteForceDecode_mem_argmin σ e)

@[simp] lemma bruteForce_decode (σ : C1 L →ₗ[ZMod 2] S) :
    (bruteForce σ).decode = bruteForceDecode σ := rfl

end MinWeightDecoder

/-! ## The toric decoder -/

namespace ToricMWPMDecoder

/-- Brute-force toric decoder: `MinWeightDecoder.bruteForce` in both
sectors. Computable. -/
def bruteForce (L : ℕ) [Fact (0 < L)] : ToricMWPMDecoder L :=
  ⟨.bruteForce _, .bruteForce _⟩

end ToricMWPMDecoder

end Lattice
end Stabilizer
end Quantum
