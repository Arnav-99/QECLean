
/-
  Minimum-weight decoder (exhaustive search) + Property 1.

  If E is the actual error and we decode its syndrome,
  the correction C returned by the decoder satisfies
  wt C ≤ wt E.

  Standalone implementation for now. We will integrate
  QECLean's existing Pauli and stabilizer definitions later.
-/

import Lean

namespace DecoderPrototype

inductive Pauli where
  | I | X | Y | Z
  deriving DecidableEq, Repr

abbrev PauliString := List Pauli

-- Number of qubits where the operator is not identity.
def wt : PauliString → Nat
  | [] => 0
  | p :: ps => (if p = .I then 0 else 1) + wt ps

-- Two single-qubit Paulis anticommute iff both are
-- non-identity and different.
def Pauli.anticomm : Pauli → Pauli → Bool
  | .I, _ => false
  | _, .I => false
  | p, q => decide (p ≠ q)

-- Pauli strings anticommute iff an odd number of
-- corresponding positions anticommute.
def anticommutes : PauliString → PauliString → Bool
  | p :: ps, q :: qs =>
    (p.anticomm q) != (anticommutes ps qs)
  | _, _ => false

-- One syndrome bit per stabilizer generator.
def syndrome (stabs : List PauliString)
    (e : PauliString) : List Bool :=
  stabs.map (fun g => anticommutes g e)

-- Enumerate every Pauli string on n qubits (4^n strings).
def allPaulis : Nat → List PauliString
  | 0 => [[]]
  | n + 1 =>
    (allPaulis n).map (Pauli.I :: ·) ++
    (allPaulis n).map (Pauli.X :: ·) ++
    (allPaulis n).map (Pauli.Y :: ·) ++
    (allPaulis n).map (Pauli.Z :: ·)

-- Traverse the list and keep the lowest-weight
-- candidate seen so far.
def pickMin : PauliString → List PauliString → PauliString
  | best, [] => best
  | best, c :: cs =>
    pickMin (if wt c < wt best then c else best) cs

def minOf : List PauliString → Option PauliString
  | [] => none
  | c :: cs => some (pickMin c cs)

-- All n-qubit Pauli strings that produce syndrome s.
def candidates (stabs : List PauliString)
    (n : Nat) (s : List Bool) : List PauliString :=
  (allPaulis n).filter (fun c => syndrome stabs c == s)

-- Return a minimum-weight syndrome-consistent correction.
def decode (stabs : List PauliString)
    (n : Nat) (s : List Bool) : Option PauliString :=
  minOf (candidates stabs n s)


/- Supporting lemmas -/

-- Every Pauli string appears in the enumeration
-- for its corresponding length.
theorem mem_allPaulis :
    ∀ e : PauliString, e ∈ allPaulis e.length
  | [] => by simp [allPaulis]
  | p :: ps => by
    have ih := mem_allPaulis ps
    show p :: ps ∈ allPaulis (ps.length + 1)
    simp only [allPaulis, List.mem_append, List.mem_map]
    cases p
    · exact Or.inl (Or.inl (Or.inl ⟨ps, ih, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨ps, ih, rfl⟩))
    · exact Or.inl (Or.inr ⟨ps, ih, rfl⟩)
    · exact Or.inr ⟨ps, ih, rfl⟩


-- pickMin never returns a string heavier than
-- its initial candidate.
theorem pickMin_le_start (b : PauliString)
    (cs : List PauliString) :
    wt (pickMin b cs) ≤ wt b := by
  induction cs generalizing b with
  | nil =>
    simp [pickMin]
  | cons c cs ih =>
    simp only [pickMin]
    by_cases hc : wt c < wt b
    · rw [if_pos hc]
      exact Nat.le_trans (ih c) (Nat.le_of_lt hc)
    · rw [if_neg hc]
      exact ih b


-- The result of pickMin has weight no greater
-- than any candidate in the list.
theorem pickMin_le_mem (c : PauliString) :
    ∀ (cs : List PauliString) (b : PauliString),
      c ∈ cs → wt (pickMin b cs) ≤ wt c := by
  intro cs
  induction cs with
  | nil =>
    intro b h
    simp at h
  | cons d ds ih =>
    intro b h
    simp only [pickMin]
    rcases List.mem_cons.mp h with hcd | h'
    · rw [hcd]
      by_cases hd : wt d < wt b
      · rw [if_pos hd]
        exact pickMin_le_start d ds
      · rw [if_neg hd]
        have hb := pickMin_le_start b ds
        exact Nat.le_trans hb (Nat.le_of_not_gt hd)
    · exact ih (if wt d < wt b then d else b) h'


-- If E belongs to a candidate list, minOf returns
-- a correction whose weight is no greater than E.
theorem minOf_le (l : List PauliString)
    (E : PauliString) (hE : E ∈ l) :
    ∃ C, minOf l = some C ∧ wt C ≤ wt E := by
  cases l with
  | nil =>
    simp at hE
  | cons c cs =>
    refine ⟨pickMin c cs, rfl, ?_⟩
    rcases List.mem_cons.mp hE with hEc | hE'
    · rw [hEc]
      exact pickMin_le_start c cs
    · exact pickMin_le_mem E cs c hE'


-- The actual error is always a valid candidate
-- for its own syndrome.
theorem error_mem_candidates
    (stabs : List PauliString) (E : PauliString) :
    E ∈ candidates stabs E.length (syndrome stabs E) := by
  unfold candidates
  rw [List.mem_filter]
  exact ⟨mem_allPaulis E, by simp⟩


/- Property 1: Minimum-weight guarantee -/

-- Given the syndrome of an actual error E, the decoder
-- returns a correction C satisfying wt C ≤ wt E.
theorem decode_min_weight
    (stabs : List PauliString)
    (n : Nat) (E : PauliString)
    (hn : E.length = n) :
    ∃ C, decode stabs n (syndrome stabs E) = some C
      ∧ wt C ≤ wt E := by
  subst n
  exact minOf_le _ E (error_mem_candidates stabs E)


/- Tests: Three-qubit bit-flip code -/

def bitFlip : List PauliString :=
  [[.Z, .Z, .I], [.I, .Z, .Z]]

-- Single-qubit error on the middle qubit.
-- Expected syndrome: [true, true]
#eval syndrome bitFlip [.I, .X, .I]

-- Expected correction: [I, X, I]
#eval decode bitFlip 3 [true, true]

-- Expected correction: [X, I, I]
#eval decode bitFlip 3 [true, false]

-- Two-qubit error with the same syndrome as
-- a single-qubit error.
-- Expected correction: [I, I, X]
#eval decode bitFlip 3
  (syndrome bitFlip [.X, .X, .I])

-- Check the axioms used by the minimum-weight theorem.
#print axioms decode_min_weight

end DecoderPrototype
