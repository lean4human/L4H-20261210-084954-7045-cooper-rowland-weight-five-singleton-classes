import Mathlib

abbrev CooperRowlandGroup := FreeGroup (Fin 2)
abbrev CooperRowlandLetter := Fin 2 × Bool
abbrev CooperRowlandWord := List CooperRowlandLetter

-- The two generators are 0 and 1. The sign true denotes a positive letter.
def cooperRowlandEval (w : CooperRowlandWord) : CooperRowlandGroup :=
  (w.map fun l => if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹).prod

def cooperRowlandOrbit (x : CooperRowlandGroup) : Set CooperRowlandGroup :=
  {y | ∃ φ : CooperRowlandGroup ≃* CooperRowlandGroup, φ x = y}

-- A word list realizes the orbit minimum if no representative is shorter.
def cooperRowlandMinimal (w : CooperRowlandWord) : Prop :=
  ∀ v : CooperRowlandWord,
    cooperRowlandEval v ∈ cooperRowlandOrbit (cooperRowlandEval w) →
      w.length ≤ v.length

def cooperRowlandWeight (w : CooperRowlandWord) : ℕ :=
  min (w.filter (fun l => l.1 == 0)).length (w.filter (fun l => l.1 == 1)).length

def cooperRowlandInverseLetter (l : CooperRowlandLetter) : CooperRowlandLetter :=
  (l.1, Bool.not l.2)

def cooperRowlandCyclicPairs (w : CooperRowlandWord) :
    List (CooperRowlandLetter × CooperRowlandLetter) :=
  w.zip (w.drop 1 ++ w.take 1)

def cooperRowlandCyclicallyReduced (w : CooperRowlandWord) : Prop :=
  ∀ p ∈ cooperRowlandCyclicPairs w, p.2 ≠ cooperRowlandInverseLetter p.1

-- Count an ordered pair together with its inverse pair.
def cooperRowlandPairCount (w : CooperRowlandWord) (x y : CooperRowlandLetter) : ℕ :=
  if w.length < 2 then 0
  else ((cooperRowlandCyclicPairs w).filter fun p =>
    p == (x, y) || p == (cooperRowlandInverseLetter y, cooperRowlandInverseLetter x)).length

def cooperRowlandRootWord (w : CooperRowlandWord) : Prop :=
  let mixed : ℤ :=
    (cooperRowlandPairCount w (0, true) (1, true) : ℤ) -
      (cooperRowlandPairCount w (0, true) (1, false) : ℤ)
  cooperRowlandCyclicallyReduced w ∧
    mixed.natAbs = cooperRowlandPairCount w (0, true) (0, true) ∧
    mixed.natAbs = cooperRowlandPairCount w (1, true) (1, true)

-- On minima, a vertex identifies signed basis permutations followed by conjugation.
def cooperRowlandHasOneVertex (w : CooperRowlandWord) : Prop :=
  ∀ v : CooperRowlandWord,
    v.length = w.length →
    cooperRowlandEval v ∈ cooperRowlandOrbit (cooperRowlandEval w) →
    ∃ (perm : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (g : CooperRowlandGroup),
      cooperRowlandEval v =
        g * cooperRowlandEval (w.map fun l =>
          (perm l.1, if flip l.1 then Bool.not l.2 else l.2)) * g⁻¹

def cooperRowlandWeightFiveClasses (n : ℕ) : Set (Set CooperRowlandGroup) :=
  {W | ∃ w : CooperRowlandWord,
    W = cooperRowlandOrbit (cooperRowlandEval w) ∧
    w.length = n ∧ cooperRowlandMinimal w ∧ cooperRowlandWeight w = 5 ∧
    (∀ v : CooperRowlandWord, cooperRowlandEval v ∈ W → ¬ cooperRowlandRootWord v) ∧
    cooperRowlandHasOneVertex w}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 11 ≤ n →
    6 * (Nat.card (↥(cooperRowlandWeightFiveClasses n)) : ℤ) =
      35 * (n : ℤ)^3 - 645 * (n : ℤ)^2 + 3988 * (n : ℤ) - 8262
