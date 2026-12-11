import Mathlib

def wishpool_target_prop : Prop :=
  let realizes : ℕ → ℕ → Prop := fun n lower =>
    let isTournament : (Fin n → Fin n → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin n → Fin n → Prop) → ℕ := fun R =>
      let directedDistance : Fin n → Fin n → ℕ∞ := fun u v =>
        letI : Quiver (Fin n) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin n → Set (Fin n) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin n) → Prop := fun S =>
        ∀ (v : Fin n) (X : Set (Fin n)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin n, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin n),
        isSolidResolving (S : Set (Fin n)) ∧ S.card = m}
    ∀ k : ℕ, lower ≤ k → k ≤ n →
      ∃ R : Fin n → Fin n → Prop, isTournament R ∧ solidMetricDimension R = k
  realizes 6 4 ∧ realizes 7 5 ∧ realizes 8 5 ∧
    realizes 9 5 ∧ realizes 10 5 ∧ realizes 11 6
