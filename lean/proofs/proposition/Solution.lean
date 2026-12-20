import Target

private def optToENat : Option ℕ → ℕ∞
  | none => ⊤
  | some d => (d : ℕ∞)

private def optLeAdd1 : Option ℕ → Option ℕ → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b + 1)

private def optLt : Option ℕ → Option ℕ → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, _ => false

private def hasPred {n : ℕ} (adj : Fin n → Fin n → Bool) (dist : Fin n → Fin n → Option ℕ)
    (u v : Fin n) : Bool :=
  match dist u v with
  | some (d + 1) => (List.finRange n).any (fun x => dist u x == some d && adj x v)
  | _ => true

private lemma optLeAdd1_sound {x y : Option ℕ} (h : optLeAdd1 x y = true) :
    optToENat x ≤ optToENat y + 1 := by
  cases x <;> cases y
  · simp [optToENat]
  · simp [optLeAdd1] at h
  · simp [optToENat]
  · simp only [optLeAdd1, decide_eq_true_eq] at h
    simp only [optToENat]
    exact_mod_cast h

private lemma optLt_iff {x y : Option ℕ} :
    optLt x y = true ↔ optToENat x < optToENat y := by
  cases x <;> cases y
  · simp [optLt, optToENat]
  · simp [optLt, optToENat]
  · simp [optLt, optToENat]
  · simp [optLt, optToENat]

private lemma path_lower {n : ℕ} (adj : Fin n → Fin n → Bool) (dist : Fin n → Fin n → Option ℕ)
    (hdiag : ∀ u : Fin n, dist u u = some 0)
    (hstep : ∀ u x y : Fin n, adj x y = true → optLeAdd1 (dist u y) (dist u x) = true) :
    letI : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
    ∀ (u v : Fin n) (p : Quiver.Path u v), optToENat (dist u v) ≤ (p.length : ℕ∞) := by
  letI : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
  intro u v p
  induction p with
  | nil =>
    rw [hdiag u]
    simp [optToENat]
  | @cons x y q e ih =>
    have h1 : optToENat (dist u y) ≤ optToENat (dist u x) + 1 :=
      optLeAdd1_sound (hstep u x y e.down)
    calc optToENat (dist u y)
        ≤ optToENat (dist u x) + 1 := h1
      _ ≤ (q.length : ℕ∞) + 1 := add_le_add ih le_rfl
      _ = ((Quiver.Path.cons q e).length : ℕ∞) := by
          simp [Quiver.Path.length]

private lemma path_upper {n : ℕ} (adj : Fin n → Fin n → Bool) (dist : Fin n → Fin n → Option ℕ)
    (hzero : ∀ u v : Fin n, dist u v = some 0 → u = v)
    (hpred : ∀ u v : Fin n, hasPred adj dist u v = true) :
    letI : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
    ∀ (d : ℕ) (u v : Fin n), dist u v = some d → ∃ p : Quiver.Path u v, p.length = d := by
  letI : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
  intro d
  induction d with
  | zero =>
    intro u v huv
    have heq := hzero u v huv
    subst heq
    exact ⟨Quiver.Path.nil, rfl⟩
  | succ d ih =>
    intro u v huv
    have hp := hpred u v
    unfold hasPred at hp
    rw [huv] at hp
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨x, _, hux, hxv⟩
    rcases ih u x hux with ⟨q, hq⟩
    exact ⟨Quiver.Path.cons q ⟨hxv⟩, by simp [Quiver.Path.length, hq]⟩

private lemma directedDistance_eq {n : ℕ} (adj : Fin n → Fin n → Bool)
    (dist : Fin n → Fin n → Option ℕ)
    (hdiag : ∀ u : Fin n, dist u u = some 0)
    (hzero : ∀ u v : Fin n, dist u v = some 0 → u = v)
    (hstep : ∀ u x y : Fin n, adj x y = true → optLeAdd1 (dist u y) (dist u x) = true)
    (hpred : ∀ u v : Fin n, hasPred adj dist u v = true) :
    letI : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
    ∀ u v : Fin n, (⨅ p : Quiver.Path u v, (p.length : ℕ∞)) = optToENat (dist u v) := by
  letI : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
  intro u v
  apply le_antisymm
  · cases hduv : dist u v with
    | none => simp [optToENat]
    | some d =>
      rcases path_upper adj dist hzero hpred d u v hduv with ⟨p, hp⟩
      calc (⨅ q : Quiver.Path u v, (q.length : ℕ∞))
          ≤ (p.length : ℕ∞) := iInf_le (fun q : Quiver.Path u v => (q.length : ℕ∞)) p
        _ = optToENat (some d) := by simp [optToENat, hp]
  · exact le_iInf (path_lower adj dist hdiag hstep u v)

private lemma iInf_pair_eq_left {α : Type*} (f : α → ℕ∞) {v u : α} (h : f v ≤ f u) :
    (⨅ x : ({v, u} : Set α), f x) = f v := by
  apply le_antisymm
  · exact iInf_le (fun x : ({v, u} : Set α) => f x) ⟨v, by simp⟩
  · refine le_iInf ?_
    rintro ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact h

private lemma attain_from_cert {n k : ℕ}
    (adj : Fin n → Fin n → Bool)
    (dist : Fin n → Fin n → Option ℕ)
    (wmask : ℕ)
    (cpairs : Fin k → Fin n × Fin n)
    (htourn_irrefl : ∀ v : Fin n, adj v v = false)
    (htourn_asym : ∀ u v : Fin n, u ≠ v → adj u v ≠ adj v u)
    (hdiag : ∀ u : Fin n, dist u u = some 0)
    (hzero : ∀ u v : Fin n, dist u v = some 0 → u = v)
    (hstep : ∀ u x y : Fin n, adj x y = true → optLeAdd1 (dist u y) (dist u x) = true)
    (hpred : ∀ u v : Fin n, hasPred adj dist u v = true)
    (hwcard : (Finset.univ.filter (fun w : Fin n => wmask.testBit w.val)).card = k)
    (hwres : ∀ v u : Fin n, u ≠ v →
      ∃ w : Fin n, wmask.testBit w.val = true ∧ optLt (dist w u) (dist w v) = true)
    (hcne : ∀ i : Fin k, (cpairs i).2 ≠ (cpairs i).1)
    (hcdisj : ∀ i j : Fin k, i ≠ j → ∀ w : Fin n,
      ¬ (optLt (dist w (cpairs i).2) (dist w (cpairs i).1) = true ∧
         optLt (dist w (cpairs j).2) (dist w (cpairs j).1) = true)) :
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
    ∃ R : Fin n → Fin n → Prop, isTournament R ∧ solidMetricDimension R = k := by
  refine ⟨fun u v => adj u v = true, ?_, ?_⟩
  · refine ⟨fun v => by simp [htourn_irrefl v], fun u v huv => ?_⟩
    have hne := htourn_asym u v huv
    cases h1 : adj u v <;> cases h2 : adj v u <;> simp_all [Xor]
  · have hdist : ∀ u v : Fin n,
        (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
         ⨅ p : Quiver.Path u v, (p.length : ℕ∞)) = optToENat (dist u v) :=
      directedDistance_eq adj dist hdiag hzero hstep hpred
    let Sw : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => wmask.testBit w.val)
    have hSw_res : ∀ (v : Fin n) (X : Set (Fin n)), X.Nonempty → X ≠ {v} →
        ∃ w : Fin n, w ∈ (Sw : Set (Fin n)) ∧
          (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
           ⨅ p : Quiver.Path w v, (p.length : ℕ∞)) ≠
          ⨅ x : X, (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
            ⨅ p : Quiver.Path w x, (p.length : ℕ∞)) := by
      intro v X hXne hXnv
      have hu : ∃ u ∈ X, u ≠ v := by
        by_contra h
        push Not at h
        apply hXnv
        ext x
        constructor
        · intro hx
          exact h x hx
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          rcases hXne with ⟨y, hy⟩
          rwa [h y hy] at hy
      rcases hu with ⟨u, huX, huv⟩
      rcases hwres v u huv with ⟨w, hwbit, hwlt⟩
      refine ⟨w, by simp [Sw, hwbit], ?_⟩
      rw [hdist w v]
      have hlt : optToENat (dist w u) < optToENat (dist w v) := optLt_iff.mp hwlt
      have hle : (⨅ x : X, (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
            ⨅ p : Quiver.Path w x, (p.length : ℕ∞))) ≤ optToENat (dist w u) := by
        calc _ ≤ (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
              ⨅ p : Quiver.Path w u, (p.length : ℕ∞)) :=
              iInf_le (fun x : X => (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
                ⨅ p : Quiver.Path w x, (p.length : ℕ∞))) ⟨u, huX⟩
          _ = optToENat (dist w u) := hdist w u
      exact ne_of_gt (lt_of_le_of_lt hle hlt)
    have hmem : k ∈ {m : ℕ | ∃ S : Finset (Fin n),
        (∀ (v : Fin n) (X : Set (Fin n)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin n, w ∈ (S : Set (Fin n)) ∧
            (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
             ⨅ p : Quiver.Path w v, (p.length : ℕ∞)) ≠
            ⨅ x : X, (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
              ⨅ p : Quiver.Path w x, (p.length : ℕ∞))) ∧ S.card = m} :=
      ⟨Sw, hSw_res, hwcard⟩
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · refine le_csInf ⟨k, hmem⟩ ?_
      rintro m ⟨S, hSres, rfl⟩
      have hex : ∀ i : Fin k, ∃ w : Fin n, w ∈ S ∧
          optLt (dist w (cpairs i).2) (dist w (cpairs i).1) = true := by
        intro i
        let v := (cpairs i).1
        let u := (cpairs i).2
        have huv : u ≠ v := hcne i
        have hXne : ({v, u} : Set (Fin n)).Nonempty := ⟨v, by simp⟩
        have hXnv : ({v, u} : Set (Fin n)) ≠ {v} := by
          intro heq
          have : u ∈ ({v} : Set (Fin n)) := heq ▸ (by simp)
          exact huv (Set.mem_singleton_iff.mp this)
        rcases hSres v {v, u} hXne hXnv with ⟨w, hwS, hwne⟩
        refine ⟨w, hwS, optLt_iff.mpr ?_⟩
        by_contra hnotlt
        have hle : optToENat (dist w v) ≤ optToENat (dist w u) := not_lt.mp hnotlt
        apply hwne
        dsimp only
        rw [hdist w v]
        have hfun : (fun x : ({v, u} : Set (Fin n)) =>
            (let _ : Quiver (Fin n) := ⟨fun a b => PLift (adj a b = true)⟩
             ⨅ p : Quiver.Path w x, (p.length : ℕ∞))) =
            (fun x : ({v, u} : Set (Fin n)) => optToENat (dist w x)) := by
          funext x
          exact hdist w x.1
        rw [hfun, iInf_pair_eq_left (fun x => optToENat (dist w x)) hle]
      choose f hfS hflt using hex
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        exact hcdisj i j hne (f i) ⟨hflt i, hij ▸ hflt j⟩
      have hsub : Finset.univ.image f ⊆ S := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
        exact hfS i
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ S.card := Finset.card_le_card hsub

private def adjOfList {n : ℕ} (rows : List ℕ) (u v : Fin n) : Bool :=
  (rows.getD u.val 0).testBit v.val

private def optOfNat (n : ℕ) (d : ℕ) : Option ℕ :=
  if d < n then some d else none

private def distOfLists {n : ℕ} (rows : List (List ℕ)) (u v : Fin n) : Option ℕ :=
  optOfNat n ((rows.getD u.val []).getD v.val n)

private def pairOfList {n k : ℕ} (ps : List (Fin n × Fin n)) (defaultPair : Fin n × Fin n)
    (i : Fin k) : Fin n × Fin n :=
  ps.getD i.val defaultPair


private lemma case_6_4 :
    let isTournament : (Fin 6 → Fin 6 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 6 → Fin 6 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 6 → Fin 6 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 6) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 6 → Set (Fin 6) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 6) → Prop := fun S =>
        ∀ (v : Fin 6) (X : Set (Fin 6)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 6, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 6),
        isSolidResolving (S : Set (Fin 6)) ∧ S.card = m}
    ∃ R : Fin 6 → Fin 6 → Prop, isTournament R ∧ solidMetricDimension R = 4 := by
  exact attain_from_cert
    (adjOfList (n := 6) [34, 4, 49, 23, 3, 26])
    (distOfLists (n := 6) [[0, 1, 2, 2, 2, 1], [2, 0, 1, 3, 2, 2], [1, 2, 0, 2, 1, 1], [1, 1, 1, 0, 1, 2], [1, 1, 2, 3, 0, 2], [2, 1, 2, 1, 1, 0]])
    45
    (pairOfList (n := 6) (k := 4) [(⟨0, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨4, by decide⟩, ⟨0, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_6_5 :
    let isTournament : (Fin 6 → Fin 6 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 6 → Fin 6 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 6 → Fin 6 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 6) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 6 → Set (Fin 6) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 6) → Prop := fun S =>
        ∀ (v : Fin 6) (X : Set (Fin 6)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 6, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 6),
        isSolidResolving (S : Set (Fin 6)) ∧ S.card = m}
    ∃ R : Fin 6 → Fin 6 → Prop, isTournament R ∧ solidMetricDimension R = 5 := by
  exact attain_from_cert
    (adjOfList (n := 6) [34, 40, 3, 37, 15, 20])
    (distOfLists (n := 6) [[0, 1, 2, 2, 2, 1], [2, 0, 2, 1, 2, 1], [1, 1, 0, 2, 3, 2], [1, 2, 1, 0, 2, 1], [1, 1, 1, 1, 0, 2], [2, 2, 1, 2, 1, 0]])
    31
    (pairOfList (n := 6) (k := 5) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_6_6 :
    let isTournament : (Fin 6 → Fin 6 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 6 → Fin 6 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 6 → Fin 6 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 6) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 6 → Set (Fin 6) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 6) → Prop := fun S =>
        ∀ (v : Fin 6) (X : Set (Fin 6)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 6, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 6),
        isSolidResolving (S : Set (Fin 6)) ∧ S.card = m}
    ∃ R : Fin 6 → Fin 6 → Prop, isTournament R ∧ solidMetricDimension R = 6 := by
  exact attain_from_cert
    (adjOfList (n := 6) [62, 60, 56, 48, 32, 0])
    (distOfLists (n := 6) [[0, 1, 1, 1, 1, 1], [6, 0, 1, 1, 1, 1], [6, 6, 0, 1, 1, 1], [6, 6, 6, 0, 1, 1], [6, 6, 6, 6, 0, 1], [6, 6, 6, 6, 6, 0]])
    63
    (pairOfList (n := 6) (k := 6) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma realizes_6 :
    let isTournament : (Fin 6 → Fin 6 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 6 → Fin 6 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 6 → Fin 6 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 6) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 6 → Set (Fin 6) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 6) → Prop := fun S =>
        ∀ (v : Fin 6) (X : Set (Fin 6)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 6, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 6),
        isSolidResolving (S : Set (Fin 6)) ∧ S.card = m}
    ∀ k : ℕ, 4 ≤ k → k ≤ 6 →
      ∃ R : Fin 6 → Fin 6 → Prop, isTournament R ∧ solidMetricDimension R = k := by
  dsimp only
  intro k hlo hhi
  if hk : k = 4 then
    subst hk
    exact case_6_4
  else
  if hk : k = 5 then
    subst hk
    exact case_6_5
  else
  if hk : k = 6 then
    subst hk
    exact case_6_6
  else
  omega


private lemma case_7_5 :
    let isTournament : (Fin 7 → Fin 7 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 7 → Fin 7 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 7 → Fin 7 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 7) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 7 → Set (Fin 7) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 7) → Prop := fun S =>
        ∀ (v : Fin 7) (X : Set (Fin 7)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 7, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 7),
        isSolidResolving (S : Set (Fin 7)) ∧ S.card = m}
    ∃ R : Fin 7 → Fin 7 → Prop, isTournament R ∧ solidMetricDimension R = 5 := by
  exact attain_from_cert
    (adjOfList (n := 7) [40, 105, 51, 68, 75, 24, 37])
    (distOfLists (n := 7) [[0, 3, 2, 1, 2, 1, 2], [1, 0, 2, 1, 2, 1, 1], [1, 1, 0, 2, 1, 1, 2], [2, 2, 1, 0, 2, 2, 1], [1, 1, 2, 1, 0, 2, 1], [2, 2, 2, 1, 1, 0, 2], [1, 2, 1, 2, 2, 1, 0]])
    118
    (pairOfList (n := 7) (k := 5) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨3, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨4, by decide⟩), (⟨6, by decide⟩, ⟨2, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_7_6 :
    let isTournament : (Fin 7 → Fin 7 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 7 → Fin 7 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 7 → Fin 7 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 7) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 7 → Set (Fin 7) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 7) → Prop := fun S =>
        ∀ (v : Fin 7) (X : Set (Fin 7)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 7, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 7),
        isSolidResolving (S : Set (Fin 7)) ∧ S.card = m}
    ∃ R : Fin 7 → Fin 7 → Prop, isTournament R ∧ solidMetricDimension R = 6 := by
  exact attain_from_cert
    (adjOfList (n := 7) [42, 0, 19, 54, 3, 86, 31])
    (distOfLists (n := 7) [[0, 1, 2, 1, 2, 1, 2], [7, 0, 7, 7, 7, 7, 7], [1, 1, 0, 2, 1, 2, 3], [2, 1, 1, 0, 1, 1, 2], [1, 1, 3, 2, 0, 2, 3], [2, 1, 1, 2, 1, 0, 1], [1, 1, 1, 1, 1, 2, 0]])
    125
    (pairOfList (n := 7) (k := 6) [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨6, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_7_7 :
    let isTournament : (Fin 7 → Fin 7 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 7 → Fin 7 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 7 → Fin 7 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 7) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 7 → Set (Fin 7) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 7) → Prop := fun S =>
        ∀ (v : Fin 7) (X : Set (Fin 7)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 7, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 7),
        isSolidResolving (S : Set (Fin 7)) ∧ S.card = m}
    ∃ R : Fin 7 → Fin 7 → Prop, isTournament R ∧ solidMetricDimension R = 7 := by
  exact attain_from_cert
    (adjOfList (n := 7) [126, 124, 120, 112, 96, 64, 0])
    (distOfLists (n := 7) [[0, 1, 1, 1, 1, 1, 1], [7, 0, 1, 1, 1, 1, 1], [7, 7, 0, 1, 1, 1, 1], [7, 7, 7, 0, 1, 1, 1], [7, 7, 7, 7, 0, 1, 1], [7, 7, 7, 7, 7, 0, 1], [7, 7, 7, 7, 7, 7, 0]])
    127
    (pairOfList (n := 7) (k := 7) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma realizes_7 :
    let isTournament : (Fin 7 → Fin 7 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 7 → Fin 7 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 7 → Fin 7 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 7) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 7 → Set (Fin 7) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 7) → Prop := fun S =>
        ∀ (v : Fin 7) (X : Set (Fin 7)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 7, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 7),
        isSolidResolving (S : Set (Fin 7)) ∧ S.card = m}
    ∀ k : ℕ, 5 ≤ k → k ≤ 7 →
      ∃ R : Fin 7 → Fin 7 → Prop, isTournament R ∧ solidMetricDimension R = k := by
  dsimp only
  intro k hlo hhi
  if hk : k = 5 then
    subst hk
    exact case_7_5
  else
  if hk : k = 6 then
    subst hk
    exact case_7_6
  else
  if hk : k = 7 then
    subst hk
    exact case_7_7
  else
  omega


private lemma case_8_5 :
    let isTournament : (Fin 8 → Fin 8 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 8 → Fin 8 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 8 → Fin 8 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 8) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 8 → Set (Fin 8) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 8) → Prop := fun S =>
        ∀ (v : Fin 8) (X : Set (Fin 8)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 8, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 8),
        isSolidResolving (S : Set (Fin 8)) ∧ S.card = m}
    ∃ R : Fin 8 → Fin 8 → Prop, isTournament R ∧ solidMetricDimension R = 5 := by
  exact attain_from_cert
    (adjOfList (n := 8) [226, 120, 171, 1, 205, 24, 172, 42])
    (distOfLists (n := 8) [[0, 1, 2, 2, 2, 1, 1, 1], [2, 0, 2, 1, 1, 1, 1, 2], [1, 1, 0, 1, 2, 1, 2, 1], [1, 2, 3, 0, 3, 2, 2, 2], [1, 2, 1, 1, 0, 2, 1, 1], [2, 3, 2, 1, 1, 0, 2, 2], [2, 2, 1, 1, 2, 1, 0, 1], [2, 1, 3, 1, 2, 1, 2, 0]])
    87
    (pairOfList (n := 8) (k := 5) [(⟨3, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨5, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_8_6 :
    let isTournament : (Fin 8 → Fin 8 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 8 → Fin 8 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 8 → Fin 8 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 8) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 8 → Set (Fin 8) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 8) → Prop := fun S =>
        ∀ (v : Fin 8) (X : Set (Fin 8)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 8, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 8),
        isSolidResolving (S : Set (Fin 8)) ∧ S.card = m}
    ∃ R : Fin 8 → Fin 8 → Prop, isTournament R ∧ solidMetricDimension R = 6 := by
  exact attain_from_cert
    (adjOfList (n := 8) [228, 177, 154, 179, 1, 148, 62, 80])
    (distOfLists (n := 8) [[0, 2, 1, 2, 2, 1, 1, 1], [1, 0, 2, 3, 1, 1, 2, 1], [2, 1, 0, 1, 1, 2, 2, 1], [1, 1, 2, 0, 1, 1, 2, 1], [1, 3, 2, 3, 0, 2, 2, 2], [2, 2, 1, 2, 1, 0, 2, 1], [2, 1, 1, 1, 1, 1, 0, 2], [2, 2, 2, 2, 1, 2, 1, 0]])
    95
    (pairOfList (n := 8) (k := 6) [(⟨1, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩), (⟨4, by decide⟩, ⟨0, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩), (⟨7, by decide⟩, ⟨6, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_8_7 :
    let isTournament : (Fin 8 → Fin 8 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 8 → Fin 8 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 8 → Fin 8 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 8) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 8 → Set (Fin 8) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 8) → Prop := fun S =>
        ∀ (v : Fin 8) (X : Set (Fin 8)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 8, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 8),
        isSolidResolving (S : Set (Fin 8)) ∧ S.card = m}
    ∃ R : Fin 8 → Fin 8 → Prop, isTournament R ∧ solidMetricDimension R = 7 := by
  exact attain_from_cert
    (adjOfList (n := 8) [0, 129, 3, 7, 15, 31, 63, 125])
    (distOfLists (n := 8) [[0, 8, 8, 8, 8, 8, 8, 8], [1, 0, 2, 2, 2, 2, 2, 1], [1, 1, 0, 3, 3, 3, 3, 2], [1, 1, 1, 0, 3, 3, 3, 2], [1, 1, 1, 1, 0, 3, 3, 2], [1, 1, 1, 1, 1, 0, 3, 2], [1, 1, 1, 1, 1, 1, 0, 2], [1, 2, 1, 1, 1, 1, 1, 0]])
    254
    (pairOfList (n := 8) (k := 7) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_8_8 :
    let isTournament : (Fin 8 → Fin 8 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 8 → Fin 8 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 8 → Fin 8 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 8) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 8 → Set (Fin 8) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 8) → Prop := fun S =>
        ∀ (v : Fin 8) (X : Set (Fin 8)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 8, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 8),
        isSolidResolving (S : Set (Fin 8)) ∧ S.card = m}
    ∃ R : Fin 8 → Fin 8 → Prop, isTournament R ∧ solidMetricDimension R = 8 := by
  exact attain_from_cert
    (adjOfList (n := 8) [254, 252, 248, 240, 224, 192, 128, 0])
    (distOfLists (n := 8) [[0, 1, 1, 1, 1, 1, 1, 1], [8, 0, 1, 1, 1, 1, 1, 1], [8, 8, 0, 1, 1, 1, 1, 1], [8, 8, 8, 0, 1, 1, 1, 1], [8, 8, 8, 8, 0, 1, 1, 1], [8, 8, 8, 8, 8, 0, 1, 1], [8, 8, 8, 8, 8, 8, 0, 1], [8, 8, 8, 8, 8, 8, 8, 0]])
    255
    (pairOfList (n := 8) (k := 8) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma realizes_8 :
    let isTournament : (Fin 8 → Fin 8 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 8 → Fin 8 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 8 → Fin 8 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 8) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 8 → Set (Fin 8) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 8) → Prop := fun S =>
        ∀ (v : Fin 8) (X : Set (Fin 8)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 8, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 8),
        isSolidResolving (S : Set (Fin 8)) ∧ S.card = m}
    ∀ k : ℕ, 5 ≤ k → k ≤ 8 →
      ∃ R : Fin 8 → Fin 8 → Prop, isTournament R ∧ solidMetricDimension R = k := by
  dsimp only
  intro k hlo hhi
  if hk : k = 5 then
    subst hk
    exact case_8_5
  else
  if hk : k = 6 then
    subst hk
    exact case_8_6
  else
  if hk : k = 7 then
    subst hk
    exact case_8_7
  else
  if hk : k = 8 then
    subst hk
    exact case_8_8
  else
  omega


private lemma case_9_5 :
    let isTournament : (Fin 9 → Fin 9 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 9 → Fin 9 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 9 → Fin 9 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 9) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 9 → Set (Fin 9) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 9) → Prop := fun S =>
        ∀ (v : Fin 9) (X : Set (Fin 9)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 9, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 9),
        isSolidResolving (S : Set (Fin 9)) ∧ S.card = m}
    ∃ R : Fin 9 → Fin 9 → Prop, isTournament R ∧ solidMetricDimension R = 5 := by
  exact attain_from_cert
    (adjOfList (n := 9) [380, 241, 434, 470, 224, 456, 388, 1, 146])
    (distOfLists (n := 9) [[0, 2, 1, 1, 1, 1, 1, 2, 1], [1, 0, 2, 2, 1, 1, 1, 1, 2], [2, 1, 0, 2, 1, 1, 2, 1, 1], [2, 1, 1, 0, 1, 2, 1, 1, 1], [2, 3, 2, 2, 0, 1, 1, 1, 2], [2, 2, 2, 1, 2, 0, 1, 1, 1], [2, 2, 1, 3, 2, 2, 0, 1, 1], [1, 3, 2, 2, 2, 2, 2, 0, 2], [2, 1, 3, 3, 1, 2, 2, 1, 0]])
    47
    (pairOfList (n := 9) (k := 5) [(⟨4, by decide⟩, ⟨1, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨3, by decide⟩), (⟨6, by decide⟩, ⟨2, by decide⟩), (⟨7, by decide⟩, ⟨0, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_9_6 :
    let isTournament : (Fin 9 → Fin 9 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 9 → Fin 9 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 9 → Fin 9 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 9) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 9 → Set (Fin 9) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 9) → Prop := fun S =>
        ∀ (v : Fin 9) (X : Set (Fin 9)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 9, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 9),
        isSolidResolving (S : Set (Fin 9)) ∧ S.card = m}
    ∃ R : Fin 9 → Fin 9 → Prop, isTournament R ∧ solidMetricDimension R = 6 := by
  exact attain_from_cert
    (adjOfList (n := 9) [410, 348, 497, 276, 224, 267, 169, 42, 208])
    (distOfLists (n := 9) [[0, 1, 2, 1, 1, 2, 2, 1, 1], [2, 0, 1, 1, 1, 2, 1, 2, 1], [1, 2, 0, 2, 1, 1, 1, 1, 1], [2, 3, 1, 0, 1, 2, 2, 2, 1], [2, 2, 3, 2, 0, 1, 1, 1, 2], [1, 1, 2, 1, 2, 0, 2, 2, 1], [1, 2, 2, 1, 2, 1, 0, 1, 2], [2, 1, 2, 1, 2, 1, 2, 0, 2], [2, 2, 3, 2, 1, 2, 1, 1, 0]])
    119
    (pairOfList (n := 9) (k := 6) [(⟨3, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩), (⟨5, by decide⟩, ⟨0, by decide⟩), (⟨7, by decide⟩, ⟨5, by decide⟩), (⟨8, by decide⟩, ⟨4, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_9_7 :
    let isTournament : (Fin 9 → Fin 9 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 9 → Fin 9 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 9 → Fin 9 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 9) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 9 → Set (Fin 9) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 9) → Prop := fun S =>
        ∀ (v : Fin 9) (X : Set (Fin 9)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 9, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 9),
        isSolidResolving (S : Set (Fin 9)) ∧ S.card = m}
    ∃ R : Fin 9 → Fin 9 → Prop, isTournament R ∧ solidMetricDimension R = 7 := by
  exact attain_from_cert
    (adjOfList (n := 9) [8, 65, 259, 6, 15, 95, 157, 63, 251])
    (distOfLists (n := 9) [[0, 2, 2, 1, 4, 4, 3, 4, 3], [1, 0, 2, 2, 2, 3, 1, 2, 3], [1, 1, 0, 2, 2, 2, 2, 2, 1], [2, 1, 1, 0, 3, 3, 2, 3, 2], [1, 1, 1, 1, 0, 3, 2, 3, 2], [1, 1, 1, 1, 1, 0, 1, 2, 2], [1, 2, 1, 1, 1, 2, 0, 1, 2], [1, 1, 1, 1, 1, 1, 2, 0, 2], [1, 1, 2, 1, 1, 1, 1, 1, 0]])
    508
    (pairOfList (n := 9) (k := 7) [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_9_8 :
    let isTournament : (Fin 9 → Fin 9 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 9 → Fin 9 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 9 → Fin 9 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 9) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 9 → Set (Fin 9) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 9) → Prop := fun S =>
        ∀ (v : Fin 9) (X : Set (Fin 9)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 9, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 9),
        isSolidResolving (S : Set (Fin 9)) ∧ S.card = m}
    ∃ R : Fin 9 → Fin 9 → Prop, isTournament R ∧ solidMetricDimension R = 8 := by
  exact attain_from_cert
    (adjOfList (n := 9) [420, 233, 250, 465, 131, 216, 401, 0, 182])
    (distOfLists (n := 9) [[0, 2, 1, 2, 2, 1, 2, 1, 1], [1, 0, 2, 1, 2, 1, 1, 1, 2], [2, 1, 0, 1, 1, 1, 1, 1, 2], [1, 2, 2, 0, 1, 2, 1, 1, 1], [1, 1, 2, 2, 0, 2, 2, 1, 2], [2, 2, 3, 1, 1, 0, 1, 1, 2], [1, 2, 2, 3, 1, 2, 0, 1, 1], [9, 9, 9, 9, 9, 9, 9, 0, 9], [2, 1, 1, 2, 1, 1, 2, 1, 0]])
    383
    (pairOfList (n := 9) (k := 8) [(⟨0, by decide⟩, ⟨8, by decide⟩), (⟨3, by decide⟩, ⟨6, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨3, by decide⟩), (⟨7, by decide⟩, ⟨0, by decide⟩), (⟨7, by decide⟩, ⟨4, by decide⟩), (⟨7, by decide⟩, ⟨5, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_9_9 :
    let isTournament : (Fin 9 → Fin 9 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 9 → Fin 9 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 9 → Fin 9 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 9) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 9 → Set (Fin 9) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 9) → Prop := fun S =>
        ∀ (v : Fin 9) (X : Set (Fin 9)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 9, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 9),
        isSolidResolving (S : Set (Fin 9)) ∧ S.card = m}
    ∃ R : Fin 9 → Fin 9 → Prop, isTournament R ∧ solidMetricDimension R = 9 := by
  exact attain_from_cert
    (adjOfList (n := 9) [510, 508, 504, 496, 480, 448, 384, 256, 0])
    (distOfLists (n := 9) [[0, 1, 1, 1, 1, 1, 1, 1, 1], [9, 0, 1, 1, 1, 1, 1, 1, 1], [9, 9, 0, 1, 1, 1, 1, 1, 1], [9, 9, 9, 0, 1, 1, 1, 1, 1], [9, 9, 9, 9, 0, 1, 1, 1, 1], [9, 9, 9, 9, 9, 0, 1, 1, 1], [9, 9, 9, 9, 9, 9, 0, 1, 1], [9, 9, 9, 9, 9, 9, 9, 0, 1], [9, 9, 9, 9, 9, 9, 9, 9, 0]])
    511
    (pairOfList (n := 9) (k := 9) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨7, by decide⟩, ⟨8, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma realizes_9 :
    let isTournament : (Fin 9 → Fin 9 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 9 → Fin 9 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 9 → Fin 9 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 9) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 9 → Set (Fin 9) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 9) → Prop := fun S =>
        ∀ (v : Fin 9) (X : Set (Fin 9)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 9, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 9),
        isSolidResolving (S : Set (Fin 9)) ∧ S.card = m}
    ∀ k : ℕ, 5 ≤ k → k ≤ 9 →
      ∃ R : Fin 9 → Fin 9 → Prop, isTournament R ∧ solidMetricDimension R = k := by
  dsimp only
  intro k hlo hhi
  if hk : k = 5 then
    subst hk
    exact case_9_5
  else
  if hk : k = 6 then
    subst hk
    exact case_9_6
  else
  if hk : k = 7 then
    subst hk
    exact case_9_7
  else
  if hk : k = 8 then
    subst hk
    exact case_9_8
  else
  if hk : k = 9 then
    subst hk
    exact case_9_9
  else
  omega


private lemma case_10_5 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = 5 := by
  exact attain_from_cert
    (adjOfList (n := 10) [64, 521, 795, 305, 131, 23, 318, 111, 691, 249])
    (distOfLists (n := 10) [[0, 2, 2, 2, 2, 2, 1, 3, 2, 3], [1, 0, 3, 1, 2, 2, 2, 2, 2, 1], [1, 1, 0, 1, 1, 2, 2, 2, 1, 1], [1, 2, 2, 0, 1, 1, 2, 2, 1, 2], [1, 1, 2, 2, 0, 2, 2, 1, 3, 2], [1, 1, 1, 2, 1, 0, 2, 2, 2, 2], [2, 1, 1, 1, 1, 1, 0, 2, 1, 2], [1, 1, 1, 1, 2, 1, 1, 0, 2, 2], [1, 1, 2, 2, 1, 1, 2, 1, 0, 1], [1, 2, 2, 1, 1, 1, 1, 1, 2, 0]])
    964
    (pairOfList (n := 10) (k := 5) [(⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨8, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_10_6 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = 6 := by
  exact attain_from_cert
    (adjOfList (n := 10) [72, 709, 897, 470, 135, 287, 308, 609, 659, 121])
    (distOfLists (n := 10) [[0, 2, 2, 1, 2, 2, 1, 2, 2, 3], [1, 0, 1, 2, 2, 2, 1, 1, 2, 1], [1, 2, 0, 2, 2, 2, 2, 1, 1, 1], [2, 1, 1, 0, 1, 2, 1, 1, 1, 2], [1, 1, 1, 2, 0, 2, 2, 1, 2, 2], [1, 1, 1, 1, 1, 0, 2, 2, 1, 2], [2, 2, 1, 2, 1, 1, 0, 2, 1, 2], [1, 2, 2, 2, 2, 1, 1, 0, 2, 1], [1, 1, 2, 2, 1, 2, 2, 1, 0, 1], [1, 2, 2, 1, 1, 1, 1, 2, 2, 0]])
    814
    (pairOfList (n := 10) (k := 6) [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨2, by decide⟩, ⟨8, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_10_7 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = 7 := by
  exact attain_from_cert
    (adjOfList (n := 10) [538, 256, 51, 6, 42, 331, 927, 63, 157, 446])
    (distOfLists (n := 10) [[0, 1, 2, 1, 1, 2, 3, 2, 2, 1], [2, 0, 2, 2, 2, 3, 4, 2, 1, 3], [1, 1, 0, 2, 1, 1, 2, 3, 2, 2], [2, 1, 1, 0, 2, 2, 3, 3, 2, 3], [2, 1, 2, 1, 0, 1, 2, 3, 2, 3], [1, 1, 2, 1, 2, 0, 1, 2, 1, 2], [1, 1, 1, 1, 1, 2, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1, 2, 0, 2, 2], [1, 2, 1, 1, 1, 2, 3, 1, 0, 2], [2, 1, 1, 1, 1, 1, 2, 1, 1, 0]])
    997
    (pairOfList (n := 10) (k := 7) [(⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩), (⟨1, by decide⟩, ⟨8, by decide⟩), (⟨2, by decide⟩, ⟨7, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_10_8 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = 8 := by
  exact attain_from_cert
    (adjOfList (n := 10) [10, 1016, 467, 100, 425, 69, 401, 553, 681, 125])
    (distOfLists (n := 10) [[0, 1, 2, 1, 2, 2, 2, 2, 2, 2], [2, 0, 2, 1, 1, 1, 1, 1, 1, 1], [1, 1, 0, 2, 1, 2, 1, 1, 1, 2], [2, 2, 1, 0, 2, 1, 1, 2, 2, 3], [1, 2, 2, 1, 0, 1, 2, 1, 1, 2], [1, 2, 1, 2, 2, 0, 1, 2, 2, 3], [1, 2, 3, 2, 1, 2, 0, 1, 1, 2], [1, 2, 2, 1, 2, 1, 2, 0, 3, 1], [1, 2, 2, 1, 2, 1, 2, 1, 0, 1], [1, 2, 1, 1, 1, 1, 1, 2, 2, 0]])
    951
    (pairOfList (n := 10) (k := 8) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨5, by decide⟩), (⟨3, by decide⟩, ⟨9, by decide⟩), (⟨4, by decide⟩, ⟨8, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩), (⟨6, by decide⟩, ⟨4, by decide⟩), (⟨8, by decide⟩, ⟨7, by decide⟩), (⟨5, by decide⟩, ⟨3, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_10_9 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = 9 := by
  exact attain_from_cert
    (adjOfList (n := 10) [16, 133, 1, 7, 14, 287, 63, 125, 735, 255])
    (distOfLists (n := 10) [[0, 2, 2, 2, 1, 4, 4, 3, 5, 6], [1, 0, 1, 2, 2, 2, 2, 1, 3, 4], [1, 3, 0, 3, 2, 5, 5, 4, 6, 7], [1, 1, 1, 0, 2, 3, 3, 2, 4, 5], [2, 1, 1, 1, 0, 3, 3, 2, 4, 5], [1, 1, 1, 1, 1, 0, 2, 2, 1, 2], [1, 1, 1, 1, 1, 1, 0, 2, 2, 3], [1, 2, 1, 1, 1, 1, 1, 0, 2, 3], [1, 1, 1, 1, 1, 2, 1, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 2, 0]])
    1019
    (pairOfList (n := 10) (k := 9) [(⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_10_10 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = 10 := by
  exact attain_from_cert
    (adjOfList (n := 10) [1022, 1020, 1016, 1008, 992, 960, 896, 768, 512, 0])
    (distOfLists (n := 10) [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [10, 0, 1, 1, 1, 1, 1, 1, 1, 1], [10, 10, 0, 1, 1, 1, 1, 1, 1, 1], [10, 10, 10, 0, 1, 1, 1, 1, 1, 1], [10, 10, 10, 10, 0, 1, 1, 1, 1, 1], [10, 10, 10, 10, 10, 0, 1, 1, 1, 1], [10, 10, 10, 10, 10, 10, 0, 1, 1, 1], [10, 10, 10, 10, 10, 10, 10, 0, 1, 1], [10, 10, 10, 10, 10, 10, 10, 10, 0, 1], [10, 10, 10, 10, 10, 10, 10, 10, 10, 0]])
    1023
    (pairOfList (n := 10) (k := 10) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨7, by decide⟩, ⟨8, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma realizes_10 :
    let isTournament : (Fin 10 → Fin 10 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 10 → Fin 10 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 10 → Fin 10 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 10) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 10 → Set (Fin 10) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 10) → Prop := fun S =>
        ∀ (v : Fin 10) (X : Set (Fin 10)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 10, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 10),
        isSolidResolving (S : Set (Fin 10)) ∧ S.card = m}
    ∀ k : ℕ, 5 ≤ k → k ≤ 10 →
      ∃ R : Fin 10 → Fin 10 → Prop, isTournament R ∧ solidMetricDimension R = k := by
  dsimp only
  intro k hlo hhi
  if hk : k = 5 then
    subst hk
    exact case_10_5
  else
  if hk : k = 6 then
    subst hk
    exact case_10_6
  else
  if hk : k = 7 then
    subst hk
    exact case_10_7
  else
  if hk : k = 8 then
    subst hk
    exact case_10_8
  else
  if hk : k = 9 then
    subst hk
    exact case_10_9
  else
  if hk : k = 10 then
    subst hk
    exact case_10_10
  else
  omega


private lemma case_11_6 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = 6 := by
  exact attain_from_cert
    (adjOfList (n := 11) [1778, 1100, 1849, 2001, 482, 1610, 1924, 806, 1571, 1042, 144])
    (distOfLists (n := 11) [[0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1], [2, 0, 1, 1, 2, 2, 1, 2, 2, 2, 1], [1, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1], [1, 2, 2, 0, 1, 2, 1, 1, 1, 1, 1], [2, 1, 2, 2, 0, 1, 1, 1, 1, 2, 2], [2, 1, 2, 1, 2, 0, 1, 2, 2, 1, 1], [2, 2, 1, 2, 2, 2, 0, 1, 1, 1, 1], [2, 1, 1, 2, 2, 1, 2, 0, 1, 1, 2], [1, 1, 2, 2, 2, 1, 2, 2, 0, 1, 1], [3, 1, 2, 2, 1, 2, 2, 2, 2, 0, 1], [3, 2, 2, 3, 1, 2, 2, 1, 2, 2, 0]])
    159
    (pairOfList (n := 11) (k := 6) [(⟨8, by decide⟩, ⟨0, by decide⟩), (⟨10, by decide⟩, ⟨3, by decide⟩), (⟨10, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_11_7 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = 7 := by
  exact attain_from_cert
    (adjOfList (n := 11) [1628, 1885, 800, 1556, 388, 1499, 796, 335, 1033, 432, 724])
    (distOfLists (n := 11) [[0, 3, 1, 1, 1, 2, 1, 2, 2, 1, 1], [1, 0, 1, 1, 1, 2, 1, 2, 1, 1, 1], [2, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2], [3, 3, 1, 0, 1, 2, 2, 2, 2, 1, 1], [2, 2, 1, 2, 0, 2, 2, 1, 1, 2, 2], [1, 1, 2, 1, 1, 0, 1, 1, 1, 2, 1], [2, 3, 1, 1, 1, 2, 0, 2, 1, 1, 2], [1, 1, 1, 1, 2, 2, 1, 0, 1, 2, 2], [1, 3, 2, 1, 2, 3, 2, 2, 0, 2, 1], [2, 2, 2, 2, 1, 1, 2, 1, 1, 0, 2], [2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 0]])
    1707
    (pairOfList (n := 11) (k := 7) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨9, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨10, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩), (⟨8, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_11_8 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = 8 := by
  exact attain_from_cert
    (adjOfList (n := 11) [16, 169, 3, 517, 590, 1693, 47, 93, 255, 455, 991])
    (distOfLists (n := 11) [[0, 2, 2, 2, 1, 3, 2, 3, 3, 2, 4], [1, 0, 2, 1, 2, 1, 2, 1, 3, 2, 2], [1, 1, 0, 2, 2, 2, 3, 2, 4, 3, 3], [1, 2, 1, 0, 2, 3, 2, 2, 2, 1, 4], [2, 1, 1, 1, 0, 2, 1, 2, 2, 1, 3], [1, 2, 1, 1, 1, 0, 2, 1, 2, 1, 1], [1, 1, 1, 1, 2, 1, 0, 2, 3, 2, 2], [1, 2, 1, 1, 1, 2, 1, 0, 3, 2, 3], [1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2], [1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 3], [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0]])
    2034
    (pairOfList (n := 11) (k := 8) [(⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨6, by decide⟩), (⟨2, by decide⟩, ⟨9, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_11_9 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = 9 := by
  exact attain_from_cert
    (adjOfList (n := 11) [16, 65, 3, 551, 558, 647, 829, 95, 191, 391, 1023])
    (distOfLists (n := 11) [[0, 2, 2, 2, 1, 2, 3, 3, 3, 2, 11], [1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 11], [1, 1, 0, 3, 2, 3, 2, 4, 3, 3, 11], [1, 1, 1, 0, 2, 1, 2, 2, 2, 1, 11], [2, 1, 1, 1, 0, 1, 2, 2, 2, 1, 11], [1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 11], [1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 11], [1, 1, 1, 1, 1, 2, 1, 0, 2, 2, 11], [1, 1, 1, 1, 1, 1, 2, 1, 0, 2, 11], [1, 1, 1, 2, 2, 2, 2, 1, 1, 0, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]])
    2042
    (pairOfList (n := 11) (k := 9) [(⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨10, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩), (⟨2, by decide⟩, ⟨9, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_11_10 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = 10 := by
  exact attain_from_cert
    (adjOfList (n := 11) [0, 545, 259, 23, 39, 77, 31, 127, 251, 509, 1023])
    (distOfLists (n := 11) [[0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [1, 0, 2, 2, 2, 1, 2, 2, 2, 1, 11], [1, 1, 0, 2, 2, 2, 2, 2, 1, 2, 11], [1, 1, 1, 0, 1, 2, 3, 3, 2, 2, 11], [1, 1, 1, 2, 0, 1, 2, 3, 2, 2, 11], [1, 2, 1, 1, 2, 0, 1, 3, 2, 3, 11], [1, 1, 1, 1, 1, 2, 0, 3, 2, 2, 11], [1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 11], [1, 1, 2, 1, 1, 1, 1, 1, 0, 2, 11], [1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]])
    2046
    (pairOfList (n := 11) (k := 10) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩), (⟨0, by decide⟩, ⟨6, by decide⟩), (⟨0, by decide⟩, ⟨7, by decide⟩), (⟨0, by decide⟩, ⟨8, by decide⟩), (⟨0, by decide⟩, ⟨9, by decide⟩), (⟨0, by decide⟩, ⟨10, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma case_11_11 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = 11 := by
  exact attain_from_cert
    (adjOfList (n := 11) [2046, 2044, 2040, 2032, 2016, 1984, 1920, 1792, 1536, 1024, 0])
    (distOfLists (n := 11) [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], [11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], [11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], [11, 11, 11, 11, 11, 0, 1, 1, 1, 1, 1], [11, 11, 11, 11, 11, 11, 0, 1, 1, 1, 1], [11, 11, 11, 11, 11, 11, 11, 0, 1, 1, 1], [11, 11, 11, 11, 11, 11, 11, 11, 0, 1, 1], [11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 1], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0]])
    2047
    (pairOfList (n := 11) (k := 11) [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩), (⟨7, by decide⟩, ⟨8, by decide⟩), (⟨8, by decide⟩, ⟨9, by decide⟩), (⟨9, by decide⟩, ⟨10, by decide⟩)] (⟨0, by decide⟩, ⟨0, by decide⟩))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private lemma realizes_11 :
    let isTournament : (Fin 11 → Fin 11 → Prop) → Prop := fun R =>
      (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)
    let solidMetricDimension : (Fin 11 → Fin 11 → Prop) → ℕ := fun R =>
      let directedDistance : Fin 11 → Fin 11 → ℕ∞ := fun u v =>
        letI : Quiver (Fin 11) := ⟨fun a b => PLift (R a b)⟩
        ⨅ p : Quiver.Path u v, (p.length : ℕ∞)
      let distanceToSet : Fin 11 → Set (Fin 11) → ℕ∞ := fun u X =>
        ⨅ v : X, directedDistance u v
      let isSolidResolving : Set (Fin 11) → Prop := fun S =>
        ∀ (v : Fin 11) (X : Set (Fin 11)), X.Nonempty → X ≠ {v} →
          ∃ w : Fin 11, w ∈ S ∧ directedDistance w v ≠ distanceToSet w X
      sInf {m : ℕ | ∃ S : Finset (Fin 11),
        isSolidResolving (S : Set (Fin 11)) ∧ S.card = m}
    ∀ k : ℕ, 6 ≤ k → k ≤ 11 →
      ∃ R : Fin 11 → Fin 11 → Prop, isTournament R ∧ solidMetricDimension R = k := by
  dsimp only
  intro k hlo hhi
  if hk : k = 6 then
    subst hk
    exact case_11_6
  else
  if hk : k = 7 then
    subst hk
    exact case_11_7
  else
  if hk : k = 8 then
    subst hk
    exact case_11_8
  else
  if hk : k = 9 then
    subst hk
    exact case_11_9
  else
  if hk : k = 10 then
    subst hk
    exact case_11_10
  else
  if hk : k = 11 then
    subst hk
    exact case_11_11
  else
  omega


theorem wishpool_solution : wishpool_target_prop :=
  ⟨realizes_6, realizes_7, realizes_8, realizes_9, realizes_10, realizes_11⟩
