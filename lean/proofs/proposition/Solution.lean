-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S1.Recurrence.KimberlingMosesConjectureTwenty

private theorem uniqueSolutions_congr {α : Type} {P Q : α → Prop} (h : ∀ p, P p ↔ Q p) :
    (∃ p, P p ∧ ∀ q, P q → q = p) ↔ (∃ p, Q p ∧ ∀ q, Q q → q = p) := by
  constructor
  · rintro ⟨p, hp, unique⟩
    exact ⟨p, (h p).mp hp, fun q hq => unique q ((h q).mpr hq)⟩
  · rintro ⟨p, hp, unique⟩
    exact ⟨p, (h p).mpr hp, fun q hq => unique q ((h q).mp hq)⟩

private theorem conjectureTwenty_equiv :
    wishpool_target_prop ↔ KimberlingMosesConjectureTwenty.claim := by
  unfold wishpool_target_prop KimberlingMosesConjectureTwenty.claim
  refine forall_congr' fun u => forall_congr' fun v =>
    forall_congr' fun c => forall_congr' fun k => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  refine iff_congr ?_ Iff.rfl
  unfold kimberlingMosesUniqueSolution
  apply uniqueSolutions_congr
  intro p
  constructor
  · intro h
    cases h
    constructor <;> assumption
  · rintro ⟨aPositive, bPositive, aIncreasing, bIncreasing, disjoint, covers, firstB, equation⟩
    exact ⟨aPositive, bPositive, aIncreasing, bIncreasing, disjoint, covers, firstB, equation⟩

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => KimberlingMosesConjectureTwenty.result (conjectureTwenty_equiv.mp h)
