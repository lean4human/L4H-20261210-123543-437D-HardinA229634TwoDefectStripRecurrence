-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.HardinA229634Strip

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide

private theorem horizontal_eq :
    hardin229634Horizontal = HardinA229531StripData.horizontal := by
  decide +kernel

private theorem between_eq :
    hardin229634Between = HardinA229531StripData.between := by
  decide +kernel

private theorem bond_defects_eq {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r s : Hardin229634Row q k) :
    hardin229634BondDefects E r s = DefectTransfer.bondDefects E r s := by
  unfold hardin229634BondDefects DefectTransfer.bondDefects
  apply congrArg Finset.card
  ext e
  simp [eq_comm]

private theorem defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rows : List (Hardin229634Row q k)) :
    hardin229634Defects H V rows = DefectTransfer.defects H V rows := by
  first
  | with_unfolding_all rfl
  | cases rows with
    | nil => simp [hardin229634Defects, DefectTransfer.defects]
    | cons r rs =>
      induction rs generalizing r with
      | nil =>
        simp +autoUnfold [hardin229634Defects, hardin229634TailDefects,
          DefectTransfer.defects, bond_defects_eq]
      | cons s rs ih =>
        have h := ih s
        simp +autoUnfold only [hardin229634Defects, hardin229634TailDefects,
          DefectTransfer.defects, bond_defects_eq] at h ⊢ <;> omega

private theorem canonical_iff {C : Type*} (order : LT C) {k : ℕ} (A : C → Fin k) :
    @Hardin229634Canonical C order k A ↔ @HardinA233177Canonical.Canonical C order k A := by
  simp [Hardin229634Canonical, HardinA233177Canonical.Canonical, eq_comm, and_comm] <;> aesop

private theorem count_eq (n : ℕ) : hardin229634Count n = HardinA229634Strip.a n := by
  -- Compare membership in the two filters using the same row-major order.
  unfold hardin229634Count HardinA229634Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    horizontal_eq, between_eq, defects_eq, canonical_iff]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simp only [count_eq]
  exact HardinA229634Strip.result t
