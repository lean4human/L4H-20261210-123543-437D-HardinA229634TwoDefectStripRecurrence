import Mathlib

-- Horizontal bonds within a row and both slants between consecutive rows.
def hardin229634Horizontal : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun j : Fin 4 => (j.castSucc, j.succ)

def hardin229634Antidiagonal : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun j : Fin 4 => (j.succ, j.castSucc)

def hardin229634Between : Finset (Fin 5 × Fin 5) :=
  hardin229634Antidiagonal ∪ hardin229634Antidiagonal.image Prod.swap

abbrev Hardin229634Row (q k : ℕ) := Fin k → Fin q

def hardin229634BondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : Hardin229634Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def hardin229634TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229634Row q k → List (Hardin229634Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    hardin229634BondDefects V r t + hardin229634BondDefects H t t +
      hardin229634TailDefects H V t ts

def hardin229634Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229634Row q k) → ℕ
  | [] => 0
  | r :: rs => hardin229634BondDefects H r r + hardin229634TailDefects H V r rs

-- A smaller colour must have appeared at an earlier site.
def Hardin229634Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

-- The lifted order on cells has row-major rank 5 * i + j.
def hardin229634Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 5 → Fin 3 =>
    @Hardin229634Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold Hardin229634Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 5 → Fin 3 =>
    hardin229634Defects hardin229634Horizontal hardin229634Between
      (List.ofFn fun i j => A (i, j)) = 2 ∧
    (@Hardin229634Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (hardin229634Count (t + 21) : ℤ) =
      42 * hardin229634Count (t + 20) - 723 * hardin229634Count (t + 19) + 6569 * hardin229634Count (t + 18)
      - 33687 * hardin229634Count (t + 17) + 94839 * hardin229634Count (t + 16) - 116010 * hardin229634Count (t + 15)
      - 55215 * hardin229634Count (t + 14) + 305043 * hardin229634Count (t + 13) - 230994 * hardin229634Count (t + 12)
      - 118011 * hardin229634Count (t + 11) + 243513 * hardin229634Count (t + 10) - 84933 * hardin229634Count (t + 9)
      - 40719 * hardin229634Count (t + 8) + 42804 * hardin229634Count (t + 7) - 14887 * hardin229634Count (t + 6)
      + 2598 * hardin229634Count (t + 5) - 228 * hardin229634Count (t + 4) + 8 * hardin229634Count (t + 3)
