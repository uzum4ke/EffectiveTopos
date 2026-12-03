module

public import EffectiveTopos.Computability.Kleene.Numbering
public import EffectiveTopos.Computability.Kleene.SpecializerCode

/-!
# Literal staged S programs

The final S body evaluates its two argument programs and applies their results.
The first two stages generate its specialized indices using the literal
specializer program. The generators take the evaluator syntax as a parameter,
so importing this module does not materialize enormous closed Gödel indices.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Kleene

open Nat.Partrec

/-- Evaluate `a c`, `b c`, then apply the first answer to the second. -/
def sBodyCode (application : Code) : Code :=
  .comp application (.pair
    (.comp application (.pair .left (.comp .right .right)))
    (.comp application (.pair (.comp .left .right) (.comp .right .right))))

theorem sBodyCode_eval (application : Code)
    (happ : ∀ e n, application.eval (Nat.pair e n) = app e n) (a b c : ℕ) :
    (sBodyCode application).eval (Nat.pair a (Nat.pair b c)) =
      (app a c).bind (fun ac => (app b c).bind fun bc => app ac bc) := by
  simp [sBodyCode, happ, Part.bind_assoc, Part.bind_map]

/-- Generate the index of the twice-specialized body. -/
def sPairCode (application : Code) : Code :=
  .comp specializerCode (.pair
    (.comp specializerCode (.pair (Code.const (index (sBodyCode application))) .left)) .right)

@[simp]
theorem sPairCode_eval (application : Code) (a b : ℕ) :
    (sPairCode application).eval (Nat.pair a b) =
      Part.some (specialize (specialize (index (sBodyCode application)) a) b) := by
  simp [sPairCode]

/-- The first-stage S program, generated from the evaluator syntax. -/
def sCode (application : Code) : Code :=
  .comp specializerCode (.pair (Code.const (index (sPairCode application))) Code.id)

@[simp]
theorem sCode_eval (application : Code) (a : ℕ) :
    (sCode application).eval a = Part.some (specialize (index (sPairCode application)) a) := by
  simp [sCode]

@[simp]
theorem s_first (application : Code) (a : ℕ) :
    app (index (sCode application)) a =
      Part.some (specialize (index (sPairCode application)) a) := by
  simp

@[simp]
theorem s_second (application : Code) (a b : ℕ) :
    app (specialize (index (sPairCode application)) a) b =
      Part.some (specialize (specialize (index (sBodyCode application)) a) b) := by simp

theorem s_third (application : Code)
    (happ : ∀ e n, application.eval (Nat.pair e n) = app e n) (a b c : ℕ) :
    app (specialize (specialize (index (sBodyCode application)) a) b) c =
      (app a c).bind (fun ac => (app b c).bind fun bc => app ac bc) := by
  simpa only [smn, app_index] using sBodyCode_eval application happ a b c

/-- Totality of both generation stages and the complete partial S equation. -/
theorem sCode_spec (application : Code)
    (happ : ∀ e n, application.eval (Nat.pair e n) = app e n) :
    (∀ a, (app (index (sCode application)) a).Dom) ∧
    (∀ a b, ((app (index (sCode application)) a).bind fun sa => app sa b).Dom) ∧
    ∀ a b c, ((app (index (sCode application)) a).bind fun sa => app sa b).bind
        (fun sab => app sab c) =
      (app a c).bind (fun ac => (app b c).bind fun bc => app ac bc) := by
  refine ⟨fun a => by simp, fun a b => by simp, fun a b c => ?_⟩
  rw [s_first, Part.bind_some, s_second, Part.bind_some]
  exact s_third application happ a b c

end EffectiveTopos.Computability.Kleene
