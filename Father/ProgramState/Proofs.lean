import Father.ProgramState.Definitions

/-!
# Proofs about before_action declarations

`List.beforeMethodActions` computes, in order, the before_action names a code block declares for
a given method. Per-constructor helper lemmas for `Code.declaresBeforeMethodAction`, and the
correctness proof tying that computable function to the `List.declaresBeforeMethodActions`
relation: they agree on every code block, so any concrete instance of the relation follows from
computing the function once instead of re-deriving a block's structure.
-/

-- Computes, in order, the before_action names a code block declares for a given method.
def Code.beforeMethodAction? (code : Code) (method : String) : Option String :=
  match code with
  | .before_action_method name onlyOn => if method ∈ onlyOn then some name else none
  | _ => none

def List.beforeMethodActions (codeBlock : List Code) (method : String) : List String :=
  codeBlock.filterMap (·.beforeMethodAction? method)

theorem Code.before_action_method_declares (name : String) (onlyOn : List String) {method : String}
    (h : method ∈ onlyOn) :
    (Code.before_action_method name onlyOn).declaresBeforeMethodAction method name :=
  ⟨rfl, h⟩

theorem Code.before_action_method_skips (name : String) (onlyOn : List String) (method action : String)
    (h : method ∉ onlyOn) :
    ¬ (Code.before_action_method name onlyOn).declaresBeforeMethodAction method action :=
  fun ⟨_, hmem⟩ => h hmem

theorem Code.not_before_action_method_skips (code : Code) (method action : String)
    (h : ∀ name onlyOn, code ≠ .before_action_method name onlyOn) :
    ¬ code.declaresBeforeMethodAction method action := by
  cases code with
  | before_action_method name onlyOn => exact absurd rfl (h name onlyOn)
  | _ => simp [Code.declaresBeforeMethodAction]

theorem List.beforeMethodActions_correct (codeBlock : List Code) (method : String) :
    codeBlock.declaresBeforeMethodActions method (codeBlock.beforeMethodActions method) := by
  induction codeBlock with
  | nil => exact .nil method
  | cons headCode restCode ih =>
    unfold List.beforeMethodActions Code.beforeMethodAction? at *
    cases headCode with
    | before_action_method name onlyOn =>
      by_cases h : method ∈ onlyOn
      · simpa [h] using .head (.before_action_method name onlyOn) restCode method name _
          (Code.before_action_method_declares name onlyOn h) ih
      · simpa [h] using .tail (.before_action_method name onlyOn) restCode method name _
          (Code.before_action_method_skips name onlyOn method name h) ih
    | _ =>
      simpa using .tail _ restCode method "" _
        (Code.not_before_action_method_skips _ _ _ (fun n o h => by injection h)) ih
