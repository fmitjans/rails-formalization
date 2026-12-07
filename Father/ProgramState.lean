import Father.Basic

def List.returns (codeBlock : List Code) (result : Expression) : Prop :=
  match codeBlock with
  | [] => result = Expression.nil
  | head :: rest => match head with
    | .returnStatement returned => returned = result
    | _ =>  rest.returns result

example : ¬ List.returns [Code.returnStatement (.unspecified "42")] (.unspecified "7") := by
  intro h
  injection h with h
  exact absurd h (by decide)

example : List.returns
    [Code.privateKeyword, Code.returnStatement (.unspecified "42")]
    (.unspecified "42") := rfl

def Code.declaresBeforeMethodAction (declaration : Code) (method action : String) : Prop :=
  match declaration with
  | before_action_method name onlyOn => action = name ∧ method ∈ onlyOn
  | _ => False


inductive List.declaresBeforeMethodActions : (List Code) → String → (List String) → Prop where

  | nil (method : String) :
    ([] : List Code).declaresBeforeMethodActions method []

  | head (headCode : Code) (restCode : List Code) (method headAction : String) (restActions : List String) :
    headCode.declaresBeforeMethodAction method headAction →
    restCode.declaresBeforeMethodActions method restActions →
    (headCode :: restCode).declaresBeforeMethodActions method (headAction :: restActions)

  | tail (headCode : Code) (restCode : List Code) (method headAction : String) (restActions : List String) :
    ¬ headCode.declaresBeforeMethodAction method headAction →
    restCode.declaresBeforeMethodActions method restActions →
    (headCode :: restCode).declaresBeforeMethodActions method (restActions)

-- Helper lemmas: decide a single `Code`'s contribution without unfolding the match by hand.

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

-- Computes, in order, the before_action names a code block declares for a given method.
def Code.beforeMethodAction? (code : Code) (method : String) : Option String :=
  match code with
  | .before_action_method name onlyOn => if method ∈ onlyOn then some name else none
  | _ => none

def List.beforeMethodActions (codeBlock : List Code) (method : String) : List String :=
  codeBlock.filterMap (·.beforeMethodAction? method)

-- `beforeMethodActions` agrees with the `declaresBeforeMethodActions` relation on every
-- code block, so any concrete instance of the relation follows from computing the function
-- once instead of re-deriving the block's structure.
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

-- `writtenConversationsControllerBody` declares `set_written_conversation` and `set_transcript`
-- as before_actions for `show`, in that order, and `set_written_conversation`/`set_messages`
-- for `messages` — the only two `before_action_method`s whose `onlyOn` matches each method.
theorem writtenConversationsControllerBody_declaresBeforeMethodActions_show :
    writtenConversationsControllerBody.declaresBeforeMethodActions
      "show" ["set_written_conversation", "set_transcript"] := by
  have h := List.beforeMethodActions_correct writtenConversationsControllerBody "show"
  have heq : writtenConversationsControllerBody.beforeMethodActions "show" =
      ["set_written_conversation", "set_transcript"] := by decide
  rwa [heq] at h

theorem writtenConversationsControllerBody_declaresBeforeMethodActions_messages :
    writtenConversationsControllerBody.declaresBeforeMethodActions
      "messages" ["set_written_conversation", "set_messages"] := by
  have h := List.beforeMethodActions_correct writtenConversationsControllerBody "messages"
  have heq : writtenConversationsControllerBody.beforeMethodActions "messages" =
      ["set_written_conversation", "set_messages"] := by decide
  rwa [heq] at h

-- def Controller.definesMethod (controller : Controller) (methodName : String) (methodBody : ListCode) :=
