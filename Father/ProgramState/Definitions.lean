import Father.Basic

/-!
# Program-state definitions

Propositions and relations over `Code`/`List Code` used to state properties of a controller:
whether a method body returns a given expression, and which before_actions a controller declares
for a given method.
-/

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

-- def Controller.definesMethod (controller : Controller) (methodName : String) (methodBody : ListCode) :=
