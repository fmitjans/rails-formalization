import Father.Basic

def List.returns (codeBlock : List Code) (result : Expression) : Prop :=
  match codeBlock with
  | [] => result = Expression.nil
  | head :: rest => match head with
    | .returnStatement returned => returned = result
    | _ =>  rest.returns result

example : List.returns [] Expression.nil := rfl

example : List.returns [Code.returnStatement (.unspecified "42")] (.unspecified "42") := rfl

example : ¬ List.returns [Code.returnStatement (.unspecified "42")] (.unspecified "7") := by
  intro h
  injection h with h
  exact absurd h (by decide)

example : List.returns
    [Code.privateKeyword, Code.returnStatement (.unspecified "42")]
    (.unspecified "42") := rfl

example : ¬ List.returns [Code.privateKeyword] (.unspecified "42") := by
  intro h
  injection h
