import Father.Comparable

-- Expresions are lines that could potentially return something,
-- even if, like Code, they have side effects when evaluated

structure Identifier where
  name : String

inductive Expression where
  | nil : Expression
  | functionCall (called : String) (arguments : List Expression) : Expression
  | fromDB (query : String) : Expression
  | unspecified (literal : String) : Expression
  | identifier (id : Identifier) : Expression
  | chainedMethodCall (receiver : Expression) (chain : List Expression) : Expression
  | multilineChainedMethodCall (receiver : Expression) (chain : List Expression) : Expression
  | unlessConditional (effect : Expression) (condition : Expression) : Expression
  | methodCall (receiver : Expression) (arguments : Expression) : Expression

open Expression

def Expression.toString : Expression → String
  | nil => "nil"
  | functionCall called arguments => s!"{called}({", ".intercalate (arguments.map Expression.toString)})"
  | fromDB query => query
  | unspecified literal => literal
  | identifier id => id.name
  | chainedMethodCall receiver chain =>
    receiver.toString ++ "".intercalate (chain.map (s!".{Expression.toString ·}"))
  | multilineChainedMethodCall receiver chain =>
    receiver.toString ++ "".intercalate (chain.map (s!".{Expression.toString ·}"))
  | unlessConditional effect condition =>
    s!"{effect.toString} unless {condition.toString}"
  | methodCall receiver arguments =>
    s!"{receiver.toString}.{arguments.toString}"

instance : ToString Expression := ⟨Expression.toString⟩

def Expression.obligations : Expression → List String
  | multilineChainedMethodCall receiver chain => receiver.toString :: chain.map (s!".{Expression.toString ·}")
  | e => [Expression.toString e]

instance : Comparable Expression where
  obligations := Expression.obligations

example : Expression.obligations
             (chainedMethodCall (identifier ⟨"current_company.users"⟩)
               [identifier ⟨"active"⟩, functionCall "where" [unspecified "id: ids"]])
         = ["current_company.users.active.where(id: ids)"] := by native_decide

example : Expression.obligations
             (multilineChainedMethodCall (functionCall "policy_scope" [unspecified "current_company.written_conversations"])
               [functionCall "includes" [unspecified "last_transcript: { transcript_playbooks: :crm_integration_logs }"],
                functionCall "find_by" [unspecified "id: params[:id]"]])
         = ["policy_scope(current_company.written_conversations)",
            ".includes(last_transcript: { transcript_playbooks: :crm_integration_logs })",
            ".find_by(id: params[:id])"] := by native_decide

inductive Expression.evaluatesTo : Expression → Expression → Prop where
  | emptyChain {receiver x : Expression} :
      Expression.evaluatesTo receiver x →
      Expression.evaluatesTo (chainedMethodCall receiver []) x

  | methodChain {receiver first y x : Expression} {rest : List Expression} :
      Expression.evaluatesTo (methodCall receiver first) y →
      Expression.evaluatesTo (chainedMethodCall y rest) x →
      Expression.evaluatesTo (chainedMethodCall receiver (first :: rest)) x
