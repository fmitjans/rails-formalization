import Father.Comparable

-- Expresions are lines that could potentially return something,
-- even if, like Code, they have side effects when evaluated

structure Identifier where
  name : String

inductive Expression where
  | functionCall (called : String) (arguments : List Expression) : Expression
  | fromDB (query : String) : Expression
  | unspecified (literal : String) : Expression
  | identifier (id : Identifier) : Expression
  | chainedCall (receiver : Expression) (chain : List Expression) : Expression
  | multilineChainedCall (receiver : Expression) (chain : List Expression) : Expression
  | unlessConditional (effect : Expression) (condition : Expression) : Expression

open Expression
def exampleExpr := functionCall "authorize" [unspecified "@written_conversation"]

def Expression.toString : Expression → String
  | functionCall called arguments => s!"{called}({", ".intercalate (arguments.map Expression.toString)})"
  | fromDB query => query
  | unspecified literal => literal
  | identifier id => id.name
  | chainedCall receiver chain =>
    receiver.toString ++ "".intercalate (chain.map (s!".{Expression.toString ·}"))
  | multilineChainedCall receiver chain =>
    receiver.toString ++ "".intercalate (chain.map (s!".{Expression.toString ·}"))
  | unlessConditional effect condition =>
    s!"{effect.toString} unless {condition.toString}"

instance : ToString Expression := ⟨Expression.toString⟩

def Expression.obligations : Expression → List String
  | multilineChainedCall receiver chain => receiver.toString :: chain.map (s!".{Expression.toString ·}")
  | e => [Expression.toString e]

instance : Comparable Expression where
  obligations := Expression.obligations

-- chainedCall and multilineChainedCall render identically inline — the only
-- difference between them is how `obligations` splits them into lines.
example : (chainedCall (identifier ⟨"current_company.users"⟩) [identifier ⟨"active"⟩]).toString
         = (multilineChainedCall (identifier ⟨"current_company.users"⟩) [identifier ⟨"active"⟩]).toString
         := by native_decide

-- A single-line chain stays one line: `chainedCall`'s obligations is just its toString.
example : Expression.obligations
             (chainedCall (identifier ⟨"current_company.users"⟩)
               [identifier ⟨"active"⟩, functionCall "where" [unspecified "id: ids"]])
         = ["current_company.users.active.where(id: ids)"] := by native_decide

-- A multiline chain splits one line per call: the receiver on its own line,
-- then each chained call prefixed with a leading dot.
example : Expression.obligations
             (multilineChainedCall (functionCall "policy_scope" [unspecified "current_company.written_conversations"])
               [functionCall "includes" [unspecified "last_transcript: { transcript_playbooks: :crm_integration_logs }"],
                functionCall "find_by" [unspecified "id: params[:id]"]])
         = ["policy_scope(current_company.written_conversations)",
            ".includes(last_transcript: { transcript_playbooks: :crm_integration_logs })",
            ".find_by(id: params[:id])"] := by native_decide

-- A chain with no further calls degenerates to a single-element list either way.
example : Expression.obligations (chainedCall (identifier ⟨"@messages"⟩) [])
         = Expression.obligations (multilineChainedCall (identifier ⟨"@messages"⟩) [])
         := by native_decide
