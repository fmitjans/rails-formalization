import Father.Expression

inductive Effect where
  | updatesInstanceAttribute (attr : String) (expr : Expression) : Effect
  | conditionalOn (condition : Prop) : Effect → Effect
  | definesNewMethod (indetifier : String) (body : List Effect)  : Effect

open Expression in
def exampleExpr := functionCall "authorize" [unspecified "@written_conversation"]

def exampleEffect := Effect.updatesInstanceAttribute "@written_conversation" exampleExpr

class ProducesEffects (α : Type) where
  effects : List Effects

-- def methodDefinedAs (method : String) (body : List Effect) : Prop
