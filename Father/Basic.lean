import Father.Comparable
import Father.Expression

inductive Code where
  | frozenStringDeclaration
  | includeStatement : String → Code
  | methodDefinition (name : String) (body : List Code)
  | privateKeyword
  | assignment (id : Identifier) (value : Expression)
  | expressionStatement (expr : Expression)
  | returnStatement (returned : Expression)

inductive Controller where
  | mk (name : String) (content : List Code) : Controller

structure Content where
  lines : List String

instance : Comparable Content where
  obligations c := c.lines

structure Module extends Content where
  name : String

def wrapperObligations [Comparable α] (header : String) (content : List α) : List String :=
  [header] ++ content.flatMap Comparable.obligations ++ ["end"]

def Code.obligations : Code → List String
  | .frozenStringDeclaration => ["# frozen_string_literal: true"]
  | .includeStatement included => [s!"include {included}"]
  | .methodDefinition name body => [s!"def {name}"] ++ body.flatMap Code.obligations ++ ["end"]
  | .privateKeyword => ["private"]
  | .assignment id value =>
    match Comparable.obligations value with
    | [] => []
    | first :: rest => s!"{id.name} = {first}" :: rest
  | .expressionStatement expr => Comparable.obligations expr
  | .returnStatement returned =>
    match Comparable.obligations returned with
    | [] => []
    | first :: rest => s!"return {first}" :: rest

instance : Comparable Code where
  obligations := Code.obligations

instance : Comparable Controller where
  obligations | .mk name content => wrapperObligations s!"class {name}Controller < ApplicationController" content

open Code
open Expression

def Node.importAssign (library : String) : Code := assignment ⟨library⟩ (functionCall "require" [unspecified library])

def httpServer : List Code := open Node in [
  importAssign "http",
  importAssign "fs",
  importAssign "path",
]
