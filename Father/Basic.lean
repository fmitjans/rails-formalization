import Father.Comparable
import Father.Expression

inductive Code where
  | frozenStringDeclaration
  | includeStatement : String → Code
  | before_action
    (callbacks : List String)
    (onlyOn : List String)
    (customCall : Option String)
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

def String.toSymbol (name : String) := ":" ++ name

def before_actionComparable (callbacks : List String)
    (onlyOn : List String)
    (customCall : Option String) :=
    let callBacksString := callbacks.map (·.toSymbol) |> ", ".intercalate
    let onlyOnString := s!"only: %i[{" ".intercalate onlyOn}]"
    let argumentString := [callBacksString, onlyOnString].filter (not ·.isEmpty) |> ", ".intercalate
    customCall.elim
      s!"before_action {argumentString}"
      fun call => s!"before_action({argumentString}) \{ {call} }"

-- #eval ",".intercalate ["3", "4"]
example : before_actionComparable ["set_written_conversation"] ["show", "messages"] none
       = "before_action :set_written_conversation, only: %i[show messages]" := by decide
example : before_actionComparable ["set_transcript"] ["show"] none
       = "before_action :set_transcript, only: %i[show]" := by decide
example : before_actionComparable ["set_messages"] ["messages"] none
       = "before_action :set_messages, only: %i[messages]" := by decide
example : before_actionComparable [] ["show"] "load_conversation_opportunity(@written_conversation)"
       = "before_action(only: %i[show]) { load_conversation_opportunity(@written_conversation) }" := by decide

def wrapperObligations [Comparable α] (header : String) (content : List α) : List String :=
  [header] ++ content.flatMap Comparable.obligations ++ ["end"]

def Code.obligations : Code → List String
  | .frozenStringDeclaration => ["# frozen_string_literal: true"]
  | .includeStatement included => [s!"include {included}"]
  | .before_action callbacks onlyOn customCall => [before_actionComparable callbacks onlyOn customCall]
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

example : Code.obligations (.assignment ⟨"@written_conversation"⟩
             (.multilineChainedMethodCall
               (.functionCall "policy_scope" [.unspecified "current_company.written_conversations"])
               [.functionCall "includes" [.unspecified "last_transcript: { transcript_playbooks: :crm_integration_logs }"]]))
         = ["@written_conversation = policy_scope(current_company.written_conversations)",
            ".includes(last_transcript: { transcript_playbooks: :crm_integration_logs })"] := by native_decide

-- A single-line chain, e.g. `current_company.users.active.where(id: ids).limit(10)`,
-- uses `chainedMethodCall` instead and stays one line through `obligations`.
example : Code.obligations (.assignment ⟨"@matching_users"⟩
             (.chainedMethodCall
               (.identifier ⟨"current_company.users.active"⟩)
               [.functionCall "where" [.unspecified "id: ids"], .functionCall "limit" [.unspecified "10"]]))
         = ["@matching_users = current_company.users.active.where(id: ids).limit(10)"] := by native_decide

def Content.ofCode (content : List Code) : Content :=
  ⟨Comparable.obligations content⟩

def Content.ofController (controller : Controller) : Content :=
  ⟨Comparable.obligations controller⟩

def Module.mk2 [Comparable α] (name : String) (a : α) : Module := ⟨⟨Comparable.obligations a⟩, name⟩

instance : Comparable Module where
  obligations m := wrapperObligations s!"module {m.name}" m.lines

def Content.ofModule (module : Module) : Content :=
  ⟨Comparable.obligations module⟩

open Code
open Expression

def writtenConversation : List Content := [
  .ofCode [frozenStringDeclaration],
  .ofModule ( .mk2 "Api"
    (Controller.mk "WrittenConversations" [
      includeStatement "LoadsConversationOpportunity",
      before_action ["set_written_conversation"] ["show", "messages"] none,
      before_action ["set_transcript"] ["show"] none,
      before_action ["set_messages"] ["messages"] none,
      before_action [] ["show"] (some "load_conversation_opportunity(@written_conversation)"),
      methodDefinition "show" [
        expressionStatement (functionCall "authorize" [unspecified "@written_conversation"]),
        expressionStatement (functionCall "respond_with" [unspecified "@written_conversation"])
      ],
      methodDefinition "messages" [
        expressionStatement (functionCall "authorize" [unspecified "@written_conversation"]),
        expressionStatement (functionCall "respond_with" [unspecified "@messages"])
      ],
      privateKeyword,
      methodDefinition "set_written_conversation" [
        assignment ⟨"@written_conversation"⟩
          (multilineChainedMethodCall
            (functionCall "policy_scope" [unspecified "current_company.written_conversations"])
            [functionCall "includes" [unspecified "last_transcript: { transcript_playbooks: :crm_integration_logs }"],
             functionCall "preload" [unspecified "phone_numbers: :contact, social_networks: :contact, email_addresses: :contact"],
             functionCall "find_by" [unspecified "id: params[:id]"]]),
        expressionStatement
          (unlessConditional (unspecified "head :not_found") (identifier ⟨"@written_conversation.present?"⟩))
      ],
      methodDefinition "set_transcript" [
        assignment ⟨"@transcript"⟩
          (chainedMethodCall (identifier ⟨"@written_conversation"⟩) [identifier ⟨"last_transcript"⟩])
      ],
      methodDefinition "set_messages" [
        assignment ⟨"@messages"⟩
          (multilineChainedMethodCall
            (chainedMethodCall (identifier ⟨"@written_conversation"⟩) [identifier ⟨"messages_reverse"⟩])
            [functionCall "preload" [unspecified ":from"],
             functionCall "page" [unspecified "params[:page]"],
             functionCall "per" [unspecified "params[:per] || 20"]]),
        assignment ⟨"@total_messages"⟩
          (chainedMethodCall (identifier ⟨"@messages"⟩) [identifier ⟨"total_count"⟩])
      ]
    ])
  )
]
