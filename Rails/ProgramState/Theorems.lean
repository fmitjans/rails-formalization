import Father.ProgramState.Proofs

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
