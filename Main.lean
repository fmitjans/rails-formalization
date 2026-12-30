import Father

def comparableLines (path : System.FilePath) : IO (List String) := do
  let lines ← IO.FS.lines path
  pure <| lines.toList.filter (! ·.isEmpty) |> List.map (fun line => line.trimAscii.toString)

def main : IO Unit := do
  let webAppPath : System.FilePath := System.mkFilePath ["..", "webapp1"]
  let serverFilePath := System.mkFilePath ["src", "server.js"]
  let completePath := (webAppPath.join serverFilePath)
  let realLines ← comparableLines completePath

  let result := compare realLines httpServer
  println! reprStr result
