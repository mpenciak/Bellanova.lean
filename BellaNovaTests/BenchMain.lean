module

public import BellaNovaTests.FieldBench
public import BellaNovaTests.CurveBench
public import BellaNovaTests.NovaBench

public def main (args : List String) : IO Unit := do
  match args with
  | [] | ["all"] =>
    BellaNovaTests.FieldBench.main
    BellaNovaTests.CurveBench.main
    BellaNovaTests.NovaBench.main
  | ["field"] => BellaNovaTests.FieldBench.main
  | ["curve"] => BellaNovaTests.CurveBench.main
  | ["nova"] => BellaNovaTests.NovaBench.main
  | _ =>
    IO.eprintln "Usage: lake exe bench [all|field|curve|nova]"
    IO.Process.exit 1
