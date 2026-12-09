import LeanHPC

open LeanHPC

def writeTests (path : System.FilePath) (header : String) (cases : List (IR.Func × List Emit.TestCase)) :
    IO Unit := do
  match Emit.emitTests header cases with
  | .ok s => IO.FS.writeFile path s; IO.println s!"wrote {path}"
  | .error e => throw (IO.userError e)

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.head?.getD "generated")
  Emit.writeLibrary dir "lhpc_basic" Kernels.Basic.kernels
  writeTests (dir / "test_lhpc_basic.c") "lhpc_basic.h" Kernels.Basic.testCases
  Emit.writeLibrary dir "lhpc_dp" Kernels.DP.kernels
  match Kernels.DP.testCases with
  | .ok cs => writeTests (dir / "test_lhpc_dp.c") "lhpc_dp.h" cs
  | .error e => throw (IO.userError e)
  Emit.writeLibrary dir "lhpc_myers" Kernels.Myers.kernels
  writeTests (dir / "test_lhpc_myers.c") "lhpc_myers.h" Kernels.Myers.testCases
  Emit.writeLibrary dir "lhpc_simd" Kernels.SmokeSimd.kernels
  writeTests (dir / "test_lhpc_simd.c") "lhpc_simd.h" Kernels.SmokeSimd.testCases
  return 0
