import UnitCert.Cli

/-- `unitcert` executable entry point. -/
def main (args : List String) : IO UInt32 :=
  UnitCert.Cli.dispatch args
